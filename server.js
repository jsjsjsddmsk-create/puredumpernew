‘use strict’;

const http = require(‘node:http’);
const dns = require(‘node:dns’).promises;
const net = require(‘node:net’);
const path = require(‘node:path’);
const fs = require(‘node:fs’);

const cheerio = require(‘cheerio’);
const acorn = require(‘acorn’);
const postcss = require(‘postcss’);
const archiver = require(‘archiver’);

const PORT = process.env.PORT || 3000;
const MAX_BODY = 4 * 1024 * 1024;
const MAX_RESPONSE = 3 * 1024 * 1024;
const MAX_PAGES = 8;
const MAX_ASSETS = 40;
const TIMEOUT = 15000;

const limits = new Map();

function json(res, status, data) {
res.writeHead(status, {
‘Content-Type’: ‘application/json; charset=utf-8’,
‘Cache-Control’: ‘no-store’,
‘X-Content-Type-Options’: ‘nosniff’
});

res.end(JSON.stringify(data));
}

function isPrivateIP(ip) {
if (net.isIP(ip) === 4) {
const p = ip.split(’.’).map(Number);
const [a, b] = p;

return a === 0 ||
  a === 10 ||
  a === 127 ||
  a >= 224 ||
  (a === 100 && b >= 64 && b <= 127) ||
  (a === 169 && b === 254) ||
  (a === 172 && b >= 16 && b <= 31) ||
  (a === 192 && b === 168) ||
  (a === 192 && b === 0) ||
  (a === 198 && (b === 18 || b === 19));

}

if (net.isIP(ip) === 6) {
const x = ip.toLowerCase();

return x === '::' ||
  x === '::1' ||
  x.startsWith('fc') ||
  x.startsWith('fd') ||
  /^fe[89ab]/.test(x) ||
  x.startsWith('ff') ||
  x.startsWith('::ffff:');

}

return true;
}

async function checkURL(url) {
if (![‘http:’, ‘https:’].includes(url.protocol)) {
throw new Error(‘Only HTTP and HTTPS are allowed.’);
}

if (url.username || url.password) {
throw new Error(‘URL credentials are blocked.’);
}

const host = url.hostname.replace(/^[|]$/g, ‘’);

if (
host === ‘localhost’ ||
host.endsWith(’.localhost’) ||
host.endsWith(’.local’)
) {
throw new Error(‘Private destinations are blocked.’);
}

if (net.isIP(host)) {
if (isPrivateIP(host)) {
throw new Error(‘Private IP addresses are blocked.’);
}

return;

}

const records = await dns.lookup(host, {
all: true,
verbatim: true
});

if (!records.length || records.some(x => isPrivateIP(x.address))) {
throw new Error(‘Private or reserved DNS destination blocked.’);
}
}

function rateLimit(req, res) {
const ip = req.socket.remoteAddress || ‘unknown’;
const now = Date.now();

let item = limits.get(ip);

if (!item || now - item.start > 60000) {
item = { start: now, count: 0 };
}

item.count++;
limits.set(ip, item);

if (item.count > 40) {
json(res, 429, { error: ‘Rate limit exceeded.’ });
return true;
}

return false;
}

function readBody(req) {
return new Promise((resolve, reject) => {
let body = ‘’;

req.on('data', chunk => {
  body += chunk;
  if (Buffer.byteLength(body) > MAX_BODY) {
    reject(new Error('Request too large.'));
    req.destroy();
  }
});
req.on('end', () => {
  try {
    resolve(JSON.parse(body || '{}'));
  } catch {
    reject(new Error('Invalid JSON.'));
  }
});
req.on('error', reject);

});
}

async function fetchPublic(raw) {
let url = new URL(raw);

for (let i = 0; i <= 4; i++) {
await checkURL(url);

const controller = new AbortController();
const timer = setTimeout(() => controller.abort(), TIMEOUT);
let response;
try {
  response = await fetch(url, {
    redirect: 'manual',
    signal: controller.signal,
    headers: {
      'User-Agent': 'MARAWAN-PRIV/2.0',
      'Accept': '*/*'
    }
  });
} finally {
  clearTimeout(timer);
}
if ([301, 302, 303, 307, 308].includes(response.status)) {
  const location = response.headers.get('location');
  if (!location || i === 4) {
    throw new Error('Redirect limit exceeded.');
  }
  url = new URL(location, url);
  continue;
}
if (!response.ok) {
  throw new Error(`HTTP ${response.status}`);
}
const reader = response.body.getReader();
const chunks = [];
let total = 0;
while (true) {
  const result = await reader.read();
  if (result.done) break;
  total += result.value.byteLength;
  if (total > MAX_RESPONSE) {
    await reader.cancel();
    throw new Error('Resource exceeds size limit.');
  }
  chunks.push(Buffer.from(result.value));
}
const buffer = Buffer.concat(chunks);
return {
  text: buffer.toString('utf8'),
  buffer,
  url: url.href,
  status: response.status,
  contentType: response.headers.get('content-type') || ''
};

}

throw new Error(‘Unable to fetch resource.’);
}

function decodeStrings(source) {
let output = source;
let changes = 0;

// Decode hexadecimal string escapes.
output = output.replace(
/\x([0-9a-fA-F]{2})/g,
(_, hex) => {
changes++;
return String.fromCharCode(parseInt(hex, 16));
}
);

// Decode Unicode escapes.
output = output.replace(
/\u([0-9a-fA-F]{4})/g,
(_, hex) => {
changes++;
return String.fromCharCode(parseInt(hex, 16));
}
);

// Decode Unicode code point escapes.
output = output.replace(
/\u{([0-9a-fA-F]+)}/g,
(_, hex) => {
changes++;
return String.fromCodePoint(parseInt(hex, 16));
}
);

return { output, changes };
}

function decodeBase64Strings(source) {
let changes = 0;

const output = source.replace(
/atob(\s*([’”])([A-Za-z0-9+/=]{8,})\1\s*)/g,
(match, quote, value) => {
try {
const decoded = Buffer.from(value, ‘base64’).toString(‘utf8’);

    if (!decoded || /[\x00-\x08\x0E-\x1F]/.test(decoded)) {
      return match;
    }
    changes++;
    return JSON.stringify(decoded);
  } catch {
    return match;
  }
}

);

return { output, changes };
}

function inspectJavaScript(source) {
const findings = [];

const patterns = [
[‘Eval usage’, /\beval\s*(/g],
[‘Function constructor’, /\bnew\s+Function\s*(/g],
[‘Base64 decoder’, /\batob\s*(/g],
[‘Hexadecimal escapes’, /\x[0-9a-fA-F]{2}/g],
[‘Unicode escapes’, /\u[0-9a-fA-F]{4}/g],
[‘String array pattern’, /[[’”][^’”]{1,40}’”{4,}]/g],
[‘Browser document writing’, /document.write\s*(/g],
[‘Dynamic script creation’, /createElement\s*(\s*[’”]script[’”]\s*)/g]
];

for (const [name, regex] of patterns) {
const matches = source.match(regex);

if (matches) {
  findings.push({
    name,
    count: matches.length,
    severity: name.includes('Eval') ||
      name.includes('Function') ? 'warning' : 'info'
  });
}

}

return findings;
}

async function beautify(source, type) {
const prettier = await import(‘prettier’);

const plugins = [];

let parser = ‘babel’;

if (type === ‘html’) {
parser = ‘html’;
plugins.push((await import(‘prettier/plugins/html’)).default);
} else if (type === ‘css’) {
parser = ‘css’;
plugins.push((await import(‘prettier/plugins/postcss’)).default);
} else {
plugins.push(
(await import(‘prettier/plugins/babel’)).default,
(await import(‘prettier/plugins/estree’)).default
);
}

return prettier.format(source, {
parser,
plugins,
semi: true,
singleQuote: true,
printWidth: 90
});
}

async function deobfuscate(source) {
let output = source;

const results = [];

const decoded = decodeStrings(output);
output = decoded.output;

results.push({
tool: ‘Hex / Unicode Decoder’,
changes: decoded.changes
});

const base64 = decodeBase64Strings(output);
output = base64.output;

results.push({
tool: ‘Static Base64 Decoder’,
changes: base64.changes
});

const findings = inspectJavaScript(output);

results.push({
tool: ‘Obfuscation Inspector’,
findings
});

let formatted = output;
let formattingError = null;

try {
formatted = await beautify(output, ‘javascript’);
} catch (e) {
formattingError = e.message;
}

return {
success: true,
originalLength: source.length,
outputLength: formatted.length,
formatted,
results,
formattingError,
note: ‘Static analysis only. Protected commercial obfuscators and runtime-generated code are not automatically reversed.’
};
}

async function analyze(body) {
const source = String(body.source || ‘’);
const type = String(body.type || ‘javascript’).toLowerCase();

const findings = [];

if (type === ‘javascript’ || type === ‘js’) {
try {
const ast = acorn.parse(source, {
ecmaVersion: ‘latest’,
sourceType: ‘module’,
allowHashBang: true
});

  let functions = 0;
  let calls = 0;
  let imports = 0;
  function walk(node) {
    if (!node || typeof node !== 'object') return;
    if (/Function/.test(node.type)) functions++;
    if (node.type === 'CallExpression') calls++;
    if (node.type === 'ImportDeclaration') imports++;
    for (const key of Object.keys(node)) {
      const value = node[key];
      if (Array.isArray(value)) value.forEach(walk);
      else if (value && typeof value.type === 'string') walk(value);
    }
  }
  walk(ast);
  findings.push({
    engine: 'JavaScript AST',
    ok: true,
    message: `${functions} functions, ${calls} calls, ${imports} imports.`
  });
} catch (e) {
  findings.push({
    engine: 'JavaScript Syntax',
    ok: false,
    message: e.message
  });
}
findings.push({
  engine: 'Obfuscation Inspector',
  ok: true,
  message: JSON.stringify(inspectJavaScript(source))
});

}

if (type === ‘css’) {
try {
const root = postcss.parse(source);

  let rules = 0;
  let declarations = 0;
  root.walkRules(() => rules++);
  root.walkDecls(() => declarations++);
  findings.push({
    engine: 'PostCSS',
    ok: true,
    message: `${rules} rules and ${declarations} declarations.`
  });
} catch (e) {
  findings.push({
    engine: 'PostCSS',
    ok: false,
    message: e.message
  });
}

}

if (type === ‘html’) {
const $ = cheerio.load(source);

findings.push({
  engine: 'HTML Inspector',
  ok: true,
  message: `${$(' *').length} elements, ${$('script').length} scripts.`
});
if (!$('title').text().trim()) {
  findings.push({
    engine: 'SEO',
    ok: false,
    message: 'Missing page title.'
  });
}
if (!$('html').attr('lang')) {
  findings.push({
    engine: 'Accessibility',
    ok: false,
    message: 'Missing language attribute.'
  });
}
const images = $('img').length;
const missing = $('img:not([alt])').length;
findings.push({
  engine: 'Image Accessibility',
  ok: missing === 0,
  message: `${missing} images without alt text out of ${images}.`
});

}

return findings;
}

async function crawl(raw) {
const start = new URL(raw);
const origin = start.origin;

const queue = [start.href];
const seen = new Set();

const pages = [];
const scripts = [];
const styles = [];
const assets = [];
const errors = [];

while (queue.length && pages.length < MAX_PAGES) {
const current = queue.shift();

if (seen.has(current)) continue;
seen.add(current);
try {
  const result = await fetchPublic(current);
  if (
    !result.contentType.includes('text/html') &&
    !/<html|<!doctype html/i.test(result.text)
  ) continue;
  const $ = cheerio.load(result.text);
  pages.push({
    url: result.url,
    html: result.text,
    title: $('title').text().trim(),
    status: result.status
  });
  function addAsset(raw, kind) {
    try {
      const url = new URL(raw, result.url);
      if (!['http:', 'https:'].includes(url.protocol)) return;
      if (assets.some(x => x.url === url.href)) return;
      if (assets.length >= MAX_ASSETS) return;
      assets.push({ url: url.href, type: kind });
      if (kind === 'javascript') scripts.push(url.href);
      if (kind === 'stylesheet') styles.push(url.href);
    } catch {}
  }
  $('script[src]').each((_, el) =>
    addAsset($(el).attr('src'), 'javascript')
  );
  $('link[rel~="stylesheet"][href]').each((_, el) =>
    addAsset($(el).attr('href'), 'stylesheet')
  );
  $('[src]').each((_, el) => {
    const tag = el.tagName.toLowerCase();
    if (tag !== 'script') {
      addAsset($(el).attr('src'), tag);
    }
  });
  $('a[href]').each((_, el) => {
    try {
      const u = new URL($(el).attr('href'), result.url);
      u.hash = '';
      if (
        u.origin === origin &&
        !seen.has(u.href) &&
        queue.length < MAX_PAGES
      ) {
        queue.push(u.href);
      }
    } catch {}
  });
} catch (e) {
  errors.push({
    url: current,
    error: e.message
  });
}

}

async function fetchGroup(urls, type) {
const result = [];

for (const url of urls.slice(0, MAX_ASSETS)) {
  try {
    const item = await fetchPublic(url);
    result.push({
      url: item.url,
      text: item.text,
      type,
      status: item.status
    });
  } catch (e) {
    errors.push({ url, error: e.message });
  }
}
return result;

}

const [js, css] = await Promise.all([
fetchGroup(scripts, ‘javascript’),
fetchGroup(styles, ‘stylesheet’)
]);

return {
pages,
scripts: js,
stylesheets: css,
assets,
errors
};
}

const server = http.createServer(async (req, res) => {
if (req.method === ‘GET’ && req.url === ‘/api/health’) {
return json(res, 200, {
ok: true,
service: ‘MARAWAN PRIV’,
node: process.version
});
}

if (!req.url.startsWith(’/api/’)) {
if (req.method === ‘GET’) {
const file = path.join(__dirname, ‘index.html’);

  res.writeHead(200, {
    'Content-Type': 'text/html; charset=utf-8'
  });
  return fs.createReadStream(file).pipe(res);
}
return json(res, 404, { error: 'Not found.' });

}

if (rateLimit(req, res)) return;

try {
const body = await readBody(req);

if (req.url === '/api/analyze' && req.method === 'POST') {
  if (typeof body.source !== 'string') {
    return json(res, 400, { error: 'Source is required.' });
  }
  return json(res, 200, {
    findings: await analyze(body)
  });
}
if (req.url === '/api/deobfuscate' && req.method === 'POST') {
  if (typeof body.source !== 'string' || !body.source.trim()) {
    return json(res, 400, { error: 'JavaScript source is required.' });
  }
  if (body.source.length > MAX_RESPONSE) {
    return json(res, 413, { error: 'Source is too large.' });
  }
  return json(res, 200, await deobfuscate(body.source));
}
if (req.url === '/api/format' && req.method === 'POST') {
  if (typeof body.source !== 'string') {
    return json(res, 400, { error: 'Source is required.' });
  }
  const formatted = await beautify(
    body.source,
    body.type || 'javascript'
  );
  return json(res, 200, { formatted });
}
if (req.url === '/api/crawl' && req.method === 'POST') {
  const url = new URL(body.url);
  await checkURL(url);
  const result = await crawl(url.href);
  return json(res, 200, result);
}
if (req.url === '/api/export-zip' && req.method === 'POST') {
  const url = new URL(body.url);
  await checkURL(url);
  const data = await crawl(url.href);
  const filename =
    url.hostname.replace(/[^a-z0-9.-]/gi, '_') +
    '_BY_MARAWAN.zip';
  res.writeHead(200, {
    'Content-Type': 'application/zip',
    'Content-Disposition': `attachment; filename="${filename}"`,
    'Cache-Control': 'no-store'
  });
  const zip = archiver('zip', {
    zlib: { level: 6 }
  });
  zip.on('error', err => res.destroy(err));
  zip.pipe(res);
  zip.append(JSON.stringify({
    brand: 'MARAWAN PRIV',
    source: url.href,
    createdAt: new Date().toISOString(),
    pages: data.pages.length,
    scripts: data.scripts.length,
    stylesheets: data.stylesheets.length,
    errors: data.errors
  }, null, 2), {
    name: 'report.json'
  });
  data.pages.forEach((item, i) => {
    zip.append(item.html, {
      name: `pages/page-${i + 1}.html`
    });
  });
  data.scripts.forEach((item, i) => {
    zip.append(item.text, {
      name: `scripts/script-${i + 1}.js`
    });
  });
  data.stylesheets.forEach((item, i) => {
    zip.append(item.text, {
      name: `styles/style-${i + 1}.css`
    });
  });
  await zip.finalize();
  return;
}
return json(res, 404, { error: 'Unknown API endpoint.' });

} catch (e) {
if (!res.headersSent) {
json(res, 400, {
error: e.name === ‘AbortError’
? ‘Request timed out.’
: e.message
});
}
}
});

server.listen(PORT, () => {
console.log(MARAWAN PRIV running on ${PORT});
});
