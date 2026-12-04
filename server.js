// MARAWAN DUMP — Node.js 20+
'use strict';

const http = require('node:http');
const fs = require('node:fs');
const path = require('node:path');
const dns = require('node:dns').promises;
const net = require('node:net');
const crypto = require('node:crypto');
const cheerio = require('cheerio');
const acorn = require('acorn');
const postcss = require('postcss');
const prettier = require('prettier');
const luaparse = require('luaparse');
const JSZip = require('jszip');

const PORT = Number(process.env.PORT || 3000);
const ROOT = __dirname;
const MAX_BODY = 4 * 1024 * 1024;
const MAX_FILE = 2 * 1024 * 1024;
const MAX_TOTAL = 18 * 1024 * 1024;
const MAX_PAGES = 5;
const MAX_ASSETS = 70;
const TIMEOUT = 16000;
const rate = new Map();

function private4(ip) {
  const p = ip.split('.').map(Number);
  if (p.length !== 4 || p.some(x => !Number.isInteger(x) || x < 0 || x > 255)) return true;
  const [a, b] = p;
  return a === 0 || a === 10 || a === 127 || a >= 224 ||
    (a === 100 && b >= 64 && b <= 127) ||
    (a === 169 && b === 254) ||
    (a === 172 && b >= 16 && b <= 31) ||
    (a === 192 && b === 168) ||
    (a === 192 && b === 0) ||
    (a === 198 && (b === 18 || b === 19));
}

function private6(ip) {
  const x = ip.toLowerCase().split('%')[0];
  return x === '::' || x === '::1' ||
    x.startsWith('fc') || x.startsWith('fd') ||
    /^fe[89ab]/.test(x) || x.startsWith('ff') ||
    x.startsWith('::ffff:');
}

async function assertPublic(url) {
  if (!['http:', 'https:'].includes(url.protocol))
    throw new Error('Only public HTTP/HTTPS URLs are supported.');

  if (url.username || url.password)
    throw new Error('URLs containing credentials are not allowed.');

  const host = url.hostname.toLowerCase().replace(/^\[|\]$/g, '');

  if (!host || host === 'localhost' ||
      host.endsWith('.localhost') || host.endsWith('.local'))
    throw new Error('Blocked destination: host is not public.');

  const kind = net.isIP(host);

  if (kind === 4 && private4(host))
    throw new Error('Blocked destination: private/reserved IPv4 address.');

  if (kind === 6 && private6(host))
    throw new Error('Blocked destination: private/reserved IPv6 address.');

  if (!kind) {
    const records = await dns.lookup(host, { all: true, verbatim: true });

    if (!records.length || records.some(r =>
      r.family === 4 ? private4(r.address) : private6(r.address)
    )) {
      throw new Error('Blocked destination: DNS resolved to a private/reserved address.');
    }
  }
}

function send(res, status, obj) {
  const b = JSON.stringify(obj);

  res.writeHead(status, {
    'Content-Type': 'application/json; charset=utf-8',
    'Cache-Control': 'no-store',
    'X-Content-Type-Options': 'nosniff'
  });

  res.end(b);
}

function rateLimit(req, res) {
  const ip = req.socket.remoteAddress || 'unknown';
  const now = Date.now();
  const e = rate.get(ip) || { start: now, count: 0 };

  if (now - e.start > 60000) {
    e.start = now;
    e.count = 0;
  }

  e.count++;
  rate.set(ip, e);

  if (e.count > 35) {
    send(res, 429, {
      error: 'Rate limit reached. Wait one minute and retry.'
    });
    return true;
  }

  return false;
}

async function readBody(req) {
  const chunks = [];
  let size = 0;

  for await (const c of req) {
    size += c.length;

    if (size > MAX_BODY) {
      throw Object.assign(
        new Error('Request body is too large.'),
        { status: 413 }
      );
    }

    chunks.push(c);
  }

  try {
    return JSON.parse(Buffer.concat(chunks).toString('utf8') || '{}');
  } catch {
    throw Object.assign(
      new Error('Invalid JSON request.'),
      { status: 400 }
    );
  }
}

async function fetchRemote(raw, binary = false) {
  let current = new URL(raw);

  for (let hop = 0; hop <= 4; hop++) {
    await assertPublic(current);

    const controller = new AbortController();
    const timer = setTimeout(() => controller.abort(), TIMEOUT);

    let response;

    try {
      response = await fetch(current, {
        method: 'GET',
        redirect: 'manual',
        signal: controller.signal,
        headers: {
          'User-Agent': 'MARAWAN-DUMP/1.0 (public resource snapshot)',
          'Accept': 'text/html,application/javascript,text/css,image/*,font/*,*/*;q=0.7'
        }
      });
    } finally {
      clearTimeout(timer);
    }

    if ([301, 302, 303, 307, 308].includes(response.status)) {
      if (hop === 4) throw new Error('Redirect limit exceeded.');

      const loc = response.headers.get('location');

      if (!loc) throw new Error('Redirect without Location header.');

      current = new URL(loc, current);
      continue;
    }

    if (!response.ok) {
      throw Object.assign(
        new Error(`Remote server returned HTTP ${response.status}.`),
        { status: response.status }
      );
    }

    const len = Number(response.headers.get('content-length') || 0);

    if (len > MAX_FILE)
      throw new Error('Resource exceeds the 2 MB per-file limit.');

    const reader = response.body.getReader();
    const chunks = [];
    let total = 0;

    while (true) {
      const { done, value } = await reader.read();

      if (done) break;

      total += value.byteLength;

      if (total > MAX_FILE) {
        await reader.cancel();
        throw new Error('Resource exceeds the 2 MB per-file limit.');
      }

      chunks.push(Buffer.from(value));
    }

    const buffer = Buffer.concat(chunks);

    return {
      buffer,
      text: binary ? undefined : buffer.toString('utf8'),
      status: response.status,
      url: current.href,
      type: response.headers.get('content-type') || ''
    };
  }

  throw new Error('Unable to follow redirect chain.');
}

function safePart(s) {
  return String(s || 'file')
    .replace(/[^a-zA-Z0-9._-]+/g, '_')
    .replace(/^\.+/, '')
    .slice(0, 100) || 'file';
}

function localPath(raw, prefix = 'assets') {
  const u = new URL(raw);

  let pathname = decodeURIComponent(u.pathname)
    .split('/')
    .filter(Boolean)
    .map(safePart);

  if (!pathname.length || u.pathname.endsWith('/'))
    pathname.push('index');

  let p = prefix + '/' + safePart(u.hostname) + '/' + pathname.join('/');

  if (u.search) {
    const ext = path.posix.extname(p);
    const base = p.slice(0, p.length - ext.length);

    p = base + '-' +
      crypto.createHash('sha1')
        .update(u.search)
        .digest('hex')
        .slice(0, 8) + ext;
  }

  return p;
}

function rel(fromFile, toFile) {
  return path.posix.relative(
    path.posix.dirname(fromFile),
    toFile
  ) || path.posix.basename(toFile);
}

function collectPageRefs(html, base) {
  const $ = cheerio.load(html);
  const refs = [];

  const add = (raw, kind) => {
    if (!raw || /^(data:|blob:|javascript:|mailto:|tel:|#)/i.test(raw))
      return;

    try {
      const u = new URL(raw, base);

      if (['http:', 'https:'].includes(u.protocol))
        refs.push({ url: u.href, kind });
    } catch {}
  };

  $('script[src]').each((_, e) =>
    add($(e).attr('src'), 'script')
  );

  $('link[href]').each((_, e) => {
    const rels = String($(e).attr('rel') || '').toLowerCase();

    if (/stylesheet|icon|preload|modulepreload/.test(rels))
      add($(e).attr('href'), rels.includes('stylesheet') ? 'style' : 'asset');
  });

  $('[src]').each((_, e) => {
    const tag = (e.tagName || '').toLowerCase();

    if (!['script'].includes(tag))
      add($(e).attr('src'), 'asset');
  });

  $('[poster]').each((_, e) =>
    add($(e).attr('poster'), 'asset')
  );

  $('img[srcset],source[srcset]').each((_, e) =>
    String($(e).attr('srcset') || '')
      .split(',')
      .forEach(v => add(v.trim().split(/\s+/)[0], 'asset'))
  );

  return refs;
}

function collectCssRefs(css, base) {
  const out = [];
  const re = /url\(\s*(['"]?)(.*?)\1\s*\)|@import\s+(['"])(.*?)\3/gi;
  let m;

  while ((m = re.exec(css))) {
    const raw = m[2] || m[4];

    if (!raw || /^(data:|#)/i.test(raw)) continue;

    try {
      const u = new URL(raw, base);

      if (['http:', 'https:'].includes(u.protocol))
        out.push(u.href);
    } catch {}
  }

  return [...new Set(out)];
}

async function buildSnapshot(raw) {
  const start = new URL(raw);
  const origin = start.origin;

  const queue = [start.href];
  const seenPages = new Set();
  const pages = [];
  const resourceMap = new Map();
  const errors = [];

  let total = 0;

  while (queue.length && pages.length < MAX_PAGES) {
    const pageUrl = queue.shift();

    if (seenPages.has(pageUrl)) continue;

    seenPages.add(pageUrl);

    try {
      const r = await fetchRemote(pageUrl);

      if (!/html/i.test(r.type) &&
          !/^\s*(<!doctype html|<html)/i.test(r.text || ''))
        continue;

      const $ = cheerio.load(r.text);

      const page = {
        url: r.url,
        html: r.text,
        title: $('title').first().text().trim()
      };

      pages.push(page);

      $('a[href]').each((_, e) => {
        try {
          const u = new URL($(e).attr('href'), r.url);
          u.hash = '';

          if (
            u.origin === origin &&
            !seenPages.has(u.href) &&
            queue.length + pages.length < MAX_PAGES
          ) {
            queue.push(u.href);
          }
        } catch {}
      });

      for (const ref of collectPageRefs(r.text, r.url)) {
        if (!resourceMap.has(ref.url) &&
            resourceMap.size < MAX_ASSETS) {
          resourceMap.set(ref.url, {
            url: ref.url,
            kind: ref.kind
          });
        }
      }

    } catch (e) {
      errors.push({ url: pageUrl, error: e.message });
    }
  }

  const files = new Map();
  const urlToPath = new Map();

  for (const [url, meta] of resourceMap) {
    try {
      const r = await fetchRemote(url, true);

      if (total + r.buffer.length > MAX_TOTAL) {
        errors.push({ url, error: 'Total snapshot size limit reached.' });
        break;
      }

      total += r.buffer.length;

      const p = localPath(r.url);

      files.set(p, r.buffer);
      urlToPath.set(url, p);
      urlToPath.set(r.url, p);

      meta.finalUrl = r.url;
      meta.path = p;
      meta.type = r.type;

      if (meta.kind === 'style' && /css/i.test(r.type)) {
        const css = r.buffer.toString('utf8');

        for (const assetUrl of collectCssRefs(css, r.url)) {
          if (!resourceMap.has(assetUrl) &&
              resourceMap.size < MAX_ASSETS) {
            resourceMap.set(assetUrl, {
              url: assetUrl,
              kind: 'asset',
              fromCss: r.url
            });
          }
        }
      }

    } catch (e) {
      errors.push({ url, error: e.message });
    }
  }

  // Fetch resources discovered from CSS.
  for (const [url, meta] of resourceMap) {
    if (urlToPath.has(url)) continue;

    try {
      const r = await fetchRemote(url, true);

      if (total + r.buffer.length > MAX_TOTAL) {
        errors.push({ url, error: 'Total snapshot size limit reached.' });
        continue;
      }

      total += r.buffer.length;

      const p = localPath(r.url);

      files.set(p, r.buffer);
      urlToPath.set(url, p);
      urlToPath.set(r.url, p);

      meta.finalUrl = r.url;
      meta.path = p;
      meta.type = r.type;

    } catch (e) {
      errors.push({ url, error: e.message });
    }
  }

  const pagePathMap = new Map();

  pages.forEach((p, i) => {
    const u = new URL(p.url);

    pagePathMap.set(
      p.url,
      i === 0
        ? 'index.html'
        : `pages/${safePart(u.pathname.split('/').filter(Boolean).pop() || 'page-' + (i + 1))}.html`
    );
  });

  const rewriteCss = (css, base, cssPath) =>
    css.replace(
      /url\(\s*(['"]?)(.*?)\1\s*\)|@import\s+(['"])(.*?)\3/gi,
      (whole, q, a, q2, b) => {
        const raw = a || b;

        if (!raw || /^(data:|#)/i.test(raw)) return whole;

        try {
          const abs = new URL(raw, base).href;
          const target = urlToPath.get(abs);

          if (!target) return whole;

          const replacement = rel(cssPath, target);

          return a !== undefined
            ? `url("${replacement}")`
            : `@import "${replacement}"`;

        } catch {
          return whole;
        }
      }
    );

  for (const [p, b] of [...files]) {
    const meta = [...resourceMap.values()].find(x => x.path === p);

    if (meta && meta.kind === 'style' && /css/i.test(meta.type || '')) {
      files.set(
        p,
        Buffer.from(
          rewriteCss(b.toString('utf8'), meta.finalUrl || meta.url, p)
        )
      );
    }
  }

  pages.forEach((page, i) => {
    const filePath = pagePathMap.get(page.url);

    const $ = cheerio.load(page.html, {
      decodeEntities: false
    });

    const rewriteAttr = (el, attr) => {
      const raw = $(el).attr(attr);

      if (!raw || /^(data:|blob:|javascript:|mailto:|tel:|#)/i.test(raw))
        return;

      try {
        const abs = new URL(raw, page.url).href;
        const target = urlToPath.get(abs);

        if (target)
          $(el).attr(attr, rel(filePath, target));

      } catch {}
    };

    $('script[src],img[src],source[src],video[src],audio[src],input[src],iframe[src],embed[src],track[src],link[href]')
      .each((_, el) => {
        const tag = (el.tagName || '').toLowerCase();

        rewriteAttr(el, tag === 'link' ? 'href' : 'src');
      });

    $('[poster]').each((_, el) =>
      rewriteAttr(el, 'poster')
    );

    $('img[srcset],source[srcset]').each((_, el) => {
      const raw = $(el).attr('srcset');

      if (!raw) return;

      const next = raw.split(',').map(part => {
        const bits = part.trim().split(/\s+/);

        try {
          const target = urlToPath.get(
            new URL(bits[0], page.url).href
          );

          if (target)
            bits[0] = rel(filePath, target);

        } catch {}

        return bits.join(' ');
      }).join(', ');

      $(el).attr('srcset', next);
    });

    $('a[href]').each((_, el) => {
      try {
        const abs = new URL($(el).attr('href'), page.url);
        abs.hash = '';

        const target = pagePathMap.get(abs.href);

        if (target)
          $(el).attr('href', rel(filePath, target));

      } catch {}
    });

    const html = '<!DOCTYPE html>\n' + $.html();

    files.set(filePath, Buffer.from(html));

    page.localPath = filePath;
    page.outputBytes = Buffer.byteLength(html);
  });

  return {
    pages,
    files,
    errors,
    resourceCount: resourceMap.size,
    totalBytes: total,
    assetCount: urlToPath.size
  };
}

function staticDecode(source) {
  let out = String(source);
  const notes = [];

  const apply = (name, fn) => {
    const before = out;

    try {
      out = fn(out);

      if (out !== before)
        notes.push(name);

    } catch {}
  };

  apply('Unicode escapes', x =>
    x.replace(
      /\\u\{([\da-f]+)\}|\\u([\da-f]{4})/gi,
      (m, a, b) => {
        const n = parseInt(a || b, 16);

        return n <= 0x10ffff
          ? String.fromCodePoint(n)
          : m;
      }
    )
  );

  apply('Hex escapes', x =>
    x.replace(/\\x([\da-f]{2})/gi,
      (_, h) => String.fromCharCode(parseInt(h, 16))
    )
  );

  apply('HTML entities', x =>
    x.replace(
      /&(#x[\da-f]+|#\d+|amp|lt|gt|quot|apos|nbsp);/gi,
      (m, a) => {
        if (a[0] === '#') {
          const n = a[1].toLowerCase() === 'x'
            ? parseInt(a.slice(2), 16)
            : parseInt(a.slice(1), 10);

          return Number.isFinite(n) && n <= 0x10ffff
            ? String.fromCodePoint(n)
            : m;
        }

        return ({
          amp: '&',
          lt: '<',
          gt: '>',
          quot: '"',
          apos: "'",
          nbsp: ' '
        })[a.toLowerCase()] || m;
      }
    )
  );

  apply('String.fromCharCode literals', x =>
    x.replace(
      /String\.fromCharCode\((\s*\d+(?:\s*,\s*\d+){1,300}\s*)\)/g,
      (m, n) => {
        const a = n.split(',').map(v => Number(v.trim()));

        return a.every(v => v >= 0 && v <= 65535)
          ? JSON.stringify(String.fromCharCode(...a))
          : m;
      }
    )
  );

  apply('Base64 literals (text only)', x =>
    x.replace(
      /atob\(\s*(['"])([A-Za-z0-9+/]{16,}={0,2})\1\s*\)/g,
      (m, q, b) => {
        try {
          const d = Buffer.from(b, 'base64').toString('utf8');

          return d && /[\x20-\x7e\n\r\t]/.test(d)
            ? JSON.stringify(d)
            : m;

        } catch {
          return m;
        }
      }
    )
  );

  return { text: out, notes };
}

async function analyze({ source = '', type = 'auto', decode = true }) {
  source = String(source);

  if (source.length > 2_000_000)
    throw Object.assign(
      new Error('Source is larger than 2 MB.'),
      { status: 413 }
    );

  const t = type === 'auto' ? detect(source) : type.toLowerCase();
  const findings = [];

  let formatted = null;

  const decoded = decode === false
    ? { text: source, notes: [] }
    : staticDecode(source);

  if (['js', 'javascript'].includes(t)) {
    try {
      const ast = acorn.parse(source, {
        ecmaVersion: 'latest',
        sourceType: 'unambiguous',
        allowHashBang: true
      });

      let functions = 0;
      let calls = 0;
      let imports = 0;
      let strings = 0;

      (function walk(n) {
        if (!n || typeof n !== 'object') return;

        if (/Function/.test(n.type)) functions++;
        if (n.type === 'CallExpression') calls++;

        if (
          n.type === 'ImportDeclaration' ||
          (n.type === 'ExportNamedDeclaration' && n.source)
        ) imports++;

        if (n.type === 'Literal' && typeof n.value === 'string')
          strings++;

        for (const v of Object.values(n)) {
          if (Array.isArray(v))
            v.forEach(walk);
          else if (v && typeof v === 'object' && typeof v.type === 'string')
            walk(v);
        }
      })(ast);

      findings.push({
        engine: 'Acorn AST',
        ok: true,
        message: `Valid JavaScript syntax. ${functions} function nodes, ${calls} call expressions, ${imports} module references, ${strings} string literals.`
      });

    } catch (e) {
      findings.push({
        engine: 'Acorn AST',
        ok: false,
        message: `Syntax issue at line ${e.loc?.line || '?'}: ${e.message}`
      });
    }

    try {
      formatted = await prettier.format(source, {
        parser: 'babel',
        semi: true,
        singleQuote: true
      });
    } catch (e) {
      findings.push({
        engine: 'Prettier',
        ok: false,
        message: e.message
      });
    }

  } else if (t === 'css') {
    try {
      const root = postcss.parse(source);

      let rules = 0;
      let declarations = 0;

      root.walkRules(() => rules++);
      root.walkDecls(() => declarations++);

      findings.push({
        engine: 'PostCSS',
        ok: true,
        message: `Valid CSS parse. ${rules} rules and ${declarations} declarations.`
      });

    } catch (e) {
      findings.push({
        engine: 'PostCSS',
        ok: false,
        message: `Line ${e.line || '?'}: ${e.reason || e.message}`
      });
    }

    try {
      formatted = await prettier.format(source, {
        parser: 'css'
      });
    } catch (e) {
      findings.push({
        engine: 'Prettier',
        ok: false,
        message: e.message
      });
    }

  } else if (t === 'html') {
    const $ = cheerio.load(source);
    const missingAlt = $('img:not([alt])').length;

    findings.push({
      engine: 'Cheerio HTML parser',
      ok: true,
      message: `${$(' *').length} elements, ${$('script').length} script tags, ${$('link[rel~="stylesheet"]').length} stylesheets.`
    });

    findings.push({
      engine: 'SEO / Accessibility',
      ok: !!$('title').text().trim() && !missingAlt,
      message: `Title: ${$('title').text().trim() ? 'present' : 'missing'}; description: ${$('meta[name="description"]').attr('content') ? 'present' : 'missing'}; images missing alt: ${missingAlt}.`
    });

    try {
      formatted = await prettier.format(source, {
        parser: 'html'
      });
    } catch (e) {
      findings.push({
        engine: 'Prettier',
        ok: false,
        message: e.message
      });
    }

  } else if (t === 'json') {
    try {
      JSON.parse(source);

      findings.push({
        engine: 'JSON.parse',
        ok: true,
        message: 'Valid JSON.'
      });

      formatted = await prettier.format(source, {
        parser: 'json'
      });

    } catch (e) {
      findings.push({
        engine: 'JSON.parse',
        ok: false,
        message: e.message
      });
    }

  } else if (t === 'lua' || t === 'luau') {
    try {
      const ast = luaparse.parse(source, {
        luaVersion: '5.3',
        comments: true,
        scope: true
      });

      findings.push({
        engine: 'Lua parser',
        ok: true,
        message: `Lua syntax parsed. ${ast.body.length} top-level statements.`
      });

    } catch (e) {
      findings.push({
        engine: 'Lua parser',
        ok: false,
        message: e.message
      });
    }

  } else {
    findings.push({
      engine: 'Type detector',
      ok: true,
      message: `Detected ${t}. Static transforms available: ${decoded.notes.join(', ') || 'none'}.`
    });
  }

  return {
    type: t,
    findings,
    formatted,
    decoded: decoded.text,
    transforms: decoded.notes,
    disclaimer: 'Static analysis only. This tool does not execute downloaded or submitted code and cannot guarantee full deobfuscation.'
  };
}

function detect(s) {
  if (/<!doctype html|<html[\s>]/i.test(s))
    return 'html';

  if (/^\s*[\[{]/.test(s)) {
    try {
      JSON.parse(s);
      return 'json';
    } catch {}
  }

  if (/@media|@import|\{[^{}]*:[^{};]+;?\s*\}/.test(s) && !/<\w/.test(s))
    return 'css';

  if (/\blocal\s+\w+\s*=|\bthen\b[\s\S]*\bend\b/.test(s))
    return 'lua';

  if (/\b(const|let|var|function|import|export)\b/.test(s))
    return 'javascript';

  return 'text';
}

async function route(req, res) {
  const url = new URL(req.url, 'http://localhost');

  if (req.method === 'GET' && url.pathname === '/api/health') {
    return send(res, 200, {
      ok: true,
      service: 'MARAWAN DUMP',
      node: process.version,
      engines: [
        'Cheerio',
        'Acorn',
        'PostCSS',
        'Prettier',
        'Lua parser',
        'JSZip'
      ]
    });
  }

  if (req.method === 'POST' && url.pathname === '/api/analyze') {
    if (rateLimit(req, res)) return;

    const body = await readBody(req);

    return send(res, 200, await analyze(body));
  }

  if (req.method === 'POST' && url.pathname === '/api/scan') {
    if (rateLimit(req, res)) return;

    const body = await readBody(req);

    if (typeof body.url !== 'string')
      return send(res, 400, {
        error: 'Enter a valid website URL.'
      });

    let target;

    try {
      target = new URL(
        body.url.includes('://')
          ? body.url
          : 'https://' + body.url
      );
    } catch {
      return send(res, 400, {
        error: 'Invalid website URL.'
      });
    }

    const snap = await buildSnapshot(target.href);

    if (!snap.pages.length) {
      return send(res, 502, {
        error: 'No public HTML page could be retrieved.',
        details: snap.errors
      });
    }

    const main = snap.pages[0];

    const htmlAnalysis = await analyze({
      source: main.html,
      type: 'html'
    });

    return send(res, 200, {
      ok: true,
      target: main.url,
      title: main.title,
      pages: snap.pages.map(p => ({
        url: p.url,
        title: p.title,
        path: p.localPath
      })),
      assets: snap.assetCount,
      bytes: snap.totalBytes,
      files: snap.files.size,
      errors: snap.errors,
      findings: htmlAnalysis.findings,
      notes: [
        'Only publicly accessible front-end resources are included.',
        'Server-side code, databases, authenticated content and runtime-only data are not downloadable.'
      ]
    });
  }

  if (req.method === 'POST' && url.pathname === '/api/export') {
    if (rateLimit(req, res)) return;

    const body = await readBody(req);

    if (typeof body.url !== 'string')
      return send(res, 400, {
        error: 'Enter a valid website URL.'
      });

    let target;

    try {
      target = new URL(
        body.url.includes('://')
          ? body.url
          : 'https://' + body.url
      );
    } catch {
      return send(res, 400, {
        error: 'Invalid website URL.'
      });
    }

    const snap = await buildSnapshot(target.href);

    if (!snap.pages.length) {
      return send(res, 502, {
        error: 'Snapshot failed: no public HTML page was retrieved.',
        details: snap.errors
      });
    }

    const zip = new JSZip();

    for (const [name, data] of snap.files)
      zip.file(name, data);

    zip.file(
      'MARAWAN-REPORT.json',
      JSON.stringify({
        tool: 'MARAWAN DUMP',
        target: snap.pages[0].url,
        createdAt: new Date().toISOString(),
        pages: snap.pages.map(p => ({
          url: p.url,
          path: p.localPath,
          title: p.title
        })),
        assetCount: snap.assetCount,
        totalBytes: snap.totalBytes,
        errors: snap.errors,
        limitations: [
          'Public client-side snapshot only.',
          'No private server-side source, database, login-only content or runtime-generated state.'
        ]
      }, null, 2)
    );

    const buffer = await zip.generateAsync({
      type: 'nodebuffer',
      compression: 'DEFLATE',
      compressionOptions: {
        level: 6
      }
    });

    res.writeHead(200, {
      'Content-Type': 'application/zip',
      'Content-Disposition': 'attachment; filename="deobf-by-marawan.zip"',
      'Content-Length': buffer.length,
      'Cache-Control': 'no-store'
    });

    return res.end(buffer);
  }

  if (req.method === 'GET') {
    const pathname = decodeURIComponent(url.pathname);

    const target = pathname === '/'
      ? 'index.html'
      : pathname.replace(/^\/+/, '');

    const file = path.resolve(ROOT, target);

    if (!file.startsWith(ROOT + path.sep)) {
      res.writeHead(403);
      return res.end('Forbidden');
    }

    return fs.readFile(file, (err, data) => {
      if (err) {
        res.writeHead(404);
        return res.end('Not found');
      }

      const ext = path.extname(file);

      const types = {
        '.html': 'text/html; charset=utf-8',
        '.js': 'text/javascript; charset=utf-8',
        '.css': 'text/css; charset=utf-8',
        '.json': 'application/json; charset=utf-8'
      };

      res.writeHead(200, {
        'Content-Type': types[ext] || 'application/octet-stream',
        'X-Content-Type-Options': 'nosniff'
      });

      res.end(data);
    });
  }

  res.writeHead(405);
  res.end('Method not allowed');
}

const server = http.createServer((req, res) => {
  route(req, res).catch(e => {
    if (!res.headersSent) {
      send(res, e.status || 500, {
        error: e.name === 'AbortError'
          ? 'Remote request timed out.'
          : e.message || 'Internal server error.'
      });
    } else {
      res.destroy();
    }
  });
});

server.listen(PORT, '0.0.0.0', () => {
  console.log(`MARAWAN DUMP listening on ${PORT}`);
});
