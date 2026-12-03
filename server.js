'use strict';

const http = require('node:http');
const fs = require('node:fs');
const path = require('node:path');
const dns = require('node:dns').promises;
const net = require('node:net');
const { randomUUID } = require('node:crypto');
const cheerio = require('cheerio');
const acorn = require('acorn');
const postcss = require('postcss');
const { zipSync, strToU8 } = require('fflate');

const PORT = Number(process.env.PORT || 3000);
const ROOT = __dirname;
const PUBLIC = path.join(ROOT, 'public');
const MAX_BODY = 300 * 1024;
const MAX_RESOURCE = 256 * 1024;
const MAX_SCAN_BYTES = 1024 * 1024;
const MAX_PAGES = 6;
const MAX_ASSETS = 30;
const TIMEOUT_MS = 12000;
const rates = new Map();
const scans = new Map();

function ipv4Number(ip) {
  return ip.split('.').reduce((n, part) => ((n << 8) | Number(part)) >>> 0, 0);
}
function inV4(ip, network, bits) {
  const mask = bits === 0 ? 0 : (0xffffffff << (32 - bits)) >>> 0;
  return (ipv4Number(ip) & mask) === (ipv4Number(network) & mask);
}
function isPublicIPv4(ip) {
  if (net.isIP(ip) !== 4) return false;
  const blocked = [
    ['0.0.0.0', 8], ['10.0.0.0', 8], ['100.64.0.0', 10], ['127.0.0.0', 8],
    ['169.254.0.0', 16], ['172.16.0.0', 12], ['192.0.0.0', 24], ['192.0.2.0', 24],
    ['192.88.99.0', 24], ['192.168.0.0', 16], ['198.18.0.0', 15], ['198.51.100.0', 24],
    ['203.0.113.0', 24], ['224.0.0.0', 4], ['240.0.0.0', 4]
  ];
  return !blocked.some(([network, bits]) => inV4(ip, network, bits));
}
function isPublicIPv6(ip) {
  const clean = ip.toLowerCase().split('%')[0];
  if (net.isIP(clean) !== 6 || clean.startsWith('::ffff:')) return false;
  const first = parseInt(clean.split(':')[0] || '0', 16);
  if (first < 0x2000 || first > 0x3fff) return false; // Global unicast 2000::/3 only.
  if (clean.startsWith('2001:db8:') || clean.startsWith('2001:10:') || clean.startsWith('2002:')) return false;
  return true;
}
async function resolvePublic(host) {
  const normalized = host.toLowerCase().replace(/^\[|\]$/g, '');
  if (!normalized || normalized === 'localhost' || normalized.endsWith('.localhost') || normalized.endsWith('.local')) {
    throw new Error('مرفوض: الوجهة محلية وليست موقعاً عاماً.');
  }
  const family = net.isIP(normalized);
  if (family === 4) {
    if (!isPublicIPv4(normalized)) throw new Error('مرفوض: عنوان IP خاص أو محجوز.');
    return { address: normalized, family };
  }
  if (family === 6) {
    if (!isPublicIPv6(normalized)) throw new Error('مرفوض: عنوان IPv6 خاص أو محجوز.');
    return { address: normalized, family };
  }
  const addresses = await dns.lookup(normalized, { all: true, verbatim: true });
  if (!addresses.length || addresses.some(r => !(r.family === 4 ? isPublicIPv4(r.address) : isPublicIPv6(r.address)))) {
    throw new Error('مرفوض: DNS يشير إلى عنوان خاص أو محجوز.');
  }
  const selected = addresses.find(r => r.family === 4) || addresses[0];
  return { address: selected.address, family: selected.family };
}
function validateUrl(url) {
  if (!['http:', 'https:'].includes(url.protocol)) throw new Error('المسموح فقط روابط HTTP أو HTTPS.');
  if (url.username || url.password) throw new Error('الروابط التي تحتوي بيانات دخول غير مسموحة.');
  if (url.href.length > 2048) throw new Error('الرابط أطول من الحد المسموح.');
}
function rawRequest(url, pinned, signal, maxBytes) {
  return new Promise((resolve, reject) => {
    const transport = url.protocol === 'https:' ? require('node:https') : require('node:http');
    const hostname = url.hostname.replace(/^\[|\]$/g, '');
    const options = {
      protocol: url.protocol,
      hostname,
      port: url.port || (url.protocol === 'https:' ? 443 : 80),
      method: 'GET',
      path: `${url.pathname || '/'}${url.search}`,
      headers: {
        'User-Agent': 'MARAWAN-PRIV/2.0 public source inspector',
        Accept: 'text/html,application/javascript,text/css,application/json,image/*,*/*;q=0.5',
        'Accept-Encoding': 'identity'
      },
      agent: false,
      signal,
      lookup: (name, opts, callback) => {
        if (opts?.all) callback(null, [{ address: pinned.address, family: pinned.family }]);
        else callback(null, pinned.address, pinned.family);
      },
      servername: net.isIP(hostname) ? undefined : hostname
    };
    const req = transport.request(options, response => {
      const status = response.statusCode || 0;
      if ([301, 302, 303, 307, 308].includes(status)) {
        response.resume();
        resolve({ status, location: response.headers.location || '', headers: response.headers });
        return;
      }
      if (status < 200 || status >= 300) {
        response.resume();
        const err = new Error(`الموقع البعيد ردّ برمز HTTP ${status}.`);
        err.httpStatus = status;
        reject(err);
        return;
      }
      const declared = Number(response.headers['content-length'] || 0);
      if (declared > maxBytes) {
        response.destroy();
        reject(new Error(`حجم المورد يتجاوز ${Math.round(maxBytes / 1024)} KB.`));
        return;
      }
      const chunks = [];
      let size = 0;
      response.on('data', chunk => {
        size += chunk.length;
        if (size > maxBytes) {
          response.destroy(new Error(`حجم المورد يتجاوز ${Math.round(maxBytes / 1024)} KB.`));
          return;
        }
        chunks.push(chunk);
      });
      response.on('end', () => resolve({
        status,
        buffer: Buffer.concat(chunks),
        contentType: String(response.headers['content-type'] || ''),
        finalUrl: url.href
      }));
      response.on('error', reject);
    });
    req.setTimeout(TIMEOUT_MS, () => req.destroy(new Error('انتهت مهلة الاتصال بعد 12 ثانية.')));
    req.on('error', reject);
    req.end();
  });
}
async function fetchPublic(raw, signal, remaining) {
  let current;
  try { current = new URL(raw); } catch { throw new Error('الرابط غير صالح.'); }
  for (let hop = 0; hop <= 4; hop++) {
    if (signal?.aborted) throw new Error('تم إيقاف الفحص.');
    validateUrl(current);
    const pinned = await resolvePublic(current.hostname);
    const maxBytes = Math.max(1, Math.min(MAX_RESOURCE, remaining));
    const result = await rawRequest(current, pinned, signal, maxBytes);
    if (result.location) {
      if (hop === 4) throw new Error('تجاوز الموقع الحد الأقصى للتحويلات (4).');
      current = new URL(result.location, current);
      continue;
    }
    return { ...result, finalUrl: current.href, text: result.buffer.toString('utf8') };
  }
  throw new Error('تعذر إكمال سلسلة التحويلات.');
}
function rateLimited(req, res) {
  const ip = req.socket.remoteAddress || 'unknown';
  const now = Date.now();
  const item = rates.get(ip) || { start: now, count: 0 };
  if (now - item.start > 60000) { item.start = now; item.count = 0; }
  item.count++;
  rates.set(ip, item);
  if (item.count > 12) {
    json(res, 429, { error: 'طلبات كثيرة. انتظر دقيقة ثم أعد المحاولة.' });
    return true;
  }
  return false;
}
function json(res, status, value) {
  if (res.headersSent) return;
  const body = JSON.stringify(value);
  res.writeHead(status, {
    'Content-Type': 'application/json; charset=utf-8',
    'Cache-Control': 'no-store',
    'X-Content-Type-Options': 'nosniff'
  });
  res.end(body);
}
function readBody(req) {
  return new Promise((resolve, reject) => {
    let body = '';
    req.setEncoding('utf8');
    req.on('data', chunk => {
      body += chunk;
      if (Buffer.byteLength(body) > MAX_BODY) {
        reject(new Error('محتوى الطلب أكبر من الحد المسموح.'));
        req.destroy();
      }
    });
    req.on('end', () => {
      try { resolve(JSON.parse(body || '{}')); }
      catch { reject(new Error('صيغة JSON غير صالحة.')); }
    });
    req.on('error', reject);
  });
}
const extOf = url => {
  const ext = path.extname(new URL(url).pathname).toLowerCase();
  return /^\.[a-z0-9]{1,8}$/.test(ext) ? ext : '.bin';
};
function safeName(name) { return name.replace(/[^a-z0-9._-]/gi, '_').slice(0, 80) || 'resource'; }
function sendSse(res, event) {
  if (!res.destroyed && !res.writableEnded) res.write(`data: ${JSON.stringify(event)}\n\n`);
}

async function crawl(raw, signal, emit) {
  let consumed = 0;
  const pages = [];
  const scripts = [];
  const stylesheets = [];
  const assets = [];
  const errors = [];
  const queue = [new URL(raw).href];
  const seenPages = new Set();
  const seenResources = new Set();
  let origin = new URL(raw).origin;
  const note = (message, level = 'info') => emit({ type: 'log', level, message, at: new Date().toISOString() });
  while (queue.length && pages.length < MAX_PAGES && consumed < MAX_SCAN_BYTES) {
    if (signal.aborted) throw new Error('أُلغي الفحص بواسطة العميل.');
    const pageUrl = queue.shift();
    if (seenPages.has(pageUrl)) continue;
    seenPages.add(pageUrl);
    note(`جارٍ جلب الصفحة ${pages.length + 1}: ${pageUrl}`);
    try {
      const response = await fetchPublic(pageUrl, signal, MAX_SCAN_BYTES - consumed);
      consumed += response.buffer.length;
      if (!response.contentType.toLowerCase().includes('html') && !/^\s*(<!doctype html|<html)/i.test(response.text)) {
        note(`تجاوز مورد غير HTML كرابط صفحة: ${response.finalUrl}`, 'warn');
        continue;
      }
      const $ = cheerio.load(response.text);
      const title = $('title').first().text().trim() || new URL(response.finalUrl).hostname;
      pages.push({ url: response.finalUrl, title, status: response.status, html: response.text, size: response.buffer.length });
      note(`تم جلب HTML (${response.buffer.length.toLocaleString()} بايت): ${title}`, 'success');
      const addResource = (rawRef, type) => {
        if (!rawRef || /^(data:|javascript:|mailto:|tel:|#)/i.test(rawRef) || seenResources.size >= MAX_ASSETS) return;
        try {
          const u = new URL(rawRef, response.finalUrl);
          if (!['http:', 'https:'].includes(u.protocol) || seenResources.has(u.href)) return;
          seenResources.add(u.href);
          assets.push({ url: u.href, type, size: 0, status: 'queued' });
        } catch { /* malformed public references are ignored */ }
      };
      $('script[src]').each((_, el) => addResource($(el).attr('src'), 'javascript'));
      $('link[rel~="stylesheet"][href]').each((_, el) => addResource($(el).attr('href'), 'stylesheet'));
      $('img[src],source[src],video[src],audio[src],link[rel~="icon"][href]').each((_, el) => {
        addResource($(el).attr('src') || $(el).attr('href'), (el.tagName || 'asset').toLowerCase());
      });
      $('a[href]').each((_, el) => {
        if (queue.length + pages.length >= MAX_PAGES) return;
        try {
          const u = new URL($(el).attr('href'), response.finalUrl);
          u.hash = '';
          if (u.origin === origin && ['http:', 'https:'].includes(u.protocol) && !seenPages.has(u.href) && !queue.includes(u.href)) queue.push(u.href);
        } catch { /* ignore invalid links */ }
      });
    } catch (error) {
      errors.push({ url: pageUrl, error: error.message });
      note(`تعذّر جلب الصفحة: ${error.message}`, 'error');
    }
  }
  for (let i = 0; i < assets.length && consumed < MAX_SCAN_BYTES; i++) {
    if (signal.aborted) throw new Error('أُلغي الفحص بواسطة العميل.');
    const asset = assets[i];
    if (asset.status !== 'queued') continue;
    note(`جارٍ جلب مورد ${i + 1}/${assets.length}: ${asset.url}`);
    try {
      const response = await fetchPublic(asset.url, signal, MAX_SCAN_BYTES - consumed);
      consumed += response.buffer.length;
      asset.url = response.finalUrl;
      asset.type = asset.type || response.contentType || 'resource';
      asset.size = response.buffer.length;
      asset.contentType = response.contentType;
      asset.status = 'fetched';
      asset.filename = `assets/${String(i + 1).padStart(2, '0')}-${safeName(path.basename(new URL(response.finalUrl).pathname) || `resource${extOf(response.finalUrl)}`)}`;
      asset.buffer = response.buffer;
      if (asset.type === 'javascript') {
        asset.text = response.text;
        scripts.push({ url: response.finalUrl, text: response.text, size: response.buffer.length });
      } else if (asset.type === 'stylesheet') {
        asset.text = response.text;
        stylesheets.push({ url: response.finalUrl, text: response.text, size: response.buffer.length });
      }
      note(`تم جلب ${asset.type}: ${asset.size.toLocaleString()} بايت`, 'success');
    } catch (error) {
      asset.status = 'failed';
      asset.error = error.message;
      errors.push({ url: asset.url, error: error.message });
      note(`تعذّر جلب المورد: ${error.message}`, 'warn');
    }
  }
  if (queue.length) note(`بلغ الفحص حد الصفحات (${MAX_PAGES})؛ بقيت روابط دون فحص.`, 'warn');
  if (consumed >= MAX_SCAN_BYTES) note('بلغ الفحص ميزانية البيانات الإجمالية (1 MiB).', 'warn');
  const id = randomUUID();
  const scan = { id, createdAt: new Date().toISOString(), source: raw, pages, scripts, stylesheets, assets, errors, consumed };
  scans.set(id, scan);
  while (scans.size > 8) scans.delete(scans.keys().next().value);
  emit({ type: 'result', scanId: id, createdAt: scan.createdAt, source: raw, pages, scripts, stylesheets,
    assets: assets.map(({ buffer, ...item }) => item), errors, consumedBytes: consumed,
    limits: { maxPages: MAX_PAGES, maxAssets: MAX_ASSETS, maxScanBytes: MAX_SCAN_BYTES } });
  note(`انتهى الفحص. الصفحات: ${pages.length}، JavaScript: ${scripts.length}، CSS: ${stylesheets.length}، الموارد المجلوِبة: ${assets.filter(a => a.status === 'fetched').length}، المتعذّر: ${errors.length}، الحجم: ${consumed.toLocaleString()} بايت.`, 'success');
}
function analyze(body) {
  const source = String(body.source || '');
  if (Buffer.byteLength(source) > MAX_BODY) throw new Error('النص أكبر من حد 300 KB.');
  const type = String(body.type || '').toLowerCase();
  const findings = [];
  if (type === 'javascript' || type === 'js') {
    try {
      const ast = acorn.parse(source, { ecmaVersion: 'latest', sourceType: 'module', allowHashBang: true });
      let functions = 0, imports = 0, calls = 0;
      (function walk(node) {
        if (!node || typeof node !== 'object') return;
        if (/Function/.test(node.type)) functions++;
        if (node.type === 'ImportDeclaration') imports++;
        if (node.type === 'CallExpression') calls++;
        for (const value of Object.values(node)) {
          if (Array.isArray(value)) value.forEach(walk);
          else if (value && typeof value === 'object' && typeof value.type === 'string') walk(value);
        }
      })(ast);
      findings.push({ ok: true, engine: 'Acorn · محلل JavaScript', message: `صياغة سليمة؛ ${functions} دوال، ${imports} imports، ${calls} استدعاءات.` });
    } catch (error) {
      findings.push({ ok: false, engine: 'Acorn · محلل JavaScript', message: `خطأ صياغة قرب السطر ${error.loc?.line || '?'}: ${error.message}` });
    }
  } else if (type === 'css') {
    try {
      const root = postcss.parse(source);
      let rules = 0, declarations = 0;
      root.walkRules(() => rules++);
      root.walkDecls(() => declarations++);
      findings.push({ ok: true, engine: 'PostCSS · محلل CSS', message: `صياغة سليمة؛ ${rules} قواعد و${declarations} خصائص.` });
    } catch (error) {
      findings.push({ ok: false, engine: 'PostCSS · محلل CSS', message: `خطأ قرب السطر ${error.line || '?'}: ${error.reason || error.message}` });
    }
  } else if (type === 'html') {
    const $ = cheerio.load(source);
    const images = $('img').length;
    const missingAlt = $('img:not([alt])').length;
    findings.push({ ok: true, engine: 'Cheerio · محلل HTML', message: `تم تحليل ${$('*').length} عناصر و${$('script').length} وسوم script.` });
    findings.push({ ok: Boolean($('title').text().trim()), engine: 'فحص عنوان الصفحة', message: $('title').text().trim() ? `العنوان: ${$('title').text().trim()}` : 'لا يوجد عنوان <title> واضح.' });
    findings.push({ ok: Boolean($('html').attr('lang')), engine: 'فحص اللغة', message: $('html').attr('lang') ? `لغة الصفحة: ${$('html').attr('lang')}` : 'سمة lang غير موجودة في عنصر html.' });
    findings.push({ ok: missingAlt === 0, engine: 'فحص بدائل الصور', message: `${missingAlt} صور بلا alt من أصل ${images}.` });
  } else {
    throw new Error('اختر نوعاً مدعوماً: HTML أو JavaScript أو CSS.');
  }
  return findings;
}
async function formatSource(body) {
  const source = String(body.source || '');
  if (Buffer.byteLength(source) > MAX_BODY) throw new Error('النص أكبر من حد 300 KB.');
  const type = String(body.type || 'javascript').toLowerCase();
  const prettier = await import('prettier');
  const plugins = [];
  if (type === 'html') plugins.push((await import('prettier/plugins/html')).default);
  else if (type === 'css') plugins.push((await import('prettier/plugins/postcss')).default);
  else if (type === 'javascript' || type === 'js') plugins.push((await import('prettier/plugins/babel')).default, (await import('prettier/plugins/estree')).default);
  else throw new Error('نوع التنسيق غير مدعوم.');
  const parser = type === 'html' ? 'html' : type === 'css' ? 'css' : 'babel';
  return prettier.format(source, { parser, plugins, singleQuote: true, semi: true, printWidth: 90 });
}
function createZip(res, scan) {
  const files = {};
  const manifest = {
    tool: 'MARAWAN PRIV', source: scan.source, createdAt: scan.createdAt,
    notice: 'لقطة للمصادر العامة التي نجح جلبها فقط؛ ليست نسخة كاملة أو مضمونة لوظائف الموقع.',
    pages: [], scripts: [], stylesheets: [], assets: [], errors: scan.errors
  };
  scan.pages.forEach((page, index) => {
    const name = `pages/page-${String(index + 1).padStart(2, '0')}.html`;
    files[name] = strToU8(page.html);
    manifest.pages.push({ file: name, url: page.url, title: page.title, size: page.size });
  });
  scan.scripts.forEach((item, index) => {
    const name = `scripts/script-${String(index + 1).padStart(2, '0')}.js`;
    files[name] = strToU8(item.text);
    manifest.scripts.push({ file: name, url: item.url, size: item.size });
  });
  scan.stylesheets.forEach((item, index) => {
    const name = `styles/style-${String(index + 1).padStart(2, '0')}.css`;
    files[name] = strToU8(item.text);
    manifest.stylesheets.push({ file: name, url: item.url, size: item.size });
  });
  scan.assets.filter(item => item.buffer).forEach(item => {
    files[item.filename] = new Uint8Array(item.buffer);
    manifest.assets.push({ file: item.filename, url: item.url, type: item.type, size: item.size, contentType: item.contentType });
  });
  files['manifest.json'] = strToU8(JSON.stringify(manifest, null, 2));
  files['README.txt'] = strToU8('MARAWAN PRIV\nلقطة محدودة للمصادر العامة؛ راجع manifest.json.\nلا تضمن هذه الحزمة التشغيل دون اتصال أو نقل وظائف الخادم والمحتوى الخاص.\n');
  const output = Buffer.from(zipSync(files, { level: 6 }));
  res.writeHead(200, {
    'Content-Type': 'application/zip',
    'Content-Length': output.length,
    'Content-Disposition': `attachment; filename="MARAWAN-${scan.id.slice(0, 8)}.zip"`,
    'Cache-Control': 'no-store',
    'X-Content-Type-Options': 'nosniff'
  });
  res.end(output);
}

const server = http.createServer(async (req, res) => {
  const pathname = new URL(req.url || '/', 'http://localhost').pathname;
  if (req.method === 'GET' && pathname === '/api/health') return json(res, 200, { ok: true, service: 'MARAWAN PRIV', node: process.version });
  if (req.method === 'GET' && pathname === '/api/scan') {
    if (rateLimited(req, res)) return;
    const target = new URL(req.url, 'http://localhost').searchParams.get('url') || '';
    let parsed;
    try { parsed = new URL(target); validateUrl(parsed); await resolvePublic(parsed.hostname); }
    catch (error) { return json(res, 400, { error: error.message }); }
    res.writeHead(200, {
      'Content-Type': 'text/event-stream; charset=utf-8',
      'Cache-Control': 'no-cache, no-transform',
      Connection: 'keep-alive',
      'X-Accel-Buffering': 'no',
      'X-Content-Type-Options': 'nosniff'
    });
    res.write(': scan stream connected\n\n');
    const controller = new AbortController();
    res.on('close', () => controller.abort());
    sendSse(res, { type: 'log', level: 'info', message: `الرابط صالح وعام. بدء الفحص التلقائي: ${parsed.href}`, at: new Date().toISOString() });
    try {
      await crawl(parsed.href, controller.signal, event => sendSse(res, event));
      sendSse(res, { type: 'done' });
    } catch (error) {
      if (!controller.signal.aborted) sendSse(res, { type: 'failure', message: error.message });
    } finally {
      if (!res.writableEnded && !res.destroyed) res.end();
    }
    return;
  }
  if (req.method === 'POST' && ['/api/analyze', '/api/format', '/api/export'].includes(pathname)) {
    if (rateLimited(req, res)) return;
    try {
      const body = await readBody(req);
      if (pathname === '/api/analyze') return json(res, 200, { findings: analyze(body) });
      if (pathname === '/api/format') return json(res, 200, { formatted: await formatSource(body) });
      const scan = scans.get(String(body.scanId || ''));
      if (!scan) return json(res, 404, { error: 'نتيجة الفحص غير موجودة أو انتهت صلاحيتها؛ أعد الفحص.' });
      return createZip(res, scan);
    } catch (error) {
      const status = error.message.includes('أكبر من الحد') ? 413 : 400;
      return json(res, status, { error: error.message });
    }
  }
  if (req.method === 'GET') {
    let filePath;
    try { filePath = decodeURIComponent(pathname === '/' ? '/index.html' : pathname); }
    catch { res.writeHead(400); return res.end('Bad request'); }
    const fullPath = path.resolve(PUBLIC, `.${filePath}`);
    if (!fullPath.startsWith(PUBLIC + path.sep)) { res.writeHead(403); return res.end('Forbidden'); }
    fs.readFile(fullPath, (error, data) => {
      if (error) { res.writeHead(404); return res.end('Not found'); }
      const types = { '.html': 'text/html; charset=utf-8', '.js': 'text/javascript; charset=utf-8', '.css': 'text/css; charset=utf-8', '.json': 'application/json; charset=utf-8' };
      res.writeHead(200, {
        'Content-Type': types[path.extname(fullPath)] || 'application/octet-stream',
        'Cache-Control': 'no-cache',
        'X-Content-Type-Options': 'nosniff',
        'Referrer-Policy': 'no-referrer',
        'Content-Security-Policy': "default-src 'self'; script-src 'self'; style-src 'self'; connect-src 'self'; img-src 'self' data:; object-src 'none'; base-uri 'none'"
      });
      res.end(data);
    });
    return;
  }
  res.writeHead(405, { Allow: 'GET, POST' });
  res.end('Method not allowed');
});
server.listen(PORT, '0.0.0.0', () => console.log(`MARAWAN PRIV listening on ${PORT}`));
