// MARAWAN PRIV backend — Node.js 20+
'use strict';
const http = require('node:http');
const fs = require('node:fs');
const path = require('node:path');
const dns = require('node:dns').promises;
const net = require('node:net');
const cheerio = require('cheerio');
const acorn = require('acorn');
const postcss = require('postcss');
const archiver = require('archiver');

const PORT = Number(process.env.PORT || 3000);
const ROOT = __dirname;
const MAX_BODY = 4096;
const MAX_RESPONSE = 3 * 1024 * 1024;
const MAX_CRAWL_PAGES = 8;
const MAX_CRAWL_ASSETS = 45;
const TIMEOUT_MS = 15000;
const rate = new Map();

function isPrivateIPv4(ip) {
  const p = ip.split('.').map(Number);
  if (p.length !== 4 || p.some(n => !Number.isInteger(n) || n < 0 || n > 255)) return true;
  const [a,b] = p;
  return a===0 || a===10 || a===127 || a>=224 ||
    (a===100 && b>=64 && b<=127) || (a===169 && b===254) ||
    (a===172 && b>=16 && b<=31) || (a===192 && b===168) ||
    (a===192 && b===0) || (a===198 && (b===18 || b===19));
}

function isPrivateIPv6(ip) {
  const x = ip.toLowerCase().split('%')[0];
  return x==='::' || x==='::1' || x.startsWith('fc') || x.startsWith('fd') ||
    /^fe[89ab]/.test(x) || x.startsWith('ff') || x.startsWith('::ffff:');
}

async function assertPublicHost(url) {
  if (!['http:','https:'].includes(url.protocol)) throw new Error('Only HTTP and HTTPS URLs are allowed.');
  if (url.username || url.password) throw new Error('URLs containing credentials are not allowed.');
  const host = url.hostname.toLowerCase().replace(/^\[|\]$/g,'');
  if (!host || host==='localhost' || host.endsWith('.localhost') || host.endsWith('.local'))
    throw new Error('Blocked host: destination must be a public internet host.');
  const kind = net.isIP(host);
  if (kind===4 && isPrivateIPv4(host)) throw new Error('Blocked host: private or reserved IP address.');
  if (kind===6 && isPrivateIPv6(host)) throw new Error('Blocked host: private or reserved IPv6 address.');
  if (!kind) {
    const records = await dns.lookup(host, {all:true, verbatim:true});
    if (!records.length || records.some(r => r.family===4 ? isPrivateIPv4(r.address) : isPrivateIPv6(r.address)))
      throw new Error('Blocked host: DNS resolved to a private or reserved address.');
  }
}

function limited(req, res) {
  const ip = req.socket.remoteAddress || 'unknown';
  const now = Date.now(), entry = rate.get(ip) || {start:now,count:0};
  if (now-entry.start > 60000) { entry.start=now; entry.count=0; }
  entry.count++; rate.set(ip,entry);
  if (entry.count > 45) {
    send(res,429,{error:'Too many requests. Wait one minute and retry.'});
    return true;
  }
  return false;
}

function send(res,status,obj) {
  const body=JSON.stringify(obj);
  res.writeHead(status,{
    'Content-Type':'application/json; charset=utf-8',
    'Cache-Control':'no-store',
    'X-Content-Type-Options':'nosniff'
  });
  res.end(body);
}

async function fetchPublic(raw) {
  let current = new URL(raw);
  for (let hop=0; hop<=4; hop++) {
    await assertPublicHost(current);
    const controller = new AbortController();
    const timer=setTimeout(()=>controller.abort(),TIMEOUT_MS);
    let response;
    try {
      response=await fetch(current,{
        method:'GET',
        redirect:'manual',
        signal:controller.signal,
        headers:{
          'User-Agent':'MARAWAN-PRIV/1.0 (public asset inspector)',
          'Accept':'text/html,application/javascript,text/css,application/json,*/*;q=0.8'
        }
      });
    } finally {
      clearTimeout(timer);
    }

    if ([301,302,303,307,308].includes(response.status)) {
      if (hop===4) throw new Error('Too many redirects (limit: 4).');
      const loc=response.headers.get('location');
      if (!loc) throw new Error('Redirect response did not include a Location header.');
      current=new URL(loc,current);
      continue;
    }

    if (!response.ok) {
      const e=new Error(`Remote server returned HTTP ${response.status}.`);
      e.status=response.status;
      throw e;
    }

    const declared=Number(response.headers.get('content-length')||0);
    if (declared>MAX_RESPONSE) throw new Error('Remote response exceeds 3 MB limit.');

    const reader=response.body.getReader();
    const chunks=[];
    let total=0;

    while (true) {
      const {done,value}=await reader.read();
      if(done)break;
      total+=value.byteLength;
      if(total>MAX_RESPONSE){
        await reader.cancel();
        throw new Error('Remote response exceeds 3 MB limit.');
      }
      chunks.push(Buffer.from(value));
    }

    const buffer=Buffer.concat(chunks);
    return {
      text:buffer.toString('utf8'),
      buffer,
      status:response.status,
      finalUrl:current.href,
      contentType:response.headers.get('content-type')||''
    };
  }
  throw new Error('Unable to complete redirect chain.');
}

async function crawlPublicSite(raw) {
  const start = new URL(raw);
  const origin = start.origin;
  const queue = [start.href];
  const seenPages = new Set();
  const seenAssets = new Set();
  const pages = [];
  const scripts = [];
  const styles = [];
  const assets = [];
  const errors = [];

  while (queue.length && pages.length < MAX_CRAWL_PAGES && seenAssets.size < MAX_CRAWL_ASSETS) {
    const pageUrl = queue.shift();
    if (seenPages.has(pageUrl)) continue;
    seenPages.add(pageUrl);

    try {
      const fetched = await fetchPublic(pageUrl);
      const type = fetched.contentType.toLowerCase();

      if (!type.includes('text/html') && !/^\s*<!doctype html|^\s*<html/i.test(fetched.text)) continue;

      const $ = cheerio.load(fetched.text);

      pages.push({
        url: fetched.finalUrl,
        html: fetched.text,
        title: $('title').first().text().trim(),
        status: fetched.status
      });

      const addAsset = (kind, rawRef) => {
        if (!rawRef || /^(data:|javascript:|mailto:|tel:|#)/i.test(rawRef)) return;
        try {
          const u = new URL(rawRef, fetched.finalUrl);
          if (!['http:', 'https:'].includes(u.protocol) || seenAssets.has(u.href)) return;
          seenAssets.add(u.href);
          assets.push({type:kind,url:u.href});
          if (kind === 'javascript') scripts.push(u.href);
          if (kind === 'stylesheet') styles.push(u.href);
        } catch {}
      };

      $('script[src]').each((_, el) => addAsset('javascript', $(el).attr('src')));
      $('link[rel~="stylesheet"][href]').each((_, el) => addAsset('stylesheet', $(el).attr('href')));

      $('[src]').each((_, el) => {
        const tag = (el.tagName || '').toLowerCase();
        if (!['script'].includes(tag)) addAsset(tag || 'asset', $(el).attr('src'));
      });

      $('img[srcset],source[srcset]').each((_, el) => {
        String($(el).attr('srcset') || '').split(',').forEach(v =>
          addAsset('responsive-image', v.trim().split(/\s+/)[0])
        );
      });

      $('link[rel~="icon"][href],video[poster]').each((_, el) =>
        addAsset('media', $(el).attr('href') || $(el).attr('poster'))
      );

      $('a[href]').each((_, el) => {
        try {
          const u = new URL($(el).attr('href'), fetched.finalUrl);
          u.hash = '';
          if (u.origin === origin && ['http:', 'https:'].includes(u.protocol) &&
              !seenPages.has(u.href) && queue.length < MAX_CRAWL_PAGES) {
            queue.push(u.href);
          }
        } catch {}
      });
    } catch (e) {
      errors.push({url:pageUrl,error:e.message});
    }
  }

  const fetchGroup = async (urls, kind) => {
    const out = [];
    for (const url of urls.slice(0, MAX_CRAWL_ASSETS)) {
      try {
        const r = await fetchPublic(url);
        out.push({
          url:r.finalUrl,
          text:r.text,
          contentType:r.contentType,
          status:r.status,
          kind
        });
      } catch (e) {
        errors.push({url,error:e.message});
      }
    }
    return out;
  };

  const [js, css] = await Promise.all([
    fetchGroup(scripts, 'javascript'),
    fetchGroup(styles, 'stylesheet')
  ]);

  return {
    pages,
    scripts:js,
    stylesheets:css,
    assets,
    errors,
    limits:{
      maxPages:MAX_CRAWL_PAGES,
      maxAssets:MAX_CRAWL_ASSETS
    }
  };
}

function analyzeSource(body) {
  const source = String(body.source || '');
  const type = String(body.type || '').toLowerCase();
  const findings = [];

  if (type === 'javascript' || type === 'js') {
    try {
      const ast = acorn.parse(source,{
        ecmaVersion:'latest',
        sourceType:'module',
        allowHashBang:true
      });

      let functions=0, imports=0, calls=0;

      (function walk(n) {
        if (!n || typeof n !== 'object') return;
        if (/Function/.test(n.type)) functions++;
        if (n.type === 'ImportDeclaration') imports++;
        if (n.type === 'CallExpression') calls++;
        for (const k of Object.keys(n)) {
          const v=n[k];
          if (Array.isArray(v)) v.forEach(walk);
          else if (v && typeof v === 'object' && typeof v.type === 'string') walk(v);
        }
      })(ast);

      findings.push({
        engine:'Acorn JavaScript AST',
        ok:true,
        message:`Parsed successfully: ${functions} function nodes, ${imports} imports, ${calls} calls.`
      });
    } catch (e) {
      findings.push({
        engine:'Acorn JavaScript AST',
        ok:false,
        message:`Syntax parse issue at line ${e.loc?.line || '?'}: ${e.message}`
      });
    }
  } else if (type === 'css') {
    try {
      const root = postcss.parse(source);
      let rules=0,decls=0;
      root.walkRules(()=>rules++);
      root.walkDecls(()=>decls++);
      findings.push({
        engine:'PostCSS parser',
        ok:true,
        message:`Parsed successfully: ${rules} CSS rules and ${decls} declarations.`
      });
    } catch (e) {
      findings.push({
        engine:'PostCSS parser',
        ok:false,
        message:`CSS parse issue at line ${e.line || '?'}: ${e.reason || e.message}`
      });
    }
  } else if (type === 'html') {
    const $ = cheerio.load(source);
    findings.push({
      engine:'Cheerio HTML parser',
      ok:true,
      message:`${$('*').length} elements, ${$('script').length} script tags, ${$('link[rel~="stylesheet"]').length} stylesheets.`
    });

    if (!$('title').text().trim()) findings.push({
      engine:'SEO check',
      ok:false,
      message:'Missing or empty title element.'
    });

    if (!$('meta[name="description"]').attr('content')) findings.push({
      engine:'SEO check',
      ok:false,
      message:'Missing meta description.'
    });

    if (!$('html').attr('lang')) findings.push({
      engine:'Accessibility check',
      ok:false,
      message:'Missing html lang attribute.'
    });

    const images=$('img').length;
    const missing=$('img:not([alt])').length;

    findings.push({
      engine:'Accessibility check',
      ok:missing===0,
      message:`${missing} of ${images} images are missing alt attributes.`
    });
  }

  return findings;
}

const server=http.createServer(async(req,res)=>{
  if(req.method==='GET' && req.url==='/api/health') {
    return send(res,200,{
      ok:true,
      service:'MARAWAN PRIV',
      node:process.version
    });
  }

  if(req.method==='POST' && req.url==='/api/crawl') {
    if(limited(req,res))return;
    let body='';
    req.on('data',c=>{body+=c;if(body.length>MAX_BODY)req.destroy();});
    req.on('end',async()=>{
      try {
        const p=JSON.parse(body||'{}');
        if(typeof p.url!=='string'||p.url.length>2048)
          return send(res,400,{error:'Provide a valid URL.'});
        const u=new URL(p.url);
        await assertPublicHost(u);
        const data=await crawlPublicSite(u.href);
        send(res,200,data);
      } catch(e) {
        send(res,502,{error:e.message});
      }
    });
    return;
  }

  if(req.method==='POST' && req.url==='/api/analyze') {
    if(limited(req,res))return;
    let body='';
    req.on('data',c=>{body+=c;if(body.length>MAX_RESPONSE)req.destroy();});
    req.on('end',()=>{
      try {
        const p=JSON.parse(body||'{}');
        if(typeof p.source!=='string')
          return send(res,400,{error:'Source text is required.'});
        send(res,200,{findings:analyzeSource(p)});
      } catch(e) {
        send(res,400,{error:e.message});
      }
    });
    return;
  }

  if(req.method==='POST' && req.url==='/api/fetch') {
    if(limited(req,res))return;
    let body='';
    req.on('data',chunk=>{body+=chunk;if(body.length>MAX_BODY)req.destroy();});
    req.on('end',async()=>{
      try {
        const parsed=JSON.parse(body||'{}');
        if(typeof parsed.url!=='string'||parsed.url.length>2048)
          return send(res,400,{error:'Provide a valid URL (maximum 2048 characters).'});
        let url;
        try {url=new URL(parsed.url);}
        catch {return send(res,400,{error:'Invalid URL.'});}
        const result=await fetchPublic(url.href);
        send(res,200,result);
      } catch(e) {
        const status=e.status||(/Only HTTP|credentials|Blocked host|Invalid URL/i.test(e.message)?400:502);
        send(res,status,{
          error:e.name==='AbortError'?'Remote request timed out.':e.message,
          detail:e.cause?.code||''
        });
      }
    });
    return;
  }

  if(req.method==='POST' && req.url==='/api/format') {
    if(limited(req,res))return;
    let body='';
    req.on('data',c=>{body+=c;if(body.length>MAX_RESPONSE)req.destroy();});
    req.on('end',async()=>{
      try {
        const p=JSON.parse(body||'{}');
        if(typeof p.source!=='string')
          return send(res,400,{error:'Source text is required.'});
        if(p.source.length>MAX_RESPONSE)
          return send(res,413,{error:'Source exceeds the 3 MB limit.'});

        const kind=String(p.type||'javascript').toLowerCase();
        const prettier=await import('prettier');
        const plugins=[];

        if(kind==='html') plugins.push((await import('prettier/plugins/html')).default);
        else if(kind==='css') plugins.push((await import('prettier/plugins/postcss')).default);
        else plugins.push(
          (await import('prettier/plugins/babel')).default,
          (await import('prettier/plugins/estree')).default
        );

        const parser=kind==='html'?'html':kind==='css'?'css':'babel';
        const formatted=await prettier.format(p.source,{
          parser,
          plugins,
          singleQuote:true,
          semi:true,
          printWidth:90
        });

        send(res,200,{formatted});
      } catch(e) {
        send(res,400,{error:'Could not format this source: '+e.message});
      }
    });
    return;
  }

  if(req.method==='POST' && req.url==='/api/export-zip') {
    if(limited(req,res))return;
    let body='';

    req.on('data',c=>{body+=c;if(body.length>MAX_BODY)req.destroy();});
    req.on('end',async()=>{
      try {
        const p=JSON.parse(body||'{}');
        if(typeof p.url!=='string'||p.url.length>2048)
          return send(res,400,{error:'Provide a valid URL.'});

        const target=new URL(p.url);
        await assertPublicHost(target);
        const data=await crawlPublicSite(target.href);

        const siteName=(target.hostname.replace(/^www\./i,'')||'website')
          .replace(/[^a-z0-9.-]/gi,'_')
          .replace(/\.+/g,'.');

        const zipName=`${siteName}_BY_MARAWAN.zip`;

        res.writeHead(200,{
          'Content-Type':'application/zip',
          'Content-Disposition':`attachment; filename="${zipName}"`,
          'Cache-Control':'no-store',
          'X-Content-Type-Options':'nosniff'
        });

        const zip=archiver('zip',{zlib:{level:6}});
        zip.on('error',err=>{
          if(!res.headersSent)send(res,500,{error:err.message});
          else res.destroy(err);
        });

        zip.pipe(res);

        const manifest={
          brand:'MARAWAN PRIV',
          source:target.href,
          createdAt:new Date().toISOString(),
          note:'This is a source snapshot. Server-side features, authenticated content, and external runtime dependencies may not work offline.',
          pages:[],
          scripts:[],
          stylesheets:[],
          assets:[],
          errors:data.errors||[]
        };

        (data.pages||[]).forEach((item,i)=>{
          const name=`pages/page-${String(i+1).padStart(2,'0')}.html`;
          zip.append(item.html||'',{name});
          manifest.pages.push({
            file:name,
            url:item.url,
            title:item.title||''
          });
        });

        (data.scripts||[]).forEach((item,i)=>{
          const name=`scripts/script-${String(i+1).padStart(2,'0')}.js`;
          zip.append(item.text||'',{name});
          manifest.scripts.push({file:name,url:item.url});
        });

        (data.stylesheets||[]).forEach((item,i)=>{
          const name=`styles/style-${String(i+1).padStart(2,'0')}.css`;
          zip.append(item.text||'',{name});
          manifest.stylesheets.push({file:name,url:item.url});
        });

        let assetIndex=0;

        for(const item of (data.assets||[]).slice(0,MAX_CRAWL_ASSETS)) {
          try {
            const fetched=await fetchPublic(item.url);
            const ext=(new URL(fetched.finalUrl)).pathname.match(/\.[a-z0-9]{1,8}$/i)?.[0]||'.bin';
            const name=`assets/asset-${String(++assetIndex).padStart(3,'0')}${ext}`;
            zip.append(fetched.buffer,{name});
            manifest.assets.push({
              file:name,
              url:fetched.finalUrl,
              type:item.type,
              contentType:fetched.contentType
            });
          } catch(e) {
            manifest.errors.push({url:item.url,error:e.message});
          }
        }

        zip.append(JSON.stringify(manifest,null,2),{name:'manifest.json'});
        zip.append(
          'MARAWAN PRIV — website source snapshot\n\nOpen manifest.json for the file map.\nThis archive is a source snapshot, not a guaranteed offline clone.\n',
          {name:'README.txt'}
        );

        await zip.finalize();
      } catch(e) {
        if(!res.headersSent)send(res,e.status||400,{error:e.message});
        else res.destroy(e);
      }
    });
    return;
  }

  if(req.method==='GET') {
    const pathname=decodeURIComponent((req.url||'/').split('?')[0]);
    const target=pathname==='/'?'index.html':pathname.replace(/^\/+/,'');
    const file=path.resolve(ROOT,target);

    if(!file.startsWith(ROOT+path.sep)) {
      res.writeHead(403);
      return res.end('Forbidden');
    }

    fs.readFile(file,(err,data)=>{
      if(err) {
        res.writeHead(404);
        return res.end('Not found');
      }

      const ext=path.extname(file);
      const types={
        '.html':'text/html; charset=utf-8',
        '.js':'text/javascript; charset=utf-8',
        '.css':'text/css; charset=utf-8',
        '.txt':'text/plain; charset=utf-8'
      };

      res.writeHead(200,{
        'Content-Type':types[ext]||'application/octet-stream',
        'X-Content-Type-Options':'nosniff'
      });
      res.end(data);
    });
    return;
  }

  res.writeHead(405);
  res.end('Method not allowed');
});

server.listen(PORT,'0.0.0.0',()=>console.log(`MARAWAN PRIV listening on ${PORT}`));
