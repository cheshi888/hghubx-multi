// HPP 1.0 (HGhub plugin) adapter: wraps a single-file HPP plugin into the
// HGhubX QuickJS source contract. The plugin code is spliced between the
// prelude and epilogue with `export const meta` / `export default` rewritten.
const __hppHost = host;
function __hppBytesToB64(bytes) {
  return __hppHost.crypto.base64EncodeBytes(bytes).b64;
}
function __hppToBytes(data) {
  if (typeof data === "string") return __hppHost.crypto.utf8ToBytes(data);
  if (data instanceof Uint8Array) return data;
  if (Array.isArray(data)) return new Uint8Array(data);
  if (data && data.buffer) return new Uint8Array(data.buffer, data.byteOffset || 0, data.byteLength);
  return new Uint8Array(0);
}
class __HppPluginError extends Error {
  constructor(code, message, options) {
    super(message || code || "plugin error");
    this.code = code || "INTERNAL";
    if (options && typeof options === "object") {
      if (options.retryable !== undefined) this.retryable = options.retryable;
      if (options.retryAfterSec !== undefined) this.retryAfterSec = options.retryAfterSec;
      if (options.details !== undefined) this.details = options.details;
    }
  }
}
// --- URL / URLSearchParams polyfill (QuickJS sandbox has neither) ---
class URLSearchParams {
  constructor(init) {
    this._pairs = [];
    if (typeof init === "string") {
      const s = init.charAt(0) === "?" ? init.slice(1) : init;
      if (s) for (const part of s.split("&")) {
        if (!part) continue;
        const eq = part.indexOf("=");
        const k = eq >= 0 ? part.slice(0, eq) : part;
        const v = eq >= 0 ? part.slice(eq + 1) : "";
        this._pairs.push([__hppDecodeForm(k), __hppDecodeForm(v)]);
      }
    } else if (init && typeof init === "object") {
      for (const k of Object.keys(init)) this._pairs.push([k, String(init[k])]);
    }
  }
  get(k) { const p = this._pairs.find((x) => x[0] === k); return p ? p[1] : null; }
  getAll(k) { return this._pairs.filter((x) => x[0] === k).map((x) => x[1]); }
  has(k) { return this._pairs.some((x) => x[0] === k); }
  set(k, v) { this.delete(k); this._pairs.push([k, String(v)]); }
  append(k, v) { this._pairs.push([k, String(v)]); }
  delete(k) { this._pairs = this._pairs.filter((x) => x[0] !== k); }
  toString() {
    return this._pairs.map(([k, v]) => encodeURIComponent(k) + "=" + encodeURIComponent(v)).join("&");
  }
  [Symbol.iterator]() { return this._pairs[Symbol.iterator](); }
}
function __hppDecodeForm(s) {
  try { return decodeURIComponent(String(s).replace(/\+/g, " ")); } catch (e) { return String(s); }
}
class URL {
  constructor(raw, base) {
    let s = String(raw || "").trim();
    if (base !== undefined && base !== null && !/^[a-zA-Z][a-zA-Z0-9+.-]*:/.test(s)) {
      const b = new URL(String(base));
      if (s.startsWith("//")) s = b.protocol + s;
      else if (s.startsWith("/")) s = b.origin + s;
      else if (s.startsWith("?")) s = b.origin + b.pathname + s;
      else if (s.startsWith("#")) s = b.origin + b.pathname + b.search + s;
      else {
        const dir = b.pathname.slice(0, b.pathname.lastIndexOf("/") + 1);
        s = b.origin + __hppNormalizePath(dir + s);
      }
    }
    const m = /^([a-zA-Z][a-zA-Z0-9+.-]*):\/\/([^/?#]*)([^?#]*)(\?[^#]*)?(#.*)?$/.exec(s);
    if (!m) {
      const m2 = /^([a-zA-Z][a-zA-Z0-9+.-]*):([^?#]*)(\?[^#]*)?(#.*)?$/.exec(s);
      if (!m2) throw new TypeError("Invalid URL: " + s);
      this.protocol = m2[1].toLowerCase() + ":";
      this.host = ""; this.hostname = ""; this.port = "";
      this.pathname = m2[2] || ""; this.search = m2[3] || ""; this.hash = m2[4] || "";
      this.origin = "null"; this.username = ""; this.password = "";
    } else {
      this.protocol = m[1].toLowerCase() + ":";
      let authority = m[2];
      this.username = ""; this.password = "";
      const at = authority.lastIndexOf("@");
      if (at >= 0) {
        const cred = authority.slice(0, at);
        const colon = cred.indexOf(":");
        this.username = colon >= 0 ? cred.slice(0, colon) : cred;
        this.password = colon >= 0 ? cred.slice(colon + 1) : "";
        authority = authority.slice(at + 1);
      }
      const portMatch = /:(\d+)$/.exec(authority);
      this.port = portMatch ? portMatch[1] : "";
      this.hostname = (portMatch ? authority.slice(0, -portMatch[0].length) : authority).toLowerCase();
      this.host = this.port ? this.hostname + ":" + this.port : this.hostname;
      this.pathname = m[3] || "/";
      this.search = m[4] || "";
      this.hash = m[5] || "";
      this.origin = this.protocol + "//" + this.host;
    }
    this.searchParams = new URLSearchParams(this.search);
  }
  get href() {
    const q = this.searchParams.toString();
    const search = q ? "?" + q : this.search;
    if (this.host) return this.protocol + "//" + this.host + this.pathname + search + this.hash;
    return this.protocol + this.pathname + search + this.hash;
  }
  set href(v) { const u = new URL(v); Object.assign(this, u); }
  toString() { return this.href; }
  toJSON() { return this.href; }
}
function __hppNormalizePath(p) {
  const parts = p.split("/");
  const out = [];
  for (const part of parts) {
    if (part === ".") continue;
    if (part === "..") { out.pop(); continue; }
    out.push(part);
  }
  let r = out.join("/");
  if (!r.startsWith("/")) r = "/" + r;
  return r;
}
const TextEncoder = class { encode(s) { return __hppHost.crypto.utf8ToBytes(String(s || "")); } };
const TextDecoder = class {
  constructor(label) { this.encoding = String(label || "utf-8").toLowerCase(); }
  decode(bytes) { return __hppHost.crypto.bytesToUtf8(__hppToBytes(bytes)); }
};
function atob(s) {
  const bytes = __hppHost.crypto.base64DecodeBytes(String(s || ""));
  let out = "";
  for (let i = 0; i < bytes.length; i++) out += String.fromCharCode(bytes[i]);
  return out;
}
function btoa(s) {
  const str = String(s || "");
  const bytes = new Uint8Array(str.length);
  for (let i = 0; i < str.length; i++) bytes[i] = str.charCodeAt(i) & 0xff;
  return __hppBytesToB64(bytes);
}
const console = { log() {}, info() {}, warn() {}, error() {}, debug() {} };
function setTimeout(fn) { if (typeof fn === "function") Promise.resolve().then(fn); return 0; }
function clearTimeout() {}
function setInterval() { return 0; }
function clearInterval() {}

// --- hg host API over HGhubX host ---
function __hppMeta() { return typeof __HPP_META__ !== "undefined" ? __HPP_META__ : {}; }
function __hppCookieKey(url) {
  try { return "hpp_cookie_" + new URL(url).hostname; } catch (e) { return null; }
}
async function __hppFetch(req) {
  req = req || {};
  let url = String(req.url || "");
  if (req.query && typeof req.query === "object") {
    const qs = Object.keys(req.query)
      .filter((k) => req.query[k] !== undefined && req.query[k] !== null)
      .map((k) => encodeURIComponent(k) + "=" + encodeURIComponent(String(req.query[k])))
      .join("&");
    if (qs) url += (url.indexOf("?") >= 0 ? "&" : "?") + qs;
  }
  const headers = {};
  const defaults = (__hppMeta() && __hppMeta().defaultHeaders) || {};
  for (const k of Object.keys(defaults)) headers[k] = defaults[k];
  if (req.headers) for (const k of Object.keys(req.headers)) headers[k] = req.headers[k];
  if (req.credentials !== "omit") {
    const ck = __hppCookieKey(url);
    if (ck && !Object.keys(headers).some((k) => k.toLowerCase() === "cookie")) {
      try {
        const saved = __hppHost.storage.get(ck);
        if (saved) headers.Cookie = saved;
      } catch (e) {}
    }
  }
  let body;
  let bodyB64;
  if (req.body !== undefined && req.body !== null) {
    if (typeof req.body === "string") body = req.body;
    else if (req.body instanceof Uint8Array || Array.isArray(req.body)) bodyB64 = __hppBytesToB64(__hppToBytes(req.body));
    else if (req.body.json !== undefined) {
      body = JSON.stringify(req.body.json);
      if (!Object.keys(headers).some((k) => k.toLowerCase() === "content-type")) headers["Content-Type"] = "application/json";
    } else if (req.body.form && typeof req.body.form === "object") {
      body = Object.keys(req.body.form)
        .map((k) => encodeURIComponent(k) + "=" + encodeURIComponent(String(req.body.form[k])))
        .join("&");
      if (!Object.keys(headers).some((k) => k.toLowerCase() === "content-type")) headers["Content-Type"] = "application/x-www-form-urlencoded";
    }
  }
  const method = String(req.method || "GET").toUpperCase();
  const payload = {
    url,
    method,
    headers,
    timeoutMs: req.timeoutMs || 15000,
    redirect: req.redirect === "manual" ? "manual" : "follow",
    responseType: req.responseType === "bytes" ? "base64" : "text",
  };
  if (body !== undefined) payload.body = body;
  if (bodyB64 !== undefined) payload.bodyB64 = bodyB64;
  const retries = method === "GET" || method === "HEAD" ? Math.min(2, Math.max(0, req.retry || 0)) : 0;
  let lastErr;
  for (let attempt = 0; attempt <= retries; attempt++) {
    try {
      const res = await __hppHost.fetchAsync(payload);
      if (res.status >= 500 && attempt < retries) continue;
      const respHeaders = {};
      if (res.headers) for (const k of Object.keys(res.headers)) respHeaders[k.toLowerCase()] = res.headers[k];
      let data;
      if (req.responseType === "bytes") {
        data = res.bodyBase64 ? __hppHost.crypto.base64DecodeBytes(res.bodyBase64) : new Uint8Array(0);
      } else if (req.responseType === "json") {
        try { data = JSON.parse(String(res.text || "")); }
        catch (e) { throw new __HppPluginError("UPSTREAM_CHANGED", "response is not valid JSON"); }
      } else {
        data = String(res.text || "");
      }
      return {
        status: res.status,
        ok: !!res.ok,
        url: res.url || url,
        headers: respHeaders,
        setCookies: [],
        data,
        fromCache: false,
      };
    } catch (e) {
      lastErr = e;
      if (e instanceof __HppPluginError) throw e;
    }
  }
  throw new __HppPluginError("NETWORK", String((lastErr && lastErr.message) || lastErr || "network error"));
}
class __HppNode {
  constructor(html, text, attrs, tag) {
    this._html = html || "";
    this._text = text;
    this._attrs = attrs || {};
    this.tag = tag || "#document";
  }
  select(selector) {
    let rows = [];
    try { rows = __hppHost.htmlQuery(this._html, String(selector)) || []; } catch (e) { rows = []; }
    return rows.map((r) => new __HppNode(r.html || "", r.text || "", r.attrs || {}, ""));
  }
  first(selector) {
    const rows = this.select(selector);
    return rows.length ? rows[0] : null;
  }
  text() {
    if (this._text !== undefined && this._text !== null) return String(this._text).replace(/\s+/g, " ").trim();
    return String(this._html || "")
      .replace(/<script[\s\S]*?<\/script>/gi, " ")
      .replace(/<style[\s\S]*?<\/style>/gi, " ")
      .replace(/<[^>]+>/g, " ")
      .replace(/&nbsp;/gi, " ").replace(/&amp;/gi, "&").replace(/&lt;/gi, "<").replace(/&gt;/gi, ">")
      .replace(/\s+/g, " ").trim();
  }
  ownText() { return this.text(); }
  attr(name) {
    const v = this._attrs[String(name).toLowerCase()];
    return v === undefined ? null : v;
  }
  attrs() { return Object.assign({}, this._attrs); }
  html() { return this._html; }
  outerHtml() { return this._html; }
  parent() { return null; }
  children() { return this.select(":scope > *"); }
}
const hg = {
  PluginError: __HppPluginError,
  env: {
    platform: "ios",
    appVersion: "hghubx-multi",
    protocolVersion: "1.0.0-dev",
    media: { codecs: ["h264", "hevc", "av1"] },
    features: [],
  },
  endpoint: {
    current: null,
    url(path) { throw new __HppPluginError("UNSUPPORTED", "no endpoint selected"); },
  },
  http: { fetch: __hppFetch },
  cookies: {
    async get(params) {
      const ck = params && __hppCookieKey(params.url);
      if (!ck) return [];
      let saved = null;
      try { saved = __hppHost.storage.get(ck); } catch (e) {}
      if (!saved) return [];
      return saved.split(/;\s*/).filter(Boolean).map((pair) => {
        const eq = pair.indexOf("=");
        return { name: eq >= 0 ? pair.slice(0, eq) : pair, value: eq >= 0 ? pair.slice(eq + 1) : "" };
      });
    },
    async set(params) {
      const ck = params && __hppCookieKey(params.url);
      const cookie = params && params.cookie;
      if (!ck || !cookie || !cookie.name) return;
      let pairs = [];
      try {
        const saved = __hppHost.storage.get(ck);
        if (saved) pairs = saved.split(/;\s*/).filter(Boolean).filter((p) => p.split("=")[0] !== cookie.name);
      } catch (e) {}
      pairs.push(cookie.name + "=" + (cookie.value || ""));
      try { __hppHost.storage.set(ck, pairs.join("; ")); } catch (e) {}
    },
    async clear(params) {
      const ck = params && params.url ? __hppCookieKey(params.url) : null;
      if (ck) { try { __hppHost.storage.set(ck, null); } catch (e) {} }
    },
  },
  storage: {
    async get(key) {
      try {
        const raw = __hppHost.storage.get("hpp:" + key);
        if (raw === null || raw === undefined) return undefined;
        const parsed = JSON.parse(raw);
        if (parsed && typeof parsed === "object" && parsed.__hpp_exp && Date.now() > parsed.__hpp_exp) return undefined;
        return parsed && typeof parsed === "object" && "__hpp_v" in parsed ? parsed.__hpp_v : parsed;
      } catch (e) { return undefined; }
    },
    async set(key, value, options) {
      const wrapped = { __hpp_v: value };
      if (options && options.ttlSec) wrapped.__hpp_exp = Date.now() + options.ttlSec * 1000;
      __hppHost.storage.set("hpp:" + key, JSON.stringify(wrapped));
    },
    async delete(key) { try { __hppHost.storage.set("hpp:" + key, null); } catch (e) {} },
    async keys() { return []; },
    async clear() {},
  },
  crypto: {
    digest(algorithm, data) {
      const bytes = __hppToBytes(data);
      const out = __hppHost.crypto.hash({ alg: String(algorithm).toLowerCase(), dataB64: __hppBytesToB64(bytes) });
      return __hppHost.crypto.hexDecodeBytes(out.hex);
    },
    hmac(algorithm, key, data) {
      const fn = { md5: "hmacMd5", sha1: "hmacSha1", sha256: "hmacSha256", sha512: "hmacSha512" }[String(algorithm).toLowerCase()];
      if (!fn) throw new __HppPluginError("UNSUPPORTED", "hmac " + algorithm);
      const out = __hppHost.crypto[fn]({
        keyB64: __hppBytesToB64(__hppToBytes(key)),
        dataB64: __hppBytesToB64(__hppToBytes(data)),
      });
      return __hppHost.crypto.hexDecodeBytes(out.hex);
    },
    aesEncrypt(params, data) { return __hppAes(params, data, true); },
    aesDecrypt(params, data) { return __hppAes(params, data, false); },
    rsaEncrypt() { throw new __HppPluginError("UNSUPPORTED", "rsaEncrypt not supported by adapter"); },
    randomBytes(length) {
      const len = Math.max(1, Math.min(65536, length || 16));
      const out = new Uint8Array(len);
      let off = 0;
      while (off < len) {
        const chunk = __hppHost.crypto.base64DecodeBytes(__hppHost.crypto.randomBytes(Math.min(256, len - off)).b64);
        out.set(chunk, off);
        off += chunk.length;
      }
      return out;
    },
    randomUUID() {
      const b = hg.crypto.randomBytes(16);
      b[6] = (b[6] & 0x0f) | 0x40;
      b[8] = (b[8] & 0x3f) | 0x80;
      const hex = __hppHost.crypto.hexEncodeBytes(b);
      return hex.slice(0, 8) + "-" + hex.slice(8, 12) + "-" + hex.slice(12, 16) + "-" + hex.slice(16, 20) + "-" + hex.slice(20);
    },
  },
  codec: {
    base64Encode(data, options) {
      const out = __hppHost.crypto.base64EncodeBytes(__hppToBytes(data));
      let s = options && options.urlSafe ? out.b64url : out.b64;
      if (options && options.pad === false) s = s.replace(/=+$/, "");
      return s;
    },
    base64Decode(text) { return __hppHost.crypto.base64DecodeBytes(String(text || "")); },
    hexEncode(data) { return __hppHost.crypto.hexEncodeBytes(__hppToBytes(data)); },
    hexDecode(text) { return __hppHost.crypto.hexDecodeBytes(String(text || "")); },
    utf8Encode(text) { return __hppHost.crypto.utf8ToBytes(String(text || "")); },
    utf8Decode(data) { return __hppHost.crypto.bytesToUtf8(__hppToBytes(data)); },
    decodeText(data, charset) {
      if (charset && !/^utf-?8$/i.test(charset)) throw new __HppPluginError("UNSUPPORTED", "charset " + charset);
      return __hppHost.crypto.bytesToUtf8(__hppToBytes(data));
    },
  },
  html: {
    parse(html) { return new __HppNode(String(html || ""), null, {}, "#document"); },
  },
  settings: {
    get(key) {
      const defs = (__hppMeta() && __hppMeta().settings) || [];
      const found = Array.isArray(defs) ? defs.find((s) => s && s.key === key) : null;
      return found ? found.default : undefined;
    },
    getAll() {
      const out = {};
      const defs = (__hppMeta() && __hppMeta().settings) || [];
      if (Array.isArray(defs)) for (const s of defs) if (s && s.key) out[s.key] = s.default;
      return out;
    },
  },
  log: { debug() {}, info() {}, warn() {}, error() {} },
  webview: {
    async open() { throw new __HppPluginError("UNSUPPORTED", "webview not supported by adapter"); },
  },
};
function __hppAes(params, data, encrypt) {
  params = params || {};
  const mode = String(params.mode || "cbc").toLowerCase();
  const input = {
    keyB64: __hppBytesToB64(__hppToBytes(params.key)),
    padding: params.padding === "none" ? "none" : "pkcs7",
  };
  if (params.iv) input.ivB64 = __hppBytesToB64(__hppToBytes(params.iv));
  const bytes = __hppToBytes(data);
  let fn;
  if (mode === "cbc") fn = encrypt ? "aesCbcEncrypt" : "aesCbcDecrypt";
  else if (mode === "ecb") fn = encrypt ? "aesEcbEncrypt" : "aesEcbDecrypt";
  else if (mode === "ctr") fn = encrypt ? "aesCtrEncrypt" : "aesCtrDecrypt";
  else if (mode === "gcm") fn = encrypt ? "aesGcmEncrypt" : "aesGcmDecrypt";
  else throw new __HppPluginError("UNSUPPORTED", "aes mode " + mode);
  if (encrypt) input.plaintextB64 = __hppBytesToB64(bytes);
  else input.ciphertextB64 = __hppBytesToB64(bytes);
  if (params.aad) input.aadB64 = __hppBytesToB64(__hppToBytes(params.aad));
  const out = __hppHost.crypto[fn](input);
  const b64 = encrypt ? out.ciphertextB64 : out.plaintextB64;
  return __hppHost.crypto.base64DecodeBytes(b64);
}

// --- HGhubX contract mapping ---
let __hppPlugin = null;
function __hppGetPlugin() {
  if (!__hppPlugin) {
    if (typeof __HPP_FACTORY__ !== "function") throw new Error("HPP plugin factory missing");
    __hppPlugin = __HPP_FACTORY__(hg) || {};
  }
  return __hppPlugin;
}
function __hppCtx() {
  return { signal: { aborted: false, addEventListener() {}, removeEventListener() {} }, deadline: null };
}
function __hppHashId(str) {
  const hex = __hppHost.crypto.sha256Hex(String(str));
  const n = parseInt(hex.slice(0, 13), 16);
  return n > 0 ? n : 1;
}
function __hppReadBucket(bucket) {
  try {
    const raw = __hppHost.storage.get("hpp_id_" + bucket);
    const obj = raw ? JSON.parse(raw) : {};
    return obj && typeof obj === "object" ? obj : {};
  } catch (e) { return {}; }
}
function __hppRememberIds(pairs) {
  const byBucket = {};
  for (const [num, str] of pairs) {
    const bucket = num % 4;
    if (!byBucket[bucket]) byBucket[bucket] = __hppReadBucket(bucket);
    byBucket[bucket][String(num)] = str;
  }
  for (const bucket of Object.keys(byBucket)) {
    let obj = byBucket[bucket];
    const keys = Object.keys(obj);
    if (keys.length > 250) {
      const trimmed = {};
      for (const k of keys.slice(keys.length - 250)) trimmed[k] = obj[k];
      obj = trimmed;
    }
    try { __hppHost.storage.set("hpp_id_" + bucket, JSON.stringify(obj)); } catch (e) {}
  }
}
function __hppResolveId(numId) {
  const bucket = Number(numId) % 4;
  const obj = __hppReadBucket(bucket);
  return obj[String(numId)] || null;
}
function __hppCard(item, remember) {
  if (!item || item.id === undefined || item.id === null || !item.title) return null;
  const rawId = String(item.id);
  let numId;
  if (/^\d{1,15}$/.test(rawId) && Number(rawId) > 0) numId = Number(rawId);
  else {
    numId = __hppHashId(rawId);
    remember.push([numId, rawId]);
  }
  const cover = typeof item.cover === "string" ? item.cover : (item.cover && item.cover.url) || "";
  const stats = item.stats || {};
  return {
    id: numId,
    title: String(item.title),
    cover,
    description: String(item.description || ""),
    tags: Array.isArray(item.tags) ? item.tags.map(String).slice(0, 5) : [],
    score: Number(item.score) || 0,
    episode_count: Number(item.episodeCount) || Number(item.totalEpisodes) || 1,
    total_episodes: Number(item.totalEpisodes) || Number(item.episodeCount) || 1,
    duration: item.durationSec ? Number(item.durationSec) : "",
    hot: Number(stats.hot || stats.plays) || 0,
    like_count: Number(stats.likes) || 0,
    collect_count: Number(stats.favorites) || 0,
    comment_count: Number(stats.comments) || 0,
    is_finished: item.status === "finished",
    is_original: 0,
    created_at: item.publishedAt ? new Date(item.publishedAt).toISOString() : "",
  };
}
function __hppPage(result, page, size) {
  const items = result && Array.isArray(result.items) ? result.items : [];
  const remember = [];
  const cards = items.map((it) => __hppCard(it, remember)).filter(Boolean);
  if (remember.length) __hppRememberIds(remember);
  const hasNext = !!(result && result.next);
  return {
    items: cards,
    pagination: {
      page,
      pages: hasNext ? page + 1 : page,
      size: size || cards.length || 20,
      total: Number(result && result.total) || cards.length,
    },
  };
}
function __hppCursor(page) { return page > 1 ? String(page) : undefined; }
async function __hppDetailData(numId) {
  const plugin = __hppGetPlugin();
  if (!plugin.media || typeof plugin.media.getDetail !== "function") throw new Error("HPP plugin has no media.getDetail");
  const rawId = __hppResolveId(numId) || String(numId);
  const detail = await plugin.media.getDetail({ id: rawId }, __hppCtx());
  if (!detail) throw new Error("detail not found");
  const playlists = Array.isArray(detail.playlists) ? detail.playlists : [];
  const playlist = playlists.find((p) => p && (!p.kind || p.kind === "main") && Array.isArray(p.episodes) && p.episodes.length)
    || playlists.find((p) => p && Array.isArray(p.episodes) && p.episodes.length)
    || { id: "main", episodes: [] };
  const episodes = (playlist.episodes || []).map((ep, idx) => ({
    ep_num: idx + 1,
    title: String(ep.title || ep.label || ""),
    duration: Number(ep.durationSec) || 0,
    status: ep.locked ? 0 : 1,
    _epId: String(ep.id),
  }));
  // Persist episode mapping for playback (cold sandbox safe, last 8 titles).
  try {
    let cache = [];
    const raw = __hppHost.storage.get("hpp_ep_cache");
    if (raw) cache = JSON.parse(raw) || [];
    const entry = {
      id: Number(numId),
      mediaId: rawId,
      playlistId: playlist.id || "main",
      title: String(detail.title || ""),
      eps: episodes.map((e) => ({ epId: e._epId, title: e.title })),
    };
    cache = [entry].concat(cache.filter((x) => Number(x && x.id) !== Number(numId))).slice(0, 8);
    __hppHost.storage.set("hpp_ep_cache", JSON.stringify(cache));
  } catch (e) {}
  return { detail, rawId, playlist, episodes };
}
module.exports = {
  init() {
    __hppGetPlugin();
    return { ok: true, protocol: "hpp-1.0-adapter" };
  },
  async home({ page = 1, size = 20 } = {}) {
    const plugin = __hppGetPlugin();
    if (plugin.home && typeof plugin.home.getSections === "function") {
      const result = await plugin.home.getSections({ cursor: __hppCursor(page), limit: size }, __hppCtx());
      const sections = result && Array.isArray(result.items) ? result.items : [];
      const seen = new Set();
      const items = [];
      for (const section of sections) {
        for (const item of (section && section.items) || []) {
          const key = String(item && item.id);
          if (seen.has(key)) continue;
          seen.add(key);
          items.push(item);
        }
      }
      return __hppPage({ items, next: result && result.next }, page, size);
    }
    if (plugin.catalog && typeof plugin.catalog.list === "function") {
      const cats = await plugin.catalog.getCategories({}, __hppCtx());
      const first = Array.isArray(cats) && cats[0];
      const result = await plugin.catalog.list(
        { categoryId: first ? String(first.id) : "", cursor: __hppCursor(page), limit: size }, __hppCtx());
      return __hppPage(result, page, size);
    }
    if (plugin.feed && typeof plugin.feed.list === "function") {
      return __hppPage(await plugin.feed.list({ cursor: __hppCursor(page), limit: size }, __hppCtx()), page, size);
    }
    return { items: [], pagination: { page: 1, pages: 1, size, total: 0 } };
  },
  async topics() {
    const plugin = __hppGetPlugin();
    if (!plugin.catalog || typeof plugin.catalog.getCategories !== "function") return { items: [] };
    const cats = await plugin.catalog.getCategories({}, __hppCtx());
    const items = [];
    const walk = (list) => {
      for (const c of list || []) {
        if (c && c.id !== undefined && c.label) {
          items.push({ id: __hppHashId("cat:" + c.id), title: String(c.label), slug: String(c.id), cover: "" });
        }
        if (c && Array.isArray(c.children)) walk(c.children);
      }
    };
    walk(Array.isArray(cats) ? cats : []);
    return { items };
  },
  async category({ cate = "", page = 1, size = 20 } = {}) {
    const plugin = __hppGetPlugin();
    if (!plugin.catalog || typeof plugin.catalog.list !== "function") {
      return { items: [], pagination: { page: 1, pages: 1, size, total: 0 } };
    }
    const result = await plugin.catalog.list(
      { categoryId: String(cate), cursor: __hppCursor(page), limit: size }, __hppCtx());
    return __hppPage(result, page, size);
  },
  async topic({ slug = "", page = 1, size = 20 } = {}) {
    const videos = await module.exports.category({ cate: slug, page, size });
    let title = String(slug);
    try {
      const topics = await module.exports.topics();
      const found = topics.items.find((t) => t.slug === String(slug));
      if (found) title = found.title;
    } catch (e) {}
    return { topic: { id: __hppHashId("cat:" + slug), title, slug: String(slug), cover: "" }, videos };
  },
  async search({ q = "", page = 1, size = 20 } = {}) {
    const plugin = __hppGetPlugin();
    const kw = String(q || "").trim();
    if (!kw || !plugin.search || typeof plugin.search.search !== "function") {
      return { items: [], pagination: { page: 1, pages: 1, size, total: 0 }, keyword: kw };
    }
    const result = await plugin.search.search({ query: kw, cursor: __hppCursor(page), limit: size }, __hppCtx());
    const paged = __hppPage(result, page, size);
    return { items: paged.items, pagination: paged.pagination, keyword: kw };
  },
  async detail({ id }) {
    const { detail, episodes } = await __hppDetailData(id);
    const remember = [];
    const card = __hppCard(detail, remember) || { id: Number(id), title: String(detail.title || "") };
    card.id = Number(id);
    if (remember.length) __hppRememberIds(remember);
    return Object.assign({}, card, {
      duration: 0,
      description: String(detail.description || card.description || ""),
      episodes: episodes.map(({ ep_num, title, duration, status }) => ({ ep_num, title, duration, status })),
      counts: { like: card.like_count || 0, collect: 0, comment: 0, hot: card.hot || 0 },
      author: { id: 0, name: (detail.author && detail.author.name) || __hppHost.info.name },
      video_url: "",
    });
  },
  async playback({ id, ep = 1 }) {
    const plugin = __hppGetPlugin();
    if (!plugin.media || typeof plugin.media.resolvePlayback !== "function") throw new Error("HPP plugin has no media.resolvePlayback");
    const epNum = Math.max(1, Number(ep) || 1);
    let entry = null;
    try {
      const raw = __hppHost.storage.get("hpp_ep_cache");
      const cache = raw ? JSON.parse(raw) : [];
      entry = (cache || []).find((x) => Number(x && x.id) === Number(id)) || null;
    } catch (e) {}
    if (!entry || !entry.eps || !entry.eps[epNum - 1]) {
      await __hppDetailData(id);
      const raw = __hppHost.storage.get("hpp_ep_cache");
      const cache = raw ? JSON.parse(raw) : [];
      entry = (cache || []).find((x) => Number(x && x.id) === Number(id)) || null;
    }
    if (!entry || !entry.eps || !entry.eps[epNum - 1]) throw new Error("episode not found");
    const epEntry = entry.eps[epNum - 1];
    const info = await plugin.media.resolvePlayback({
      mediaId: entry.mediaId,
      episodeId: epEntry.epId,
      playlistId: entry.playlistId,
      reason: "play",
      codecs: ["h264", "hevc", "av1"],
    }, __hppCtx());
    const streams = info && Array.isArray(info.streams) ? info.streams : [];
    const playable = streams.filter((s) => s && s.url && (!s.kind || s.kind === "media"));
    const chosen = playable.find((s) => s.format === "hls") || playable[0] || streams.find((s) => s && s.url);
    if (!chosen || !chosen.url) throw new Error("no playable stream");
    const headers = {};
    const mergeHeaders = (src) => {
      if (!src) return;
      for (const k of Object.keys(src)) {
        const lower = k.toLowerCase();
        if (lower === "referer") headers.Referer = src[k];
        else if (lower === "user-agent") headers["User-Agent"] = src[k];
        else if (lower === "origin") headers.Origin = src[k];
      }
    };
    mergeHeaders((__hppMeta() && __hppMeta().defaultHeaders) || {});
    mergeHeaders(chosen.headers);
    return {
      id: String(id),
      ep: epNum,
      duration: Number(info.durationSec) || 0,
      title: entry.title && epEntry.title ? entry.title + " · " + epEntry.title : (entry.title || epEntry.title || ("EP " + epNum)),
      video_url: String(chosen.url),
      headers,
    };
  },
};
