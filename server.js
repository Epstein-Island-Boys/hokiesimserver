/*
 * Hokie Simulator: multiplayer + static file server.
 *
 * Reverse-engineered from the client (protocol v7). It is NOT the original server, so
 * it only implements the core: presence, movement, profiles, chat, emotes, player count.
 * Mini-games that need server logic (tag, races, ducks, kick game, sandman) are ignored.
 *
 *   node server.js            (PORT=8080 by default, serves ../site and the WebSocket)
 *
 * State is held in memory, so run exactly ONE instance (on Cloud Run: --max-instances 1).
 */
'use strict';
const http = require('http');
const fs = require('fs');
const path = require('path');
const { WebSocketServer } = require('ws');

const PORT = Number(process.env.PORT) || 8080;
const SITE_DIR = path.resolve(process.env.SITE_DIR || path.join(__dirname, '..', 'site'));
const MAX_PLAYERS = Number(process.env.MAX_PLAYERS) || 150;
const MAX_PER_IP = Number(process.env.MAX_PER_IP) || 8;
// Comma-separated list of site origins allowed to use this server, e.g.
//   ALLOWED_ORIGINS=https://hokies.example.com,https://www.hokies.example.com
// Unset = any website may connect. (http://localhost:* is always allowed for testing.)
const ALLOWED_ORIGINS = (process.env.ALLOWED_ORIGINS || '').split(',').map((s) => s.trim().replace(/\/$/, '')).filter(Boolean);
const originAllowed = (o) => !ALLOWED_ORIGINS.length || !o || ALLOWED_ORIGINS.includes(o) || /^http:\/\/(localhost|127\.0\.0\.1)(:\d+)?$/.test(o);
const PROTOCOL_VERSION = 7;
const CLOSE = { VERSION: 4000, FULL: 4001, IP_CAP: 4002, PROTOCOL: 4003, IDLE: 4004 };
const SNAPSHOT_MS = 100;
const WHERE_MS = 2000;
const NEAREST_CAP = 60; // max players per snapshot (nearest first) once the server is busy
const HITS = new Set(['punchR', 'punchL', 'hook', 'kick', 'stomp']);
const HISTORY_MAX = 30;
const EMOTES = new Set(['stop', 'wave', 'gobble', 'cheer', 'point', 'dance', 'sit', 'bench', 'punchR', 'punchL', 'hook', 'kick', 'stomp', 'hit', 'down', 'guard', 'fly', 'die', 'downB', 'downC']);

const BOOT_EPOCH = Date.now();
const BOOT_ID = BOOT_EPOCH.toString(36);

// ---------- helpers that mirror the client's own validators ----------
const sanitizeName = (v) =>
  String(v ?? '').replace(/\s/g, ' ').replace(/[^A-Za-z0-9 ]/g, '').replace(/ {2,}/g, ' ').trim().slice(0, 16).trimEnd();

// Must produce exactly what the client's VL() produces, or the client drops the message.
function sanitizeChat(v) {
  if (typeof v !== 'string') return '';
  let t = v.replace(/\s+/gu, ' ').replace(/(?!\u200d)[\p{Cc}\p{Cf}]/gu, '').replace(/ {2,}/g, ' ').trim();
  let cps = [...t];
  if (cps.length > 120) cps = cps.slice(0, 120);
  t = cps.join('');
  while (Buffer.byteLength(t, 'utf8') > 400) { cps.pop(); t = cps.join(''); }
  return t.trim();
}

const isObj = (v) => typeof v === 'object' && v !== null && !Array.isArray(v);
const finite = (v) => typeof v === 'number' && Number.isFinite(v);

// ---------- state ----------
/** @type {Map<number, any>} */
const players = new Map(); // id -> player (joined, whether or not visible yet)
const perIp = new Map();
const history = [];
let nextId = 1;

function allocId() {
  for (let i = 0; i < 65535; i++) {
    const id = nextId;
    nextId = nextId >= 65535 ? 1 : nextId + 1;
    if (!players.has(id)) return id;
  }
  return null;
}

const visiblePlayers = () => [...players.values()].filter((p) => p.visible);
const onlineCount = () => players.size;

function send(p, obj) {
  if (p.ws.readyState === 1) { try { p.ws.send(JSON.stringify(obj)); } catch { /* ignore */ } }
}
const seats = new Map(); // "ownerId:carId" -> Set of passenger ids
function leaveSeat(p) {
  if (!p.seat) return;
  const set = seats.get(p.seat);
  if (set) { set.delete(p.id); if (!set.size) seats.delete(p.seat); }
  p.seat = null;
  broadcast({ t: 'seat', id: p.id, on: 0 });
}
function broadcast(obj, except) {
  const msg = JSON.stringify(obj);
  for (const p of players.values()) {
    if (p === except || p.ws.readyState !== 1) continue;
    try { p.ws.send(msg); } catch { /* ignore */ }
  }
}
function broadcastCount() { broadcast({ t: 'count', n: onlineCount() }); }

// ---------- binary state ----------
// client -> server: [0]=1, then 18 bytes: f32 x,y,z | u16 yaw | u8 speed | u8 flags | u16 bus   (19 bytes)
// server -> client: [0]=2, u32 time, u16 count, then per player: u16 id + the same 18 bytes   (7 + 20n)
function parseState(buf) {
  const b = Buffer.from(buf);
  if (b.length !== 19 || b[0] !== 1) return null;
  const x = b.readFloatLE(1), y = b.readFloatLE(5), z = b.readFloatLE(9);
  if (![x, y, z].every(Number.isFinite) || Math.abs(x) > 5000 || Math.abs(z) > 5000 || Math.abs(y) > 2000) return null;
  const flags = b[16];
  return {
    raw: Buffer.from(b.subarray(1, 19)),
    x, y, z,
    yaw: (b.readUInt16LE(13) / 65536) * Math.PI * 2,
    speed: b[15] * 0.1,
    grounded: (flags & 1) === 1,
    ride: (flags >> 1) & 3,
    sky: (flags >> 3) & 3,
    bus: ((flags >> 1) & 3) === 3 ? b.readUInt16LE(17) : 0,
  };
}
const stateJson = (s) => ({ x: s.x, y: s.y, z: s.z, bodyYaw: s.yaw, speed: s.speed, grounded: s.grounded, ride: s.ride, sky: s.sky === 1 || s.sky === 2 ? s.sky : 0, bus: s.bus });
const playerJson = (p) => ({ id: p.id, look: p.look, name: p.name, number: p.number, s: stateJson(p.state) });
const displayName = (p) => p.name || `Hokie #${p.number}`;

function snapshotLoop() {
  const vis = visiblePlayers();
  if (vis.length < 2) return;
  const time = (Date.now() - BOOT_EPOCH) >>> 0;
  for (const me of vis) {
    if (me.ws.readyState !== 1) continue;
    let others = vis.filter((o) => o !== me);
    if (others.length > NEAREST_CAP) {
      others.sort((a, b) => (a.state.x - me.state.x) ** 2 + (a.state.z - me.state.z) ** 2 - ((b.state.x - me.state.x) ** 2 + (b.state.z - me.state.z) ** 2));
      others = others.slice(0, NEAREST_CAP);
    }
    const out = Buffer.alloc(7 + 20 * others.length);
    out[0] = 2;
    out.writeUInt32LE(time, 1);
    out.writeUInt16LE(others.length, 5);
    others.forEach((o, i) => { const off = 7 + 20 * i; out.writeUInt16LE(o.id, off); o.state.raw.copy(out, off + 2); });
    try { me.ws.send(out); } catch { /* ignore */ }
  }
}

function whereLoop() {
  const vis = visiblePlayers();
  if (vis.length < 2) return;
  for (const me of vis) {
    const p = [];
    for (const o of vis) {
      if (o === me) continue;
      const x = Math.round(o.state.x), z = Math.round(o.state.z);
      if (Math.abs(x) > 5000 || Math.abs(z) > 5000) continue;
      p.push(o.id, x, z);
      if (p.length >= 300) break;
    }
    send(me, { t: 'where', p });
  }
}

// ---------- message handling ----------
function onJoin(p, m) {
  if (m.v !== PROTOCOL_VERSION) return p.ws.close(CLOSE.VERSION, 'version');
  if (!isObj(m.look) || JSON.stringify(m.look).length > 2000) return p.ws.close(CLOSE.PROTOCOL, 'look');
  const number = Number.isInteger(m.number) ? Math.min(Math.max(m.number, 1), 99999) : 1;
  if (players.size >= MAX_PLAYERS) return p.ws.close(CLOSE.FULL, 'full');
  const id = allocId();
  if (id === null) return p.ws.close(CLOSE.FULL, 'full');

  p.id = id; p.look = m.look; p.name = sanitizeName(m.name); p.number = number; p.joined = true;
  p.state = { raw: Buffer.alloc(18), x: 0, y: 0, z: 0, yaw: 0, speed: 0, grounded: true, ride: 0, sky: 0, bus: 0 };
  players.set(id, p);

  send(p, {
    t: 'welcome', id,
    players: visiblePlayers().filter((o) => o !== p).map(playerJson),
    boot: BOOT_ID, ep: BOOT_EPOCH,
    chat: true, emote: true, stats: false, kick: false,
  });
  send(p, { t: 'history', lines: history });
  for (const o of players.values()) if (o !== p && o.cars) for (const car of o.cars.values()) send(p, car);
  for (const o of players.values()) if (o !== p && o.wpn === 'knife') send(p, { t: 'wpn', id: o.id, w: 'knife' });
  for (const [key, set] of seats) for (const id of set) { const [to, i] = key.split(':').map(Number); send(p, { t: 'seat', id, to, i, on: 1 }); }
  broadcastCount();
}

function onState(p, data) {
  const now = Date.now();
  if (now - p.lastStateAt < 20) return; // flood guard
  p.lastStateAt = now;
  const s = parseState(data);
  if (!s) return;
  p.state = s;
  if (!p.visible) { // only announce a player once we know where they are
    p.visible = true;
    broadcast({ t: 'appear', p: playerJson(p) }, p);
  }
}

function allow(p, key, minGapMs, burst = 1) {
  const now = Date.now();
  const b = p.buckets[key] || (p.buckets[key] = { tokens: burst, at: now });
  b.tokens = Math.min(burst, b.tokens + (now - b.at) / minGapMs);
  b.at = now;
  if (b.tokens < 1) return false;
  b.tokens -= 1;
  return true;
}

function onJson(p, m) {
  if (!isObj(m) || typeof m.t !== 'string') return;
  if (m.t === 'join') { if (!p.joined) onJoin(p, m); return; }
  if (!p.joined) return;
  switch (m.t) {
    case 'say': {
      if (!allow(p, 'say', 1000, 3)) return;
      const text = sanitizeChat(m.text);
      if (!text) return;
      const line = { id: p.id, name: displayName(p), text };
      history.push(line);
      if (history.length > HISTORY_MAX) history.shift();
      broadcast({ t: 'said', ...line });
      return;
    }
    case 'emote': {
      if (!allow(p, 'emote', 300, 3) || !p.visible || !EMOTES.has(m.e)) return;
      broadcast({ t: 'emote', id: p.id, e: m.e }, p);
      return;
    }
    case 'profile': {
      if (!allow(p, 'profile', 900, 2)) return;
      if (!isObj(m.look) || JSON.stringify(m.look).length > 2000) return;
      p.look = m.look; p.name = sanitizeName(m.name);
      if (p.visible) broadcast({ t: 'profile', id: p.id, look: p.look, name: p.name }, p);
      return;
    }
    case 'wpn': {
      if (!allow(p, 'wpn', 4, 6)) return;
      p.wpn = m.w === 'knife' ? 'knife' : 'fists';
      return broadcast({ t: 'wpn', id: p.id, w: p.wpn }, p);
    }
    case 'died': {
      if (!allow(p, 'died', 1, 2) || !players.has(m.by)) return;
      p.downUntil = Date.now() + 5000; p.immuneUntil = p.downUntil + 4000; p.hits = 0;
      return broadcast({ t: 'died', id: p.id, by: m.by }, p);
    }
    case 'seat': { // ride along in another player's car (one driver + passengers)
      if (!allow(p, 'seat', 5, 8)) return;
      if (m.leave) return leaveSeat(p);
      const o = players.get(m.to), car = o && o !== p && o.cars && o.cars.get(m.i);
      if (!car) return;
      const key = o.id + ':' + m.i;
      const set = seats.get(key) || new Set();
      if (set.size >= car.c - 1) return send(p, { t: 'seat', id: p.id, to: o.id, i: m.i, on: 0, full: 1 });
      leaveSeat(p);
      seats.set(key, set); set.add(p.id); p.seat = key;
      return broadcast({ t: 'seat', id: p.id, to: o.id, i: m.i, on: 1 });
    }
    case 'car': { // a player's car: relay to everyone, remember it so late joiners see it
      if (!allow(p, 'car', 35, 6)) return;
      if (!Number.isInteger(m.i)) return;
      if (m.take) { // drive off in a car another player left parked and empty
        const o = players.get(m.from), car = o && o !== p && o.cars && o.cars.get(m.i);
        if (!car || car.d || (seats.get(o.id + ':' + m.i) || new Set()).size) return;
        o.cars.delete(m.i);
        broadcast({ t: 'car', from: o.id, i: m.i, gone: 1 }, o);
        send(o, { t: 'car', from: o.id, i: m.i, gone: 1, mine: 1 });
        return;
      }
      if (!p.cars) p.cars = new Map();
      if (m.gone) { if (p.cars.delete(m.i)) broadcast({ t: 'car', from: p.id, i: m.i, gone: 1 }, p); return; }
      const ok = (typeof m.k === 'number' || (typeof m.k === 'string' && m.k.length < 24)) && [m.s, m.x, m.z, m.y, m.v].every(Number.isFinite)
        && Math.abs(m.x) < 5000 && Math.abs(m.z) < 5000 && Math.abs(m.v) < 90;
      if (!ok) return;
      if (!p.cars.has(m.i) && p.cars.size >= 3) { const old = p.cars.keys().next().value; p.cars.delete(old); broadcast({ t: 'car', from: p.id, i: old, gone: 1 }, p); }
      const car = { t: 'car', from: p.id, i: m.i, k: m.k, s: m.s, x: m.x, z: m.z, y: m.y, v: m.v, d: m.d ? 1 : 0, p: m.p ? 1 : 0, sl: Number.isInteger(m.sl) ? m.sl : -1, c: m.c === 2 ? 2 : 4 };
      p.cars.set(m.i, car);
      broadcast(car, p);
      return;
    }
    case 'blk': { // victim blocked a blow: cancel any knockdown the server counted for it
      p.downUntil = 0; p.immuneUntil = 0; p.hits = 0; return;
    }
    case 'hit': {
      // melee: validate and forward to the victim only; the victim's client plays the reaction.
      if (!p.visible || !allow(p, 'hit', 180, 3)) return;
      const v = players.get(m.to);
      if (m.k === 'car') { // run over by a vehicle
        if (!v || v === p || !v.visible || !Number.isFinite(m.lx) || !Number.isFinite(m.lz)) return;
        const a = p.state, b = v.state, nowc = Date.now();
        if (Math.hypot(a.x - b.x, a.z - b.z) > 8 || b.sky !== 0 || nowc < (v.downUntil || 0) || nowc < (v.immuneUntil || 0)) return;
        v.downStart = nowc; v.downUntil = nowc + 3000; v.immuneUntil = v.downUntil + 1500; v.hits = 0;
        const cl = (n) => Math.max(-18, Math.min(18, n));
        broadcast({ t: 'launch', id: v.id, lx: cl(m.lx), lz: cl(m.lz) }, v); // so everyone sees the same throw
        return send(v, { t: 'hit', from: p.id, k: 'car', kd: true, dur: 3000, lx: cl(m.lx), lz: cl(m.lz) });
      }
      if (!v || v === p || !v.visible || !HITS.has(m.k)) return;
      const a = p.state, b = v.state;
      if (Math.hypot(a.x - b.x, a.z - b.z) > 5 || Math.abs(a.y - b.y) > 3 || b.ride !== 0 || b.sky !== 0) return;
      const now = Date.now();
      const down = now < (v.downUntil || 0);
      if (m.k === 'stomp') {
        if (!down) return;
        v.downUntil = Math.min(v.downUntil + 700, v.downStart + 4500);
        return send(v, { t: 'hit', from: p.id, k: m.k, kd: true, dur: v.downUntil - now, w: m.w === 'knife' ? 'knife' : 'fists' });
      }
      if (down) return; // can't punch someone who is already on the floor
      if (now < (v.immuneUntil || 0)) return send(v, { t: 'hit', from: p.id, k: m.k, kd: false, dur: 0, w: m.w === 'knife' ? 'knife' : 'fists' });
      if (now - (v.lastHit || 0) > 2500) v.hits = 0;
      v.lastHit = now; v.hits = (v.hits || 0) + 1;
      const kd = m.k === 'hook' || m.k === 'kick' || v.hits >= 3;
      if (kd) { v.hits = 0; v.downStart = now; v.downUntil = now + 2600; v.immuneUntil = v.downUntil + 1800; }
      if (kd) { const dd = Math.hypot(b.x - a.x, b.z - a.z) || 1; broadcast({ t: 'launch', id: v.id, lx: (b.x - a.x) / dd * 4.8, lz: (b.z - a.z) / dd * 4.8 }, v); }
      return send(v, { t: 'hit', from: p.id, k: m.k, kd, dur: kd ? 2600 : 0, w: m.w === 'knife' ? 'knife' : 'fists' });
    }
    default: return; // stat + mini-game messages are ignored
  }
}

function onClose(p) {
  clearTimeout(p.joinTimer);
  const n = perIp.get(p.ip) || 1;
  if (n <= 1) perIp.delete(p.ip); else perIp.set(p.ip, n - 1);
  if (!p.joined) return;
  players.delete(p.id);
  leaveSeat(p);
  for (const [key, set] of seats) if (key.startsWith(p.id + ':')) { for (const id of set) { const q = players.get(id); if (q) q.seat = null; } seats.delete(key); }
  if (p.cars) for (const i of p.cars.keys()) broadcast({ t: 'car', from: p.id, i, gone: 1 });
  if (p.visible) broadcast({ t: 'leave', id: p.id });
  broadcastCount();
}

// ---------- HTTP (static files + /count) ----------
const MIME = {
  '.html': 'text/html; charset=utf-8', '.js': 'application/javascript; charset=utf-8', '.css': 'text/css; charset=utf-8',
  '.json': 'application/json', '.webp': 'image/webp', '.avif': 'image/avif', '.png': 'image/png', '.jpg': 'image/jpeg',
  '.ico': 'image/x-icon', '.glb': 'model/gltf-binary', '.wasm': 'application/wasm', '.woff2': 'font/woff2', '.woff': 'font/woff',
  '.webmanifest': 'application/manifest+json', '.txt': 'text/plain', '.svg': 'image/svg+xml', '.mp3': 'audio/mpeg', '.ogg': 'audio/ogg',
};

const server = http.createServer((req, res) => {
  let pathname;
  try { pathname = decodeURIComponent(new URL(req.url, 'http://x').pathname); } catch { res.writeHead(400); return res.end(); }

  if (pathname === '/count') {
    const origin = req.headers.origin;
    if (!originAllowed(origin)) { res.writeHead(403); return res.end(); }
    res.writeHead(200, { 'Content-Type': 'application/json', 'Cache-Control': 'no-store', 'Access-Control-Allow-Origin': ALLOWED_ORIGINS.length && origin ? origin : '*', Vary: 'Origin' });
    return res.end(JSON.stringify({ n: onlineCount() }));
  }
  if (pathname === '/healthz') { res.writeHead(200); return res.end('ok'); }

  if (!fs.existsSync(SITE_DIR)) { res.writeHead(200, { 'Content-Type': 'text/plain' }); return res.end('Hokie Simulator multiplayer server is running.\n'); }
  if (pathname.endsWith('/')) pathname += 'index.html';
  const file = path.normalize(path.join(SITE_DIR, pathname));
  if (!file.startsWith(SITE_DIR + path.sep)) { res.writeHead(403); return res.end(); }
  fs.stat(file, (err, st) => {
    if (err || !st.isFile()) { res.writeHead(404); return res.end('Not found'); }
    const ext = path.extname(file).toLowerCase();
    const headers = { 'Content-Type': MIME[ext] || 'application/octet-stream', 'Content-Length': st.size };
    headers['Cache-Control'] = /\/assets\/|\/data\//.test(pathname) ? 'public, max-age=31536000, immutable' : 'no-cache';
    res.writeHead(200, headers);
    if (req.method === 'HEAD') return res.end();
    fs.createReadStream(file).pipe(res);
  });
});

// ---------- WebSocket ----------
const wss = new WebSocketServer({ server, maxPayload: 4096, verifyClient: (info) => originAllowed(info.origin) });
wss.on('connection', (ws, req) => {
  const ip = String(req.headers['x-forwarded-for'] || req.socket.remoteAddress || '').split(',')[0].trim();
  if ((perIp.get(ip) || 0) >= MAX_PER_IP) return ws.close(CLOSE.IP_CAP, 'ip cap');
  perIp.set(ip, (perIp.get(ip) || 0) + 1);

  const p = { ws, ip, id: 0, joined: false, visible: false, alive: true, lastStateAt: 0, buckets: {}, state: null, look: null, name: '', number: 1, joinTimer: null };
  p.joinTimer = setTimeout(() => { if (!p.joined) ws.close(CLOSE.PROTOCOL, 'join timeout'); }, 5000);

  ws.on('pong', () => { p.alive = true; });
  ws.on('message', (data, isBinary) => {
    try {
      if (isBinary) { if (p.joined) onState(p, data); return; }
      onJson(p, JSON.parse(data.toString()));
    } catch { /* malformed message: ignore */ }
  });
  ws.on('close', () => onClose(p));
  ws.on('error', () => { /* 'close' follows */ });
  p.ws._p = p;
});

setInterval(snapshotLoop, SNAPSHOT_MS);
setInterval(whereLoop, WHERE_MS);
setInterval(() => { // drop dead connections
  for (const ws of wss.clients) {
    const p = ws._p;
    if (p && !p.alive) { ws.terminate(); continue; }
    if (p) p.alive = false;
    try { ws.ping(); } catch { /* ignore */ }
  }
}, 30000);

server.listen(PORT, () => console.log(`Hokie Simulator on http://localhost:${PORT}  (site: ${SITE_DIR})`));
