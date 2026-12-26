#!/usr/bin/env node
// Twin check: runs the three.js page's own code (cut out of ThreeJSSlowSmash/index.html: the section from "the glass"
// up to "scene", as that repo's checks/sim-check.mjs does, plus newDrop, buildCameraPath, placeCamera, showFrame,
// setTime, scrubbed, togglePlay and frame by name) next to slowsmash.py, and compares them number by number.
//   1. makePieces(): every vertex, index, centroid, size and floor-contact point of every piece, three seeds.
//   2. simulate() + buildCameraPath(): every float of every recorded frame (glass, every piece, all 260 specks of
//      dust, 1/120 s apart for the whole 3.2 s drop) and the camera aim of every frame, three seeds and settings.
//   3. Playback: the page's newDrop() with Math.random seeded, then its frame(now) for hundreds of frames with uneven
//      frame times, scrubs, arrow-key steps and pause, as the page's event handlers call them. Every frame: play.t, the
//      slider value, the two readout texts, which set is visible, every body's interpolated position and slerped
//      quaternion, the dust buffer and the camera position.
// Usage: node checks/js-twin.mjs [--control] [--native-math]
// Exit 0 match, 1 differ, 2 cannot run. --control nudges Force by 1e-6 on the page side, so it must exit 1.
import { existsSync, readFileSync } from 'node:fs';
import { execFileSync } from 'node:child_process';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
process.on('uncaughtException', (e) => { console.error(e); process.exit(2); });

const TOL = 1e-9;
const CONTROL = process.argv.includes('--control');
const NUDGE = CONTROL ? 1e-6 : 0;
const NATIVE = process.argv.includes('--native-math');
const repo = resolve(dirname(fileURLToPath(import.meta.url)), '..');
const pageDir = resolve(repo, '../../ThreeJS/ThreeJSSlowSmash');
const page = join(pageDir, 'index.html');
const vendor = join(pageDir, 'checks/vendor/three.module.js');

// ---------- pinned math ----------
// The floor contacts are chaotic: a last-bit difference in one sin() is centimetres a second later, and V8 and
// CPython's libm round sin, cos, exp and atan2 differently in the last bit. So both sides run fdlibm's algorithms:
// these JS functions here, installed into Math (three.js's Quaternion methods read the same global Math), and their
// line-for-line twins js_sin, js_cos, js_exp, js_atan2 in slowsmash.py. Math.hypot stays V8's own: slowsmash.py's
// js_hypot is V8's algorithm. --native-math skips this, to show the raw V8 comparison.
const f64 = new Float64Array(1), u32 = new Uint32Array(f64.buffer);
const hiWord = (x) => { f64[0] = x; return u32[1] | 0; };
const words = (x) => { f64[0] = x; return [u32[1] | 0, u32[0]]; };
const fromWords = (hi, lo) => { u32[1] = hi >>> 0; u32[0] = lo >>> 0; return f64[0]; };
const S1 = -1.66666666666666324348e-01, S2 = 8.33333333332248946124e-03, S3 = -1.98412698298579493134e-04,
  S4 = 2.75573137070700676789e-06, S5 = -2.50507602534068634195e-08, S6 = 1.58969099521155010221e-10;
const C1 = 4.16666666666666019037e-02, C2 = -1.38888888888741095749e-03, C3 = 2.48015872894767294178e-05,
  C4 = -2.75573143513906633035e-07, C5 = 2.08757232129817482790e-09, C6 = -1.13596475577881948265e-11;
function kSin(x, y, iy) {
  const ix = hiWord(x) & 0x7FFFFFFF;
  if (ix < 0x3E400000 && Math.trunc(x) === 0) return x;
  const z = x * x, v = z * x, r = S2 + z * (S3 + z * (S4 + z * (S5 + z * S6)));
  if (iy === 0) return x + v * (S1 + z * r);
  return x - ((z * (0.5 * y - v * r) - y) - v * S1);
}
function kCos(x, y) {
  const ix = hiWord(x) & 0x7FFFFFFF;
  if (ix < 0x3E400000 && Math.trunc(x) === 0) return 1.0;
  const z = x * x, r = z * (C1 + z * (C2 + z * (C3 + z * (C4 + z * (C5 + z * C6)))));
  if (ix < 0x3FD33333) return 1.0 - (0.5 * z - (z * r - x * y));
  const qx = ix > 0x3FE90000 ? 0.28125 : fromWords(ix - 0x00200000, 0);
  const iz = 0.5 * z - qx, a = 1.0 - qx;
  return a - (iz - (z * r - x * y));
}
const nativeSin = Math.sin, nativeCos = Math.cos, nativeExp = Math.exp, nativeAtan2 = Math.atan2;   // saved before install
const NPIO2_HW = [0x3FF921FB, 0x400921FB, 0x4012D97C, 0x401921FB, 0x401F6A7A, 0x4022D97C, 0x4025FDBB, 0x402921FB,
  0x402C463A, 0x402F6A7A, 0x4031475C, 0x4032D97C, 0x40346B9C, 0x4035FDBB, 0x40378FDB, 0x403921FB,
  0x403AB41B, 0x403C463A, 0x403DD85A, 0x403F6A7A, 0x40407E4C, 0x4041475C, 0x4042106C, 0x4042D97C,
  0x4043A28C, 0x40446B9C, 0x404534AC, 0x4045FDBB, 0x4046C6CB, 0x40478FDB, 0x404858EB, 0x404921FB];
const INVPIO2 = 6.36619772367581382433e-01, PIO2_1 = 1.57079632673412561417e+00, PIO2_1T = 6.07710050650619224932e-11,
  PIO2_2 = 6.07710050630396597660e-11, PIO2_2T = 2.02226624879595063154e-21,
  PIO2_3 = 2.02226624871116645580e-21, PIO2_3T = 8.47842766036889956997e-32;
function remPio2(x) {
  const hx = hiWord(x), ix = hx & 0x7FFFFFFF;
  let z, y0;
  if (ix < 0x4002D97C) {
    if (hx > 0) {
      z = x - PIO2_1;
      if (ix !== 0x3FF921FB) { y0 = z - PIO2_1T; return [1, y0, (z - y0) - PIO2_1T]; }
      z -= PIO2_2; y0 = z - PIO2_2T; return [1, y0, (z - y0) - PIO2_2T];
    }
    z = x + PIO2_1;
    if (ix !== 0x3FF921FB) { y0 = z + PIO2_1T; return [-1, y0, (z - y0) + PIO2_1T]; }
    z += PIO2_2; y0 = z + PIO2_2T; return [-1, y0, (z - y0) + PIO2_2T];
  }
  if (ix > 0x413921FB) return null;   // past 2^19 pi/2: only a runaway gets here
  let t = Math.abs(x);
  const n = Math.trunc(t * INVPIO2 + 0.5), fn = n;
  let r = t - fn * PIO2_1, w = fn * PIO2_1T;
  if (n < 32 && ix !== NPIO2_HW[n - 1]) {
    y0 = r - w;
  } else {
    const j = ix >> 20;
    y0 = r - w;
    let i = j - ((hiWord(y0) >> 20) & 0x7FF);
    if (i > 16) {
      t = r; w = fn * PIO2_2; r = t - w; w = fn * PIO2_2T - ((t - r) - w); y0 = r - w;
      i = j - ((hiWord(y0) >> 20) & 0x7FF);
      if (i > 49) { t = r; w = fn * PIO2_3; r = t - w; w = fn * PIO2_3T - ((t - r) - w); y0 = r - w; }
    }
  }
  const y1 = (r - y0) - w;
  return hx < 0 ? [-n, -y0, -y1] : [n, y0, y1];
}
function sin(x) {
  const ix = hiWord(x) & 0x7FFFFFFF;
  if (ix <= 0x3FE921FB) return kSin(x, 0.0, 0);
  if (ix >= 0x7FF00000) return x - x;
  const red = remPio2(x);
  if (red === null) return nativeSin(x);
  const [n, y0, y1] = red;
  switch (n & 3) {
    case 0: return kSin(y0, y1, 1);
    case 1: return kCos(y0, y1);
    case 2: return -kSin(y0, y1, 1);
    default: return -kCos(y0, y1);
  }
}
function cos(x) {
  const ix = hiWord(x) & 0x7FFFFFFF;
  if (ix <= 0x3FE921FB) return kCos(x, 0.0);
  if (ix >= 0x7FF00000) return x - x;
  const red = remPio2(x);
  if (red === null) return nativeCos(x);
  const [n, y0, y1] = red;
  switch (n & 3) {
    case 0: return kCos(y0, y1);
    case 1: return -kSin(y0, y1, 1);
    case 2: return -kCos(y0, y1);
    default: return kSin(y0, y1, 1);
  }
}
const LN2HI = [6.93147180369123816490e-01, -6.93147180369123816490e-01], LN2LO = [1.90821492927058770002e-10, -1.90821492927058770002e-10],
  INVLN2 = 1.44269504088896338700e+00, P1 = 1.66666666666666019037e-01, P2 = -2.77777777770155933842e-03,
  P3 = 6.61375632143793436117e-05, P4 = -1.65339022054652515390e-06, P5 = 4.13813679705723846039e-08;
function exp(x) {
  let hx = hiWord(x);
  const xsb = (hx >> 31) & 1;
  hx &= 0x7FFFFFFF;
  if (hx >= 0x40862E42) return nativeExp(x);
  let k = 0, hi = 0.0, lo = 0.0;
  if (hx > 0x3FD62E42) {
    if (hx < 0x3FF0A2B2) {
      if (x === 1.0) return 2.718281828459045;
      hi = x - LN2HI[xsb]; lo = LN2LO[xsb]; k = 1 - xsb - xsb;
    } else {
      k = Math.trunc(INVLN2 * x + [0.5, -0.5][xsb]);
      const t = k;
      hi = x - t * LN2HI[0]; lo = t * LN2LO[0];
    }
    x = hi - lo;
  } else if (hx < 0x3E300000) {
    return 1.0 + x;
  }
  const t = x * x;
  const twopk = k >= -1021 ? fromWords(0x3FF00000 + (k << 20), 0) : fromWords(0x3FF00000 + ((k + 1000) << 20), 0);
  const c = x - t * (P1 + t * (P2 + t * (P3 + t * (P4 + t * P5))));
  if (k === 0) return 1.0 - ((x * c) / (c - 2.0) - x);
  const y = 1.0 - ((lo - (x * c) / (2.0 - c)) - hi);
  if (k >= -1021) return k === 1024 ? y * 2.0 * 8.988465674311579539e307 : y * twopk;
  return y * twopk * 9.33263618503218878990e-302;
}
const ATANHI = [4.63647609000806093515e-01, 7.85398163397448278999e-01, 9.82793723247329054082e-01, 1.57079632679489655800e+00];
const ATANLO = [2.26987774529616870924e-17, 3.06161699786838301793e-17, 1.39033110312309984516e-17, 6.12323399573676603587e-17];
const AT = [3.33333333333329318027e-01, -1.99999999998764832476e-01, 1.42857142725034663711e-01, -1.11111104054623557880e-01,
  9.09088713343650656196e-02, -7.69187620504482999495e-02, 6.66107313738753120669e-02, -5.83357013379057348645e-02,
  4.97687799461593236017e-02, -3.65315727442169155270e-02, 1.62858201153657823623e-02];
function atan(x) {
  const hx = hiWord(x), ix = hx & 0x7FFFFFFF;
  let id;
  if (ix >= 0x44100000) {
    if (x !== x) return x;
    return hx > 0 ? ATANHI[3] + ATANLO[3] : -ATANHI[3] - ATANLO[3];
  }
  if (ix < 0x3FDC0000) {
    if (ix < 0x3E400000) return x;
    id = -1;
  } else {
    x = Math.abs(x);
    if (ix < 0x3FF30000) {
      if (ix < 0x3FE60000) { id = 0; x = (2.0 * x - 1.0) / (2.0 + x); } else { id = 1; x = (x - 1.0) / (x + 1.0); }
    } else if (ix < 0x40038000) { id = 2; x = (x - 1.5) / (1.0 + 1.5 * x); } else { id = 3; x = -1.0 / x; }
  }
  const z = x * x, w = z * z;
  const s1 = z * (AT[0] + w * (AT[2] + w * (AT[4] + w * (AT[6] + w * (AT[8] + w * AT[10])))));
  const s2 = w * (AT[1] + w * (AT[3] + w * (AT[5] + w * (AT[7] + w * AT[9]))));
  if (id < 0) return x - x * (s1 + s2);
  const zz = ATANHI[id] - ((x * (s1 + s2) - ATANLO[id]) - x);
  return hx < 0 ? -zz : zz;
}
const PI = 3.1415926535897931160E+00, PI_O_2 = 1.5707963267948965580E+00, PI_LO = 1.2246467991473531772E-16;
function atan2(y, x) {
  if (x !== x || y !== y) return x + y;
  const [hx, lx] = words(x), ix = hx & 0x7FFFFFFF;
  const [hy, ly] = words(y), iy = hy & 0x7FFFFFFF;
  if (x === 1.0) return atan(y);
  let m = ((hy >> 31) & 1) | ((hx >> 30) & 2);
  if ((iy | ly) === 0) return m < 2 ? y : (m === 2 ? PI : -PI);
  if ((ix | lx) === 0) return hy < 0 ? -PI_O_2 : PI_O_2;
  if (ix === 0x7FF00000 || iy === 0x7FF00000) return nativeAtan2(y, x);
  const k = (iy - ix) >> 20;
  let z;
  if (k > 60) { z = PI_O_2 + 0.5 * PI_LO; m &= 1; } else if (hx < 0 && k < -60) z = 0.0; else z = atan(Math.abs(y / x));
  switch (m) {
    case 0: return z;
    case 1: return -z;
    case 2: return PI - (z - PI_LO);
    default: return (z - PI_LO) - PI;
  }
}
// ---------- end pinned math ----------

const fail = (msg) => { console.error(msg); process.exit(2); };
if (!existsSync(page)) fail(`Twin page not found: ${page}\nCheck out ThreeJSSlowSmash at ../../ThreeJS/ThreeJSSlowSmash, relative to this repository.`);
if (!existsSync(vendor)) fail(`three.js r170 not found at ${vendor}\nThe page repo's checks fetch it into checks/vendor/; fetch it there first.`);
const src = readFileSync(page, 'utf8');
const cut = (name) => {
  const m = src.match(new RegExp(`\\nfunction ${name}\\([\\s\\S]*?\\n}\\n`));
  if (!m) fail(`function ${name} not found in ${page}`);
  return m[0];
};
const line = (re, what) => {
  const m = src.match(re);
  if (!m) fail(`${what} not found in ${page}`);
  return m[0];
};
let THREE;
try {
  THREE = await import(pathToFileURL(vendor).href);
} catch (err) {
  fail(`three.js did not load from ${vendor}: ${err.message}`);
}

// The pure section, exactly as sim-check.mjs cuts it: the glass, the pieces and the simulation.
const startAt = src.indexOf('/* ---------- the glass');
const endAt = src.indexOf('/* ---------- scene');
if (!(startAt > 0 && endAt > startAt)) fail('the "the glass" .. "scene" section was not found in the page');
const simCode = src.slice(startAt, endAt);
// Playback: the functions and the state lines they read, cut by name.
const playCode = [
  line(/const settings = \{[^\n]*\};/, 'settings'),
  'let rec = null, meshes = [];',
  'let camAim = [];',
  line(/const aim = new THREE\.Vector3\(\);/, 'aim'),
  line(/const qa = new THREE\.Quaternion\(\), qb = new THREE\.Quaternion\(\);/, 'qa, qb'),
  line(/const play = \{[^\n]*\};/, 'play'),
  line(/const RAMP = [\d.]+;/, 'RAMP'),
  'let last = 0;',
  ...['newDrop', 'buildCameraPath', 'placeCamera', 'showFrame', 'setTime', 'scrubbed', 'togglePlay', 'frame'].map(cut),
].join('\n');

// Everything the cut code reaches outside itself: DOM stubs, the page's own three.js objects where it reads them back.
// Math is shadowed for the cut code only, so its Math.random is the seeded one while three.js's own Math.random (the
// uuid of every Mesh and BufferGeometry newDrop makes) stays native and cannot shift the page's draws.
function makePage(view, rand = Math.random) {
  const M = Object.create(Math);
  M.random = rand;
  const dustGeo = new THREE.BufferGeometry();
  dustGeo.setAttribute('position', new THREE.Float32BufferAttribute(new Float32Array(260 * 3), 3));
  const env = {
    Math: M, THREE, scene: { add() {}, remove() {} }, glassMat: new THREE.MeshBasicMaterial(), dustGeo, dustPts: { visible: false },
    intact: new THREE.Object3D(), camera: new THREE.PerspectiveCamera(32, view.w / view.h, 0.01, 30),
    window: { innerWidth: view.w, innerHeight: view.h }, modeEl: { textContent: '' }, timeEl: { textContent: '' },
    hint: { classList: { add() {} } }, scrub: { value: '0' }, playBtn: { textContent: '', setAttribute() {} },
    renderer: { render() {} }, requestAnimationFrame() {}, reduceMotion: { matches: view.reduce },
    performance: { now: () => view.clock },
  };
  const names = Object.keys(env);
  const api = new Function(...names, `${simCode}
${playCode}
return {
  makePieces, simulate, buildCameraPath, newDrop, frame, setTime, scrubbed, togglePlay, settings, play,
  rec: () => rec, camAim: () => camAim, meshes: () => meshes, aim: () => [aim.x, aim.y, aim.z],
  setRec: (r) => { rec = r; },
};`)(...Object.values(env));
  return { ...api, env };
}

// The seeded rand of the page's sim-check.mjs; slowsmash.py's lehmer() is its port.
const lehmer = (seed) => { let s = seed; return () => ((s = (s * 16807) % 2147483647) / 2147483647); };
const v3 = (v) => [v.x, v.y, v.z];

function dumpPieces(seeds) {
  const pg = makePage({ w: 120, h: 76, reduce: false, clock: 0 });
  return seeds.map((seed) => ({ seed, pieces: pg.makePieces(lehmer(seed)).map((p) => ({ kind: p.kind, pos: p.pos, idx: p.idx,
    centroid: p.centroid, size: p.size, contactPts: p.contactPts })) }));
}

function dumpSim(runs) {
  const pg = makePage({ w: 120, h: 76, reduce: false, clock: 0 });
  const out = [];
  for (const run of runs) {
    const rand = lehmer(run.seed);
    const rec = pg.simulate(pg.makePieces(rand), rand, { force: run.force + NUDGE, bounce: run.bounce });
    out.push({ run, stride: rec.stride, slideEnd: rec.slideEnd, impact: rec.impact, impactPoint: v3(rec.impactPoint),
      duration: rec.duration, breakFrame: rec.breakFrame, frames: rec.frames.length });
    for (const f of rec.frames) out.push(Array.from(f));
    pg.setRec(rec);
    pg.buildCameraPath();
    out.push({ camAim: pg.camAim() });
  }
  return out;
}

// Playback: the page's newDrop() and frame(now), driven by the event list slowsmash.py --dump-play printed.
function dumpPlay(runs) {
  const out = [];
  for (const run of runs) {
    const view = { w: run.view[0], h: run.view[1], reduce: run.reduce, clock: 0 };
    const pg = makePage(view, lehmer(run.seed));
    Object.assign(pg.settings, { speed: run.speed, force: run.force + NUDGE, bounce: run.bounce });
    pg.newDrop();
    const rec = pg.rec();
    out.push({ run, duration: rec.duration, impact: rec.impact, pieces: pg.meshes().length });
    const events = new Map(run.events.map(([f, kind, v]) => [f, [kind, v]]));
    for (let f = 0; f < run.now.length; f++) {
      view.clock = run.now[f];
      const ev = events.get(f);
      if (ev) {
        const [kind, v] = ev;
        // The page's pointermove/pointerdown and keydown handlers, which call these same functions.
        if (kind === 'point') { pg.setTime(v * rec.duration); pg.scrubbed(); }
        else if (kind === 'step') { pg.setTime(pg.play.t + (1 / 120) * v); pg.scrubbed(); }
        else if (kind === 'space') { pg.togglePlay(); pg.scrubbed(); }
      }
      pg.frame(run.now[f]);
      const { env } = pg;
      // intact first, then one mesh per piece, as showFrame orders them
      const objs = [env.intact, ...pg.meshes()].map((m) => [m.position.x, m.position.y, m.position.z,
        m.quaternion.x, m.quaternion.y, m.quaternion.z, m.quaternion.w, m.visible ? 1 : 0]);
      out.push({ f, t: pg.play.t, hold: pg.play.hold, running: pg.play.running ? 1 : 0, scrub: env.scrub.value,
        mode: env.modeEl.textContent, time: env.timeEl.textContent, objs,
        dust: Array.from(env.dustGeo.attributes.position.array), dustVisible: env.dustPts.visible ? 1 : 0,
        cam: v3(env.camera.position), aim: pg.aim() });
    }
  }
  return out;
}

function python(args) {
  let text;
  try {
    text = execFileSync('python3', ['-B', join(repo, 'slowsmash.py'), ...args], { encoding: 'utf8', maxBuffer: 1 << 30 });
  } catch (err) {
    fail(`slowsmash.py ${args.join(' ')} failed: ${err.message}`);
  }
  return text.trim().split('\n').map((l) => JSON.parse(l));
}

function compare(name, js, py) {
  const s = { values: 0, bad: 0, maxAbs: 0, maxRel: 0, worst: '', first: '' };
  const walk = (x, y, path) => {
    if (typeof x === 'number' && typeof y === 'number') {
      s.values++;
      const d = Math.abs(x - y);
      const rel = d === 0 ? 0 : d / Math.max(Math.abs(x), Math.abs(y));
      if (d > s.maxAbs) { s.maxAbs = d; s.worst = path; }
      if (rel > s.maxRel) s.maxRel = rel;
      // NaN on one side only must count: NaN > TOL is false, so test for 'not within' instead.
      const within = (Number.isNaN(x) && Number.isNaN(y)) || d <= TOL || rel <= TOL;
      if (!within && !s.bad++) s.first = `${path}: js ${x} python ${y}`;
    } else if (Array.isArray(x) && Array.isArray(y) && x.length === y.length) {
      x.forEach((v, i) => walk(v, y[i], `${path}[${i}]`));
    } else if (x && y && typeof x === 'object' && typeof y === 'object' && !Array.isArray(x) && !Array.isArray(y)) {
      const keys = new Set([...Object.keys(x), ...Object.keys(y)]);
      for (const k of keys) walk(x[k], y[k], `${path}.${k}`);
    } else {
      s.values++;
      const what = Array.isArray(x) && Array.isArray(y) ? `length js ${x.length} python ${y.length}` : `js ${JSON.stringify(x)} python ${JSON.stringify(y)}`;
      if (x !== y && !s.bad++) s.first = `${path}: ${what}`;
    }
  };
  if (js.length !== py.length) {
    s.bad++;
    s.first = `line count: js ${js.length} python ${py.length}`;
  } else {
    js.forEach((row, i) => walk(row, py[i], `line ${i + 1}`));
  }
  console.log(`${s.bad ? 'FAIL' : 'PASS'}  ${name}: ${js.length} lines, ${s.values} values, ${s.bad} beyond ${TOL}, ` +
    `max abs diff ${s.maxAbs.toExponential(3)}${s.worst ? ` (${s.worst})` : ''}, max rel diff ${s.maxRel.toExponential(3)}`);
  if (s.bad) console.log(`      first difference: ${s.first}`);
  return s.bad === 0;
}

console.log(`page: ${page}`);
if (NATIVE) {
  console.log('native-math run: V8\'s own Math.sin/cos/exp/atan2, which round differently from slowsmash.py in the last bit');
} else {
  Object.assign(Math, { sin, cos, exp, atan2 });
  console.log('math: fdlibm sin, cos, exp, atan2 installed into Math on the page side, the same as slowsmash.py\'s js_* functions');
}
console.log(`three.js: ${THREE.REVISION === '170' ? 'r170' : `r${THREE.REVISION} (the page uses r170)`} from ${vendor}`);
if (CONTROL) console.log('control run: Force is 1e-6 higher on the page side, the comparison must fail');

const pyPieces = python(['--dump-pieces']);
const ok1 = compare('--dump-pieces', dumpPieces(pyPieces.map((l) => l.seed)), pyPieces);
const pySim = python(['--dump-sim']);
const ok2 = compare('--dump-sim', dumpSim(pySim.filter((l) => l.run).map((l) => l.run)), pySim);
const pyPlay = python(['--dump-play']);
const ok3 = compare('--dump-play', dumpPlay(pyPlay.filter((l) => l.run).map((l) => l.run)), pyPlay);
process.exit(ok1 && ok2 && ok3 ? 0 : 1);
