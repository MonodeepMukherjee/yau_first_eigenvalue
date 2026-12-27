// Killing fields of S^3 on closed minimal surfaces. The page embeds window.DATA (numerics/killing_figures.py).
// The vertex shader turns the surface by exp(turn A) in S^3, projects it, and computes u_A = <A x, N> and the two
// Gauss maps G+-(x) = self-dual / anti-self-dual part of x ^ N in S^2.
import * as THREE from 'three';
import { OrbitControls } from 'three/examples/jsm/controls/OrbitControls.js';
import { RoomEnvironment } from 'three/examples/jsm/environments/RoomEnvironment.js';

const DATA = window.DATA, $ = id => document.getElementById(id), canvas = $('c');
const renderer = new THREE.WebGLRenderer({ canvas, antialias: true, preserveDrawingBuffer: true });
renderer.toneMapping = THREE.ACESFilmicToneMapping;
renderer.toneMappingExposure = 1.0;
const scene = new THREE.Scene();
scene.background = new THREE.Color(0x0b0b1a);
scene.environment = new THREE.PMREMGenerator(renderer).fromScene(new RoomEnvironment(), 0.04).texture;
scene.environmentIntensity = 0.34;
const camera = new THREE.PerspectiveCamera(32, 1, 0.1, 100);
const controls = new OrbitControls(camera, canvas);
controls.enableDamping = true;
for (const [c, i, p] of [[0xffffff, 1.6, [4, 6, 5]], [0x8fb4ff, 1.1, [-6, 1, 3]], [0xffa0d8, 1.0, [2, -5, -4]]]) {
  const l = new THREE.DirectionalLight(c, i); l.position.set(...p); camera.add(l);
}
scene.add(camera);
const group = new THREE.Group(); scene.add(group);

const bin = (s, T) => { const b = atob(s), a = new Uint8Array(b.length); for (let i = 0; i < b.length; i++) a[i] = b.charCodeAt(i); return new T(a.buffer); };
for (const s of DATA) { s.X = bin(s.X, Float32Array); s.N = bin(s.N, Float32Array); s.T = bin(s.T, Uint32Array); for (const f of s.fields) f.v = bin(f.v, Int16Array); }

// a = coefficients of A in the planes 01 02 03 12 13 23; color: 'u' or the number of a field; view: 's3', 'g+', 'g-'
const PAIRS = [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]];
const state = { id: 0, a: [0, 0, 0, 0, 0, 1], color: 'u', view: 's3', turn: 0, lines: true, spin: true, play: false, cut: false, flow: 0 };
const U = { R: { value: new THREE.Matrix4() }, A: { value: new THREE.Matrix4() }, F: { value: new THREE.Matrix4() }, uScale: { value: 1 },
  uUseU: { value: 1 }, uU: { value: 1 }, uGauss: { value: 0 }, uCut: { value: 0 }, uMax: { value: 2.5 }, uRad: { value: 0.01 }, uFlow: { value: 0 } };
const COMMON = `
attribute vec4 x4; attribute vec4 n4;
uniform mat4 R, A, F; uniform float uScale, uUseU, uU, uGauss;
varying float vVal; varying float vRad; varying vec3 vBall;
vec3 proj(vec4 y) { vec4 z = F * y; return uScale * z.xyz / (1.0 - z.w); }
vec3 dproj(vec4 y, vec4 m) { vec4 z = F * y, w = F * m; float d = 1.0 - z.w; return w.xyz / d + z.xyz * w.w / (d * d); }
vec3 gaussMap(vec4 x, vec4 n, float s) {
  float a = x.x*n.y-x.y*n.x, b = x.x*n.z-x.z*n.x, c = x.x*n.w-x.w*n.x, d = x.y*n.z-x.z*n.y, e = x.y*n.w-x.w*n.y, f = x.z*n.w-x.w*n.z;
  return normalize(vec3(a + s * f, b - s * e, c + s * d));
}`;
const material = new THREE.MeshPhysicalMaterial({ side: THREE.DoubleSide, roughness: 0.3, metalness: 0.08, clearcoat: 0.55, clearcoatRoughness: 0.18 });
material.onBeforeCompile = sh => {
  Object.assign(sh.uniforms, U);
  sh.vertexShader = sh.vertexShader.replace('#include <common>', '#include <common>\nattribute float val;' + COMMON)
    .replace('#include <beginnormal_vertex>', `vec4 y4 = R * x4, m4 = R * n4;
      vec3 gg = gaussMap(x4, n4, uGauss);
      vec3 objectNormal = uGauss == 0.0 ? normalize(dproj(y4, m4)) : gg;`)
    .replace('#include <begin_vertex>', `vec3 transformed = uGauss == 0.0 ? proj(y4) : gg * (1.21 + 0.03 * max(0.0, mix(val, dot(A * x4, n4) / uU, uUseU)));
      vRad = uGauss == 0.0 ? length(transformed) : 0.0; vVal = mix(val, dot(A * x4, n4) / uU, uUseU);`);
  sh.fragmentShader = sh.fragmentShader.replace('#include <common>', `#include <common>
varying float vVal; varying float vRad; uniform float uCut, uMax, uGauss;
vec3 ramp(float v) {
  float t = clamp(0.5 + 0.5 * sign(v) * pow(abs(v), 0.6), 0.0, 1.0) * 6.0;
  vec3 c[7]; c[0] = vec3(.007,.040,1.); c[1] = vec3(0.,.376,1.); c[2] = vec3(.037,.768,.745); c[3] = vec3(.905,.879,.823);
  c[4] = vec3(1.,.462,.027); c[5] = vec3(1.,.074,.074); c[6] = vec3(.745,.005,.337);
  for (int i = 0; i < 6; i++) if (t <= float(i + 1)) return mix(c[i], c[i + 1], t - float(i));
  return c[6];
}`).replace('#include <color_fragment>', `
      if (vRad > uMax || (uCut > 0.5 && vVal < 0.0)) discard;
      diffuseColor.rgb = ramp(vVal) * mix(1.0, smoothstep(0.8, 2.2, abs(vVal) / max(fwidth(vVal), 1e-6)), smoothstep(1e-4, 5e-4, fwidth(vVal)));`)
    .replace('#include <normal_fragment_begin>', `#include <normal_fragment_begin>
      if (uGauss != 0.0) { normal = normalize(vNormal); nonPerturbedNormal = normal; }`);
};
const lineMaterial = new THREE.MeshPhysicalMaterial({ roughness: 0.25, metalness: 0.0, emissive: 0xffffff, emissiveIntensity: 0.32, color: 0xffffff });
lineMaterial.onBeforeCompile = sh => {
  Object.assign(sh.uniforms, U);
  sh.vertexShader = sh.vertexShader.replace('#include <common>', `#include <common>\nattribute vec4 t4; attribute vec3 par; uniform float uRad; varying float vS;` + COMMON)
    .replace('#include <beginnormal_vertex>', `vec4 y4 = R * x4;
      vec3 nn = normalize(dproj(y4, R * n4)), tt = normalize(dproj(y4, R * t4));
      vec3 objectNormal = cos(par.x) * nn + sin(par.x) * cross(tt, nn);`)
    .replace('#include <begin_vertex>', `vec3 base = proj(y4); float sz = uScale / (1.0 - (F * y4).w);
      vRad = length(base); vVal = 0.0; vS = par.y;
      vec3 transformed = base + objectNormal * uRad * par.z * sz;`);
  sh.fragmentShader = sh.fragmentShader.replace('#include <common>', '#include <common>\nvarying float vRad; varying float vS; uniform float uMax, uFlow;')
    .replace('#include <color_fragment>', `if (vRad > uMax) discard;
      float w = fract(vS - uFlow); diffuseColor.rgb = mix(vec3(0.35, 0.38, 0.75), vec3(1.0, 0.97, 0.80), w * w);`);
};
let mesh, lines;
const ball = new THREE.Mesh(new THREE.SphereGeometry(1.2, 128, 96), new THREE.MeshPhysicalMaterial({ color: 0x232048, roughness: 0.5, metalness: 0.2, clearcoat: 0.5 }));
const equators = new THREE.Group();
for (const r of [[0, 0, 0], [Math.PI / 2, 0, 0], [0, Math.PI / 2, 0]]) {
  const t = new THREE.Mesh(new THREE.TorusGeometry(1.222, 0.004, 8, 200), new THREE.MeshBasicMaterial({ color: 0x8f8ac0 }));
  t.rotation.set(...r); equators.add(t);
}
group.add(ball, equators);

const skew = a => { const M = new Float64Array(16); PAIRS.forEach(([i, j], q) => { M[4 * i + j] = -a[q]; M[4 * j + i] = a[q]; }); return M; };
const mul = (A, B) => { const C = new Float64Array(16); for (let i = 0; i < 4; i++) for (let j = 0; j < 4; j++) for (let k = 0; k < 4; k++) C[4 * i + j] += A[4 * i + k] * B[4 * k + j]; return C; };
function expm(A) {                               // scaling and squaring
  let S = A.map(v => v / 1024), E = new Float64Array(16), P; for (let i = 0; i < 4; i++) E[5 * i] = 1;
  P = E.slice(); for (let k = 1; k < 7; k++) { P = mul(P, S).map(v => v / k); E = E.map((v, i) => v + P[i]); }
  for (let i = 0; i < 10; i++) E = mul(E, E);
  return E;
}
function frame(p) {
  const rows = [p.slice()];
  for (let i = 0; i < 4 && rows.length < 4; i++) {
    const e = [0, 0, 0, 0]; e[i] = 1;
    for (const r of rows) { const d = r.reduce((s, a, t) => s + a * e[t], 0); for (let t = 0; t < 4; t++) e[t] -= d * r[t]; }
    const n = Math.hypot(...e); if (n > 0.3) rows.push(e.map(a => a / n));
  }
  return [rows[1], rows[2], rows[3], rows[0]].flat();
}
function orient(s, F) {                          // make the winding agree with N after the projection
  const y = (A, i) => [0, 1, 2, 3].map(r => F[4 * r] * A[4 * i] + F[4 * r + 1] * A[4 * i + 1] + F[4 * r + 2] * A[4 * i + 2] + F[4 * r + 3] * A[4 * i + 3]);
  let vote = 0;
  for (let t = 0; t < s.T.length; t += 3 * 97) {
    const p = [0, 1, 2].map(e => { const z = y(s.X, s.T[t + e]); return new THREE.Vector3(z[0], z[1], z[2]).divideScalar(1 - z[3]); });
    const z = y(s.X, s.T[t]), w = y(s.N, s.T[t]), d = 1 - z[3], n = new THREE.Vector3(...[0, 1, 2].map(i => w[i] / d + z[i] * w[3] / (d * d)));
    vote += Math.sign(p[1].sub(p[0]).cross(p[2].sub(p[0])).dot(n));
  }
  if (vote < 0) for (let t = 0; t < s.T.length; t += 3) [s.T[t + 1], s.T[t + 2]] = [s.T[t + 2], s.T[t + 1]];
}

// orbits of the tangential field K^T: straight pieces in triangles, from edge to edge
function neighbours(s) {
  if (s.adj) return s.adj;
  const m = new Map(), n = s.T.length / 3, adj = new Int32Array(3 * n).fill(-1);
  for (let t = 0; t < n; t++) for (let e = 0; e < 3; e++) {
    const a = s.T[3 * t + e], b = s.T[3 * t + (e + 1) % 3], k = a < b ? a * 2 ** 26 + b : b * 2 ** 26 + a;
    if (m.has(k)) { const o = m.get(k); adj[3 * t + e] = o; adj[o] = 3 * t + e; } else m.set(k, 3 * t + e);
  }
  return s.adj = adj;
}
function trace(s, A, count, length) {
  const adj = neighbours(s), n = s.T.length / 3, X = s.X, out = [], hits = new Uint8Array(n);
  let seed = 7; const rnd = () => (seed = (seed * 16807) % 2147483647) / 2147483647;
  const P = i => [X[4 * i], X[4 * i + 1], X[4 * i + 2], X[4 * i + 3]], dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2] + a[3] * b[3];
  const comb = (l, v) => v[0].map((_, i) => l[0] * v[0][i] + l[1] * v[1][i] + l[2] * v[2][i]);
  for (let tries = 0; tries < 40 * count && out.length < count; tries++) {
    let t = Math.floor(rnd() * n), l = [1 / 3, 1 / 3, 1 / 3], len = 0, last = -1; const pts = [];
    if (hits[t]) continue;
    for (let step = 0; step < 900 && len < length; step++) {
      const id = [0, 1, 2].map(e => s.T[3 * t + e]), v = id.map(P), x = comb(l, v);
      const K = [0, 1, 2, 3].map(i => A[4 * i] * x[0] + A[4 * i + 1] * x[1] + A[4 * i + 2] * x[2] + A[4 * i + 3] * x[3]);
      const e1 = v[1].map((c, i) => c - v[0][i]), e2 = v[2].map((c, i) => c - v[0][i]);
      const g11 = dot(e1, e1), g12 = dot(e1, e2), g22 = dot(e2, e2), D = g11 * g22 - g12 * g12, k1 = dot(K, e1), k2 = dot(K, e2);
      const c1 = (g22 * k1 - g12 * k2) / D, c2 = (g11 * k2 - g12 * k1) / D, d = [-c1 - c2, c1, c2];
      const T = e1.map((c, i) => c1 * c + c2 * e2[i]), sp = Math.sqrt(dot(T, T));
      if (sp < 0.03) break;
      const N = [0, 1, 2, 3].map(i => l[0] * s.N[4 * id[0] + i] + l[1] * s.N[4 * id[1] + i] + l[2] * s.N[4 * id[2] + i]);
      pts.push({ x, N, T: T.map(c => c / sp), len });
      let best = Infinity, w = -1;
      for (let e = 0; e < 3; e++) if (e !== last && d[e] < 0 && -l[e] / d[e] < best) { best = -l[e] / d[e]; w = e; }
      if (w < 0) break;
      hits[t] = 1; len += best * sp;
      l = l.map((c, e) => Math.max(0, c + best * d[e])); l[w] = 0;
      const edge = (w + 1) % 3, o = adj[3 * t + edge], t2 = Math.floor(o / 3), f = o % 3;       // the edge opposite to corner w
      const val = new Map([[id[(w + 1) % 3], l[(w + 1) % 3]], [id[(w + 2) % 3], l[(w + 2) % 3]]]);
      if (o < 0) break;
      t = t2; l = [0, 1, 2].map(e => val.get(s.T[3 * t + e]) || 0); last = (f + 2) % 3;
      const q = l[0] + l[1] + l[2]; l = l.map(c => c / q);
    }
    if (len > length * 0.35) {
      let e = 0; const keep = pts.filter(p => { if (p.len < e) return false; e = p.len + 0.012; return true; });
      out.push({ keep, len });
    }
  }
  const M = 8, pos = { x4: [], n4: [], t4: [], par: [] }, idx = [];
  for (const { keep, len } of out) {
    const o = pos.par.length / 3, ph = rnd();
    keep.forEach((p, i) => {
      const f = p.len / len, r = Math.min(1, 12 * f, 12 * (1 - f)) * (0.35 + 0.65 * f), nx = Math.hypot(...p.x);
      for (let k = 0; k < M; k++) { pos.x4.push(...p.x.map(c => c / nx)); pos.n4.push(...p.N); pos.t4.push(...p.T); pos.par.push(2 * Math.PI * k / M, p.len / 0.9 + ph, r); }
      if (i) for (let k = 0; k < M; k++) { const a = o + (i - 1) * M + k, b = o + (i - 1) * M + (k + 1) % M; idx.push(a, b, a + M, b, b + M, a + M); }
    });
  }
  const g = new THREE.BufferGeometry();
  for (const k in pos) g.setAttribute(k, new THREE.Float32BufferAttribute(pos[k], k === 'par' ? 3 : 4));
  g.setAttribute('position', new THREE.Float32BufferAttribute(new Float32Array(pos.par.length), 3));
  g.setAttribute('normal', new THREE.Float32BufferAttribute(new Float32Array(pos.par.length), 3));
  g.setIndex(idx); return g;
}

let built = -1;
function rebuild() {
  const s = DATA[state.id];
  if (built !== state.id) {
    built = state.id;
    if (mesh) { group.remove(mesh); mesh.geometry.dispose(); }
    const g = new THREE.BufferGeometry(), n = s.X.length / 4;
    g.setAttribute('position', new THREE.BufferAttribute(new Float32Array(3 * n), 3));
    g.setAttribute('normal', new THREE.BufferAttribute(new Float32Array(3 * n), 3));
    g.setAttribute('x4', new THREE.BufferAttribute(s.X, 4)); g.setAttribute('n4', new THREE.BufferAttribute(s.N, 4));
    g.setAttribute('val', new THREE.BufferAttribute(new Float32Array(n), 1));
    g.setIndex(new THREE.BufferAttribute(s.T, 1));
    mesh = new THREE.Mesh(g, material); mesh.frustumCulled = false; group.add(mesh);
    const F = frame(s.pole); orient(s, F); s.adj = null; mesh.geometry.index.needsUpdate = true;
    U.F.value.set(...F); U.uScale.value = s.scale;
  }
  const A = skew(state.a), v = mesh.geometry.attributes.val;
  U.A.value.set(...A);
  let m = 1e-6; for (let i = 0; i < s.X.length; i += 4) {
    let u = 0; for (let a = 0; a < 4; a++) for (let b = 0; b < 4; b++) u += A[4 * a + b] * s.X[i + b] * s.N[i + a];
    m = Math.max(m, Math.abs(u));
  }
  U.uU.value = Math.max(m, 0.02);
  U.uUseU.value = state.color === 'u' ? 1 : 0;
  if (state.color !== 'u') { const f = s.fields[+state.color].v; for (let i = 0; i < f.length; i++) v.array[i] = f[i] / 32767; v.needsUpdate = true; }
  if (lines) { group.remove(lines); lines.geometry.dispose(); lines = null; }
  if (state.lines && state.view === 's3') {
    lines = new THREE.Mesh(trace(s, A, state.count || 260, state.length || 1.1), lineMaterial); lines.frustumCulled = false; group.add(lines);
  }
  U.uRad.value = state.rad || 0.011;
  place();
}
function place() {
  U.R.value.set(...expm(skew(state.a).map(v => v * state.turn)));
  const g = state.view === 's3' ? 0 : state.view === 'g+' ? 1 : -1;
  U.uGauss.value = g; U.uCut.value = g || state.cut ? 1 : 0; ball.visible = equators.visible = !!g;
}
function size(w, h) { renderer.setPixelRatio(window.STILL ? 1 : Math.min(devicePixelRatio, 2)); renderer.setSize(w, h, false); camera.aspect = w / h; camera.updateProjectionMatrix(); }

if (window.STILL) {
  window.shot = o => {                           // one tile (x, y, tw, th) of a W x H picture
    Object.assign(state, { a: [0, 0, 0, 0, 0, 1], color: 'u', view: 's3', turn: 0, lines: true, cut: false, flow: 0, count: 260, length: 1.1, rad: 0.011 }, o);
    rebuild(); U.uFlow.value = state.flow;
    renderer.setPixelRatio(1); renderer.setSize(o.tw, o.th, true);
    camera.position.set(...(o.cam || [3.2, 2.4, 5.2])); camera.lookAt(0, 0, 0); camera.fov = o.fov || 32;
    camera.aspect = o.W / o.H; camera.setViewOffset(o.W, o.H, o.x, o.y, o.tw, o.th); camera.updateProjectionMatrix();
    renderer.render(scene, camera);
  };
} else {
  const sel = $('surface'); DATA.forEach((s, i) => sel.add(new Option(s.name, i)));
  const colors = () => { const c = $('color'); c.length = 0; c.add(new Option('u: push to the two sides', 'u')); DATA[state.id].fields.forEach((f, i) => c.add(new Option(f.name, i))); state.color = 'u'; };
  const facts = () => { const s = DATA[state.id]; $('title').textContent = s.name; $('info').textContent = s.info; };
  const sync = () => state.a.forEach((v, i) => { $('a' + i).value = v; });
  PAIRS.forEach(([i, j], q) => {
    const l = document.createElement('label'); l.className = 'row'; l.innerHTML = `<span>plane ${i + 1}${j + 1}</span><input type="range" id="a${q}" min="-1" max="1" step="0.05">`;
    $('sliders').append(l); $('a' + q).oninput = e => { state.a[q] = +e.target.value; rebuild(); };
  });
  sel.onchange = () => { state.id = +sel.value; state.turn = 0; $('turn').value = 0; colors(); facts(); rebuild(); };
  $('color').onchange = e => { state.color = e.target.value; rebuild(); };
  $('view').onchange = e => { state.view = e.target.value; rebuild(); };
  $('turn').oninput = e => { state.turn = +e.target.value; place(); };
  $('lines').onchange = e => { state.lines = e.target.checked; rebuild(); };
  $('cut').onchange = e => { state.cut = e.target.checked; place(); };
  $('play').onclick = () => { state.play = !state.play; $('play').textContent = state.play ? 'Pause' : 'Play'; };
  const resize = () => size(innerWidth, innerHeight); addEventListener('resize', resize); resize();
  camera.position.set(3.4, 2.6, 5.6); if (innerWidth < innerHeight) camera.position.multiplyScalar(1.7);
  colors(); facts(); sync(); rebuild();
  let prev = 0; renderer.setAnimationLoop(t => {
    const dt = Math.min(0.05, (t - prev) / 1000); prev = t;
    if (state.play) { state.turn = (state.turn + 0.5 * dt) % (2 * Math.PI); $('turn').value = state.turn; place(); }
    if (!matchMedia('(prefers-reduced-motion: reduce)').matches) U.uFlow.value += 0.35 * dt;
    controls.update(); renderer.render(scene, camera);
  });
}
