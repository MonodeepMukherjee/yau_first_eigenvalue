// Interactive models of Lawson's ruled minimal surfaces tau_{m,k} in S^3.
// The page embeds window.TAU (from numerics/lawson_tau_figures.py): spectra and profile functions.
import * as THREE from 'three';
import { OrbitControls } from 'three/examples/jsm/controls/OrbitControls.js';
import { RoomEnvironment } from 'three/examples/jsm/environments/RoomEnvironment.js';

const TAU = window.TAU, PI = Math.PI;
const $ = id => document.getElementById(id);
const canvas = $('c');
const renderer = new THREE.WebGLRenderer({ canvas, antialias: true, preserveDrawingBuffer: true });
renderer.toneMapping = THREE.ACESFilmicToneMapping;
renderer.toneMappingExposure = 1.05;
const scene = new THREE.Scene();
scene.background = new THREE.Color(0x0b0b1a);
scene.environment = new THREE.PMREMGenerator(renderer).fromScene(new RoomEnvironment(), 0.04).texture;
scene.environmentIntensity = 0.45;
const camera = new THREE.PerspectiveCamera(32, 1, 0.1, 100);
const controls = new OrbitControls(camera, canvas);
controls.enableDamping = true;
for (const [c, i, p] of [[0xffffff, 1.9, [4, 6, 5]], [0x8fb4ff, 1.1, [-6, 1, 3]], [0xffa0d8, 1.0, [2, -5, -4]]]) {
  const l = new THREE.DirectionalLight(c, i); l.position.set(...p); camera.add(l);
}
scene.add(camera);

// proj: 'ball' | 'ring' | 'stereo'; trim: fraction of the outer shell that is cut away;
// cover: draw the surface in the branched cover S^3(m, k) (or S^3(m/2, k), S^3(m, k/2)) of S^3;
// s: 0 = in S^3, 1 = in the cover, in between the winding numbers are interpolated
const state = { m: 3, k: 1, color: 'first', proj: 'ring', ribbons: true, curves: true, cover: false, s: 0, turn: 0,
  trim: 0, spin: true, roll: false };
const group = new THREE.Group(); scene.add(group);
const material = new THREE.MeshPhysicalMaterial({
  vertexColors: true, side: THREE.DoubleSide, roughness: 0.32, metalness: 0.08, clearcoat: 0.7, clearcoatRoughness: 0.2 });
const uMax = { value: 1e3 };
// a thin black line along the zero set of the attribute phi, and the cut at radius uMax
material.onBeforeCompile = sh => {
  sh.uniforms.uMax = uMax;
  sh.vertexShader = sh.vertexShader.replace('#include <common>', '#include <common>\nattribute float phi; varying float vPhi; varying float vRad;')
    .replace('#include <begin_vertex>', '#include <begin_vertex>\nvPhi = phi; vRad = length(position);');
  sh.fragmentShader = sh.fragmentShader.replace('#include <common>', '#include <common>\nvarying float vPhi; varying float vRad; uniform float uMax;')
    .replace('#include <color_fragment>', `#include <color_fragment>
      if (vRad > uMax) discard;
      diffuseColor.rgb *= smoothstep(1.0, 2.4, abs(vPhi) / max(fwidth(vPhi), 1e-6));`);
};
let mesh, tubes = [];

const entry = () => TAU.surfaces.find(s => s.m === state.m && s.k === state.k);
const interp = (a, y) => {                       // periodic linear interpolation of samples of u(y)
  const n = a.length, t = ((y / (2 * PI)) % 1 + 1) % 1 * n, i = Math.floor(t) % n, f = t - Math.floor(t);
  return a[i] * (1 - f) + a[(i + 1) % n] * f;
};
// signed values: blue - pale - magenta; the angle x: hue circle
const DIV = ['#1238ff', '#00a5ff', '#36e3e0', '#f4f1ea', '#ffb52e', '#ff4d4d', '#e0119d'].map(h => new THREE.Color(h));
const ramp = (t, out) => {
  t = Math.min(1, Math.max(0, t)) * (DIV.length - 1);
  const i = Math.min(DIV.length - 2, Math.floor(t));
  return out.copy(DIV[i]).lerp(DIV[i + 1], t - i);
};

let F = null;                                    // orthonormal frame of R^4, last row = projection pole
function setPole(p) {
  const rows = [p.slice()];
  for (let i = 0; i < 4 && rows.length < 4; i++) {
    const e = [0, 0, 0, 0]; e[i] = 1;
    for (const r of rows) { const d = r.reduce((s, a, t) => s + a * e[t], 0); for (let t = 0; t < 4; t++) e[t] -= d * r[t]; }
    const n = Math.hypot(...e); if (n > 0.3) rows.push(e.map(a => a / n));
  }
  F = [rows[1], rows[2], rows[3], rows[0]].flat();
}
const BALL = 1.55, RING = 1.0, TUBE = 0.58;
const unrolled = () => state.cover && state.proj === 'ring';
// S^3 minus the circle C2 = {z1 = 0} is a solid torus: arg z1 = th runs around the ring, and
// (dist(., C1), arg z2) = (t, a) are polar coordinates of the disc
function ring(th, t, a, out) {
  const r = RING + t * Math.cos(a);
  return out.set(r * Math.cos(th), t * Math.sin(a), r * Math.sin(th));
}
// half 0: -pi/2 <= y <= pi/2 (cos y >= 0); half 1: pi/2 <= y <= 3 pi/2
function point(x, y, half, out) {
  const { m, k, turn, proj, s: cut } = state;
  if (proj === 'ring') {                         // the great circle x = const is a diameter of the disc
    const M = m + (2 - m % 2 - m) * cut, K = k + (2 - k % 2 - k) * cut;
    if (half && m % 2) { x += PI; y = k % 2 ? y - PI : PI - y; half = 0; }      // (x, y) ~ (x + pi, s y)
    return ring(M * x + (half ? PI : 0), (half ? PI - y : y) / (PI / 2) * TUBE, K * x, out);
  }
  const c = Math.cos(y), s = Math.sin(y), ct = Math.cos(turn), st = Math.sin(turn);
  const a0 = Math.cos(m * x) * c, q1 = Math.sin(m * x) * c, a2 = Math.cos(k * x) * s, q3 = Math.sin(k * x) * s;
  const q0 = a0 * ct - a2 * st, q2 = a0 * st + a2 * ct;        // rotation of S^3 in the (0,2)-plane
  const X = F[0] * q0 + F[1] * q1 + F[2] * q2 + F[3] * q3, Y = F[4] * q0 + F[5] * q1 + F[6] * q2 + F[7] * q3;
  const Z = F[8] * q0 + F[9] * q1 + F[10] * q2 + F[11] * q3, W = F[12] * q0 + F[13] * q1 + F[14] * q2 + F[15] * q3;
  const h = Math.min(1, Math.max(-1, W)), r = Math.sqrt(X * X + Y * Y + Z * Z) || 1e-9;
  // 'ball': geodesic distance from the antipole of the pole; 'stereo': stereographic projection
  const R = (proj === 'ball' ? (PI - Math.acos(h)) / PI * BALL : Math.min(r / (1 - h + 1e-9), 40) * 0.62) / r;
  return out.set(X * R, Y * R, Z * R);
}

const NX = 720, NH = 144, NV = 2 * (NH + 1);     // two halves of NH quads in y
const yOf = b => b <= NH ? -PI / 2 + b / NH * PI : PI / 2 + (b - NH - 1) / NH * PI;
function field() {
  const e = entry(), top = a => Math.max(...a) || 1;
  if (state.color === 'first') return { u: e.first.u, j: e.first.j, s: 1 };
  if (state.color === 'coord') return { u: null, j: state.m, s: 1 };
  // (x, y) ~ (x + pi, s y) sends f to -f for odd m and g to -g for odd k: then only |f|, |g| live on the surface
  if (state.color === 'f') return { u: e.f, j: 0, s: top(e.f), abs: e.m % 2 };
  if (state.color === 'g') return { u: e.g, j: 0, s: top(e.g), abs: e.k % 2 };
  return null;
}
function rebuild() {
  const g = new THREE.BufferGeometry(), n = (NX + 1) * NV, idx = [];
  const cuts = 9 * Math.max(state.m, 2);
  for (let a = 0; a < NX; a++) {
    const t = (a + 0.5) / NX * cuts;
    if (state.ribbons && t - Math.floor(t) > 0.56) continue;
    for (let b = 0; b < NV - 1; b++) {
      if (b === NH) continue;                    // no quad between the two halves
      const p = a * NV + b, q = p + NV;
      idx.push(p, q, p + 1, q, q + 1, p + 1);
    }
  }
  for (const name of ['position', 'normal', 'color'])
    g.setAttribute(name, new THREE.BufferAttribute(new Float32Array(3 * n), 3));
  g.setAttribute('phi', new THREE.BufferAttribute(new Float32Array(n), 1));
  g.setIndex(idx);
  if (mesh) { group.remove(mesh); mesh.geometry.dispose(); }
  mesh = new THREE.Mesh(g, material); mesh.frustumCulled = false; group.add(mesh);
  paint(); place();
}
function paint() {
  const col = mesh.geometry.attributes.color, phi = mesh.geometry.attributes.phi, C = new THREE.Color(), v = field();
  for (let a = 0, p = 0; a <= NX; a++) for (let b = 0; b < NV; b++, p++) {
    const x = a / NX * PI, y = yOf(b);
    if (!v) { C.setHSL((x / PI + 0.55) % 1, 1, 0.42); phi.setX(p, 1); } else {
      let val = (v.u ? interp(v.u, y) : Math.cos(y)) / v.s * Math.cos(v.j * x);
      if (v.abs) val = Math.abs(val);
      ramp(0.5 + 0.5 * Math.sign(val) * Math.pow(Math.abs(val), 0.75), C);
      phi.setX(p, val);
    }
    col.setXYZ(p, C.r, C.g, C.b);
  }
  col.needsUpdate = phi.needsUpdate = true;
}
function tube(curve, color, radius, closed) {
  const pts = []; for (let i = 0; i < (closed ? 400 : 401); i++) pts.push(curve(i / 400, new THREE.Vector3()));
  const t = new THREE.Mesh(new THREE.TubeGeometry(new THREE.CatmullRomCurve3(pts, closed), 600, radius, 10, closed),
    new THREE.MeshBasicMaterial({ color, toneMapped: false }));
  t.frustumCulled = false; tubes.push(t); group.add(t);
}
function place() {
  const pos = mesh.geometry.attributes.position, nor = mesh.geometry.attributes.normal, h = 1e-3;
  const P = new THREE.Vector3(), A = new THREE.Vector3(), B = new THREE.Vector3(), N = new THREE.Vector3();
  for (let a = 0, p = 0; a <= NX; a++) for (let b = 0; b < NV; b++, p++) {
    const x = a / NX * PI, y = yOf(b), half = b > NH;
    point(x, y, half, P); point(x + h, y, half, A).sub(P); point(x, y + h, half, B).sub(P);
    N.crossVectors(A, B).normalize();
    pos.setXYZ(p, P.x, P.y, P.z); nor.setXYZ(p, N.x, N.y, N.z);
  }
  pos.needsUpdate = nor.needsUpdate = true;
  uMax.value = state.proj === 'ball' && state.trim > 0 ? BALL * (1 - state.trim) : 1e3;
  for (const t of tubes) { group.remove(t); t.geometry.dispose(); t.material.dispose(); }
  tubes = [];
  if (!state.curves) return;
  const { m, k } = state;
  // great circles covered by several sheets: C1 (m sheets), C2 (k sheets)
  if (state.proj === 'ring') {
    tube((s, o) => ring(s * 2 * PI, 0, 0, o), 0xffe02e, 0.02, true);
    // the two ends of the diameters: (m,k) torus knots
    for (const half of m % 2 ? [0] : [0, 1]) for (const y of [-PI / 2, PI / 2])
      tube((s, o) => point(s * (m % 2 ? 2 : 1) * PI, y + half * PI, half, o), 0xffffff, 0.012, false);
  } else {
    tube((s, o) => point(s * 2 * PI / m, 0, 0, o), 0xffe02e, 0.02, true);
    if (k > 1) tube((s, o) => point(s * 2 * PI / k, PI / 2, 0, o), 0x3dffa8, 0.02, true);
  }
}

function info() {
  const e = entry(), fmt = x => x.toFixed(4), one = e.m === 1;
  $('name').innerHTML = `τ<sub>${e.m},${e.k}</sub>`;
  $('kind').textContent = one ? 'Clifford torus, embedded'
    : `${e.kind === 'torus' ? 'Torus' : 'Klein bottle'}; ${e.m} sheets cross along the yellow circle`
      + (e.k > 1 ? `, ${e.k} along the dual one` : '');
  $('lam').textContent = fmt(e.lambda1);
  $('bounds').innerHTML = one ? 'This is Yau’s value n = 2.' : `Bounds: ${fmt(Math.floor(e.lower * 1e4) / 1e4)} ≤ λ₁ ≤ ${fmt(Math.ceil(e.upper * 1e4) / 1e4)}`;
  $('idx').innerHTML = one ? '' : `The coordinates have eigenvalue 2, which is only λ<sub>${e.index_of_2}</sub> here.`;
  const j = e.first.j;
  $('legend').textContent = {
    first: `Colour: first eigenfunction ${j ? `cos(${j === 1 ? '' : j}x)·u(y)` : 'u(y)'}. Black line: its zero set.`,
    coord: 'Colour: the coordinate cos(mx)·cos y, eigenvalue 2. Black line: its zero set.',
    f: e.m % 2 ? 'Colour: |f|, f = arsinh(ρ cos y), which solves −Δf = tanh f and is defined up to sign here.'
      : 'Colour: f = arsinh(ρ cos y), which solves −Δf = tanh f.',
    g: e.k % 2 ? 'Colour: |g|, g = arcsin(κ sin y), which solves −Δg = tan g and is defined up to sign here.'
      : 'Colour: g = arcsin(κ sin y), which solves −Δg = tan g.',
    x: 'Colour: the angle x. Every ribbon follows great circles x = const.' }[state.color];
  $('where').textContent = {
    ring: unrolled() ? (e.m % 2 && e.k % 2 ? 'Unrolled in the branched cover the surface is embedded; the cone angles are '
        + `${2 * e.m}π and ${2 * e.k}π.` : `Unrolled in the branched cover two sheets still cross, along the ${e.m % 2 ? 'white edge' : 'yellow circle'}: a Klein bottle does not embed in S³.`)
      : `S³ cut open along the dual circle. Each cross-section shows ${e.m === 1 ? 'one diameter' : `${e.m} diameters`}, which are halves of the great circles x = const. The white edges are (m,k) torus knots.`,
    ball: 'S³ as a ball: distance from the centre is geodesic distance.',
    stereo: 'Stereographic projection of S³ to space.' }[state.proj];
  const press = (attr, val) => document.querySelectorAll(`[data-${attr}]`).forEach(b =>
    b.setAttribute('aria-pressed', b.dataset[attr] === val));
  press('s', `${e.m},${e.k}`); press('c', state.color); press('p', state.proj);
  $('roll').disabled = $('unroll').disabled = state.proj === 'ring';
  $('trim').disabled = state.proj !== 'ball';
  $('cover').disabled = state.proj !== 'ring';
}

// the part of the window that the panels leave free
function free() {
  const w = innerWidth, h = innerHeight;
  if (document.body.classList.contains('still')) return [0, 0, w, h];
  const a = $('facts').getBoundingClientRect(), b = $('ctl').getBoundingClientRect();
  return w <= 720 ? [0, a.bottom, w, b.top] : [a.right, 0, b.left, h];
}
function resize() {
  const w = innerWidth, h = innerHeight, [x0, y0, x1, y1] = free();
  renderer.setPixelRatio(Math.min(devicePixelRatio, 2)); renderer.setSize(w, h, false);
  camera.aspect = w / h;
  camera.setViewOffset(w, h, w / 2 - (x0 + x1) / 2, h / 2 - (y0 + y1) / 2, w, h);
  camera.updateProjectionMatrix();
  return Math.min(x1 - x0, y1 - y0) / h;         // usable fraction of the height
}
function view(az = 0.6, el = 0.62, d = 6.3) {
  d /= Math.max(resize(), 0.2);
  camera.position.set(d * Math.cos(el) * Math.cos(az), d * Math.sin(el), d * Math.cos(el) * Math.sin(az));
  controls.target.set(0, 0, 0); controls.update();
}
function show(opts = {}) { Object.assign(state, opts); state.s = opts.s ?? +state.cover; setPole(entry().pole); rebuild(); info(); }

for (const s of TAU.surfaces) {
  const b = document.createElement('button'); b.dataset.s = `${s.m},${s.k}`; b.innerHTML = `τ<sub>${s.m},${s.k}</sub>`;
  b.onclick = () => show({ m: s.m, k: s.k }); $('surfaces').append(b);
}
document.querySelectorAll('[data-c]').forEach(b => { b.onclick = () => { state.color = b.dataset.c; paint(); info(); }; });
document.querySelectorAll('[data-p]').forEach(b => { b.onclick = () => { state.proj = b.dataset.p; place(); info(); }; });
for (const id of ['ribbons', 'curves', 'cover', 'spin', 'roll']) {
  $(id).checked = state[id];
  $(id).onchange = () => {
    state[id] = $(id).checked;
    if (id === 'ribbons') rebuild(); else if (id === 'curves') place();
    info();
  };
}
$('trim').oninput = () => { state.trim = +$('trim').value; uMax.value = BALL * (1 - state.trim) + (state.trim ? 0 : 1); };
$('unroll').onclick = () => { state.turn = 0; $('roll').checked = state.roll = false; place(); };
if (matchMedia('(prefers-reduced-motion: reduce)').matches) { state.spin = false; $('spin').checked = false; }
show(); view(); addEventListener('resize', () => view());
let last = 0;
function tick(t) {
  const dt = Math.min(0.05, (t - last) / 1000); last = t;
  if (state.spin) group.rotation.y += 0.25 * dt;
  if (state.roll && state.proj !== 'ring') { state.turn += 0.3 * dt; place(); }
  const to = +state.cover;                       // move the winding numbers to those in the cover, and back
  if (state.s !== to) { state.s = state.s < to ? Math.min(to, state.s + dt / 2) : Math.max(to, state.s - dt / 2); place(); }
  controls.update(); renderer.render(scene, camera);
  if (!window.STILL) requestAnimationFrame(tick);
}
requestAnimationFrame(tick);
// used by the figure script
window.shot = o => {
  window.STILL = true; document.body.classList.add('still'); group.rotation.set(0, 0, 0);
  view(o.az, o.el, o.d); camera.position.y += o.up; controls.target.y = o.up; controls.update();
  show({ spin: false, roll: false, cover: false, turn: 0, trim: 0, ...o }); renderer.render(scene, camera);
};
