// Interactive models of desingularized Clifford tori in S^3 (Choe-Soret surfaces).
// The page embeds window.GLUE (from numerics/gluing_figures.py): one quad and its isometries per surface.
import * as THREE from 'three';
import { OrbitControls } from 'three/examples/jsm/controls/OrbitControls.js';
import { RoomEnvironment } from 'three/examples/jsm/environments/RoomEnvironment.js';

const GLUE = window.GLUE, $ = id => document.getElementById(id), PI = Math.PI;
const canvas = $('c');
const renderer = new THREE.WebGLRenderer({ canvas, antialias: true, preserveDrawingBuffer: true });
renderer.toneMapping = THREE.ACESFilmicToneMapping;
const scene = new THREE.Scene();
scene.background = new THREE.Color(0x0b0b1a);
scene.environment = new THREE.PMREMGenerator(renderer).fromScene(new RoomEnvironment(), 0.04).texture;
scene.environmentIntensity = 0.5;
const camera = new THREE.PerspectiveCamera(30, 1, 0.1, 100);
const controls = new OrbitControls(camera, canvas);
controls.enableDamping = true;
for (const [c, i, p] of [[0xffffff, 1.9, [4, 6, 5]], [0x8fb4ff, 1.1, [-6, 1, 3]], [0xffa0d8, 1.0, [2, -5, -4]]]) {
  const l = new THREE.DirectionalLight(c, i); l.position.set(...p); camera.add(l);
}
scene.add(camera);

// s: 0 = the crossing tori W_k, 1 = the minimal surface; turn: rotation of S^3; cut: clip half away
// open: project from a point of the second circle and clip at radius CLIP, so that both chains of necks show
const CLIP = 1.95, OPEN = 0.72, uMax = { value: 1e3 };
const state = { open: true, id: 3, color: 'torus', s: 1, want: 1, turn: 0, cut: false, circles: true, spin: true, roll: false };
const group = new THREE.Group(); scene.add(group);
const plane = new THREE.Plane(new THREE.Vector3(0, 0, -1), 0);
const material = new THREE.MeshPhysicalMaterial({ vertexColors: true, side: THREE.DoubleSide, roughness: 0.3,
  metalness: 0.1, clearcoat: 0.8, clearcoatRoughness: 0.18 });
material.onBeforeCompile = sh => {
  sh.uniforms.uMax = uMax;               // black line along the zero set of phi
  sh.vertexShader = sh.vertexShader.replace('#include <common>', '#include <common>\nattribute float phi; varying float vPhi; varying float vRad;')
    .replace('#include <begin_vertex>', '#include <begin_vertex>\nvPhi = phi; vRad = length(position);');
  sh.fragmentShader = sh.fragmentShader.replace('#include <common>', '#include <common>\nvarying float vPhi; varying float vRad; uniform float uMax;')
    .replace('#include <color_fragment>', `#include <color_fragment>
      if (vRad > uMax) discard;
      diffuseColor.rgb *= smoothstep(1.0, 2.4, abs(vPhi) / max(fwidth(vPhi), 1e-6));`);
};
const DIV = ['#1238ff', '#00a5ff', '#36e3e0', '#f4f1ea', '#ffb52e', '#ff4d4d', '#e0119d'].map(h => new THREE.Color(h));
const SHEET = ['#ff2e88', '#12b5ff', '#ffb000', '#19d3a2', '#9b5cff'].map(h => new THREE.Color(h));
const ramp = (t, out) => {
  t = Math.min(1, Math.max(0, t)) * (DIV.length - 1);
  const i = Math.min(DIV.length - 2, Math.floor(t));
  return out.copy(DIV[i]).lerp(DIV[i + 1], t - i);
};
const bytes = b => Uint8Array.from(atob(b), c => c.charCodeAt(0)).buffer;
for (const e of GLUE) for (const n of ['X', 'N', 'F', 'G']) e[n] = new Float32Array(bytes(e[n]));
for (const e of GLUE) e.next = new Int16Array(bytes(e.next));

let mesh, tubes = [], F, all;
const entry = () => GLUE[state.id];
function setPole(p) {                            // orthonormal frame, last row = projection pole
  const rows = [p.slice()];
  for (let i = 0; i < 4 && rows.length < 4; i++) {
    const e = [0, 0, 0, 0]; e[i] = 1;
    for (const r of rows) { const d = r.reduce((s, a, t) => s + a * e[t], 0); for (let t = 0; t < 4; t++) e[t] -= d * r[t]; }
    const n = Math.hypot(...e); if (n > 0.3) rows.push(e.map(a => a / n));
  }
  F = [rows[1], rows[2], rows[3], rows[0]].flat();
}
function project(a, b, c, d, out) {              // rotate by e^{i turn} in z1, then stereographic projection
  const ct = Math.cos(state.turn), st = Math.sin(state.turn);
  const q0 = a * ct - c * st, q2 = a * st + c * ct, n = Math.hypot(a, b, c, d);
  const v = r => (F[r] * q0 + F[r + 1] * b + F[r + 2] * q2 + F[r + 3] * d) / n;
  if (1 - v(12) < 1e-4) return out.set(99, 99, 99);
  const w = (state.open ? OPEN : entry().scale) / (1 - v(12));
  return out.set(v(0) * w, v(4) * w, v(8) * w);
}
function rebuild() {
  const e = entry(), nv = e.ny * e.nx, ng = e.G.length / 16, n = nv * ng, idx = [];
  for (let g = 0; g < ng; g++) for (let i = 0; i < e.ny - 1; i++) for (let j = 0; j < e.nx - 1; j++) {
    const p = g * nv + i * e.nx + j, q = p + e.nx; idx.push(p, q, p + 1, q, q + 1, p + 1);
  }
  const geo = new THREE.BufferGeometry();
  for (const a of ['position', 'normal', 'color']) geo.setAttribute(a, new THREE.BufferAttribute(new Float32Array(3 * n), 3));
  geo.setAttribute('phi', new THREE.BufferAttribute(new Float32Array(n), 1));
  if (mesh) { group.remove(mesh); mesh.geometry.dispose(); }
  mesh = new THREE.Mesh(geo, material); mesh.frustumCulled = false; group.add(mesh);
  all = Uint32Array.from(idx); setPole(state.open ? e.open : e.pole); place(); paint();
}
function place() {
  const e = entry(), nv = e.ny * e.nx, ng = e.G.length / 16, s = state.s;
  const pos = mesh.geometry.attributes.position, nor = mesh.geometry.attributes.normal;
  const P = new THREE.Vector3(), Q = new THREE.Vector3(), x = [0, 0, 0, 0], m = [0, 0, 0, 0], h = 1e-3;
  for (let g = 0, p = 0; g < ng; g++) for (let v = 0; v < nv; v++, p++) {
    for (let r = 0; r < 4; r++) {
      let a = 0, b = 0;
      for (let c = 0; c < 4; c++) {
        const M = e.G[16 * g + 4 * r + c];
        a += M * (e.F[4 * v + c] * (1 - s) + e.X[4 * v + c] * s);
        b += M * (e.N[4 * nv + 4 * v + c] * (1 - s) + e.N[4 * v + c] * s);
      }
      x[r] = a; m[r] = b;
    }
    project(...x, P); project(x[0] + h * m[0], x[1] + h * m[1], x[2] + h * m[2], x[3] + h * m[3], Q).sub(P).normalize();
    pos.setXYZ(p, P.x, P.y, P.z); nor.setXYZ(p, Q.x, Q.y, Q.z);
  }
  pos.needsUpdate = nor.needsUpdate = true;
  // drop triangles near the pole, and turn all triangles the same way as the normals
  const R = pos.array, big = i => Math.hypot(R[3 * i], R[3 * i + 1], R[3 * i + 2]) > 8, A = new THREE.Vector3(), B = new THREE.Vector3();
  const at = (i, o, a = R) => o.set(a[3 * i], a[3 * i + 1], a[3 * i + 2]);
  const c = 6 * ((e.ny >> 1) * (e.nx - 1) + (e.nx >> 1)), [t0, t1, t2] = all.subarray(c, c + 3);
  at(t0, P); at(t1, A).sub(P); at(t2, B).sub(P);
  const flip = A.cross(B).dot(at(t0, Q, nor.array)) < 0, keep = new Uint32Array(all.length); let n = 0;
  for (let i = 0; i < all.length; i += 3) {
    const [a, b, d] = [all[i], all[i + 1], all[i + 2]];
    if (state.open && (big(a) || big(b) || big(d))) continue;
    keep[n++] = a; keep[n++] = flip ? d : b; keep[n++] = flip ? b : d;
  }
  mesh.geometry.setIndex(new THREE.BufferAttribute(keep.subarray(0, n), 1));
  for (const t of tubes) { group.remove(t); t.geometry.dispose(); t.material.dispose(); }
  tubes = [];
  if (state.circles) for (const [o, c] of [[0, 0xffe95c], [2, 0xffffff]]) {
    const pts = [];
    for (let i = 0.5; i < 300; i++) {
      const t = 2 * PI * i / 300, q = [0, 0, 0, 0]; q[o] = Math.cos(t); q[o + 1] = Math.sin(t);
      pts.push(project(...q, new THREE.Vector3()));
    }
    const far = state.open && pts.some(q => q.length() > 5);       // the circle through the pole is a line
    const len = q => q.length(), ok = pts.filter(q => len(q) < 20);
    const near = ok.reduce((a, b) => len(a) < len(b) ? a : b), out = ok.reduce((a, b) => len(a) > len(b) ? a : b);
    const dir = out.clone().sub(near).normalize().multiplyScalar(CLIP * 1.06);
    const curve = far ? new THREE.LineCurve3(near.clone().sub(dir), near.clone().add(dir))
      : new THREE.CatmullRomCurve3(pts, true);
    const t = new THREE.Mesh(new THREE.TubeGeometry(curve, 600, 0.011, 10, !far),
      new THREE.MeshBasicMaterial({ color: c, toneMapped: false }));
    t.frustumCulled = false; tubes.push(t); group.add(t);
  }
  uMax.value = state.open ? CLIP : 1e3;
  material.clippingPlanes = state.cut ? [plane] : [];
}
function paint() {
  const e = entry(), nv = e.ny * e.nx, ng = e.G.length / 16, C = new THREE.Color();
  const col = mesh.geometry.attributes.color, phi = mesh.geometry.attributes.phi;
  for (let g = 0, p = 0; g < ng; g++) for (let v = 0; v < nv; v++, p++) {
    const x = [0, 1, 2, 3].map(r => [0, 1, 2, 3].reduce((s, c) => s + e.G[16 * g + 4 * r + c] * e.X[4 * v + c], 0));
    let val = 1;
    if (state.color === 'torus') {
      C.copy(SHEET[e.torus[g]]).offsetHSL(0.05 * Math.sin(4 * Math.atan2(x[1], x[0])) * Math.min(1, 3 * (x[0] * x[0] + x[1] * x[1])), 0, 0);
    } else if (state.color === 'angle') {        // Hopf angle theta_1 + theta_2: smooth away from both circles
      const a = Math.atan2(x[1] * x[2] + x[0] * x[3], x[0] * x[2] - x[1] * x[3]);
      C.setHSL((a / (2 * PI) + 1) % 1, 1, 0.5);
    } else {
      val = state.color === 'first' ? x[0] : e.next[p] / 32767;
      ramp(0.5 + 0.5 * Math.sign(val) * Math.pow(Math.abs(val), 0.7), C);
    }
    col.setXYZ(p, C.r, C.g, C.b); phi.setX(p, val);
  }
  col.needsUpdate = phi.needsUpdate = true;
}
renderer.localClippingEnabled = true;

function info() {
  const e = entry();
  $('name').textContent = `${e.k} Clifford tori, desingularized`;
  $('kind').textContent = `Genus ${e.genus}, embedded, ${e.kind > 0 ? 'first' : 'second'} surface of the pair`;
  $('lam').textContent = e.lam.toFixed(4);
  $('next').textContent = `Next eigenvalue: ${e.lam5.toFixed(3)}. Computed, not certified.`;
  for (const b of document.querySelectorAll('[data-i]')) b.setAttribute('aria-pressed', +b.dataset.i === state.id);
  for (const b of document.querySelectorAll('[data-c]')) b.setAttribute('aria-pressed', b.dataset.c === state.color);
  for (const n of ['open', 'cut', 'circles', 'spin', 'roll']) $(n).checked = state[n];
  $('morph').checked = state.want < 0.5;
}
$('surfaces').innerHTML = GLUE.map((e, i) => `<button data-i="${i}">${e.k} tori, genus ${e.genus}${e.kind > 0 ? ' A' : ' B'}</button>`).join('');
for (const b of document.querySelectorAll('[data-i]')) b.onclick = () => { state.id = +b.dataset.i; rebuild(); info(); };
for (const b of document.querySelectorAll('[data-c]')) b.onclick = () => { state.color = b.dataset.c; paint(); info(); };
for (const n of ['open', 'cut', 'circles', 'spin', 'roll']) $(n).onchange = ev => { state[n] = ev.target.checked; n === 'open' ? rebuild() : place(); };
$('morph').onchange = ev => { state.want = ev.target.checked ? 0 : 1; };

function size(w = innerWidth, h = innerHeight) {
  renderer.setPixelRatio(window.STILL ? 1 : Math.min(devicePixelRatio, 2));
  renderer.setSize(w, h, false); camera.aspect = w / h;
  camera.fov = w < h ? 58 : 30; camera.updateProjectionMatrix();
}
addEventListener('resize', () => size());
camera.position.set(4.3, 3.4, 6.4); size(); rebuild(); info();
// one tile of a W x H picture: used by numerics/gluing_figures.py
window.shot = o => {
  const { cam = [4.3, 3.4, 6.4], fov = 30, W, H, x, y, tw, th, ...rest } = o, id = state.id, c = state.color;
  Object.assign(state, { s: 1, turn: 0, cut: false, circles: true, open: true, color: 'torus' }, rest);
  renderer.setPixelRatio(1); renderer.setSize(tw, th, false); canvas.style.width = tw + 'px'; canvas.style.height = th + 'px';
  camera.fov = fov; camera.aspect = W / H; camera.position.set(...cam); camera.lookAt(0, 0, 0);
  camera.setViewOffset(W, H, x, y, tw, th); camera.updateProjectionMatrix();
  const key = JSON.stringify(state); if (window.LAST !== key) { rebuild(); window.LAST = key; }
  renderer.render(scene, camera);
};
let last = performance.now();
if (!window.STILL) renderer.setAnimationLoop(t => {
  const dt = Math.min(0.05, (t - last) / 1000); last = t;
  let move = false;
  if (state.s !== state.want) { state.s += Math.sign(state.want - state.s) * Math.min(dt * 0.7, Math.abs(state.want - state.s)); move = true; }
  if (state.roll) { state.turn += dt * 0.25; move = true; }
  if (move) place();
  if (state.spin) group.rotation.y += dt * 0.15;
  controls.update(); renderer.render(scene, camera);
});
