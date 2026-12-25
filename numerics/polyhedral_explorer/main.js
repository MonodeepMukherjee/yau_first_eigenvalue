// Interactive explorer. Build: see numerics/polyhedral_explorer/README.md
import * as THREE from "three";
import { OrbitControls } from "three/examples/jsm/controls/OrbitControls.js";

const $ = (id) => document.getElementById(id);
const GROUPS = { A4: [3, 3, 3], B4: [4, 3, 3], F4: [3, 4, 3] };
const COL = ["#338ced", "#e76624", "#00a888", "#e24d8b"].map((c) => new THREE.Color(c));
const dot = (a, b) => a.reduce((s, x, i) => s + x * b[i], 0);
const norm = (a) => { const l = Math.hypot(...a); return a.map((x) => x / l); };
const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];

const renderer = new THREE.WebGLRenderer({ antialias: true, preserveDrawingBuffer: true });
renderer.setPixelRatio(Math.min(devicePixelRatio, 2));
$("stage").append(renderer.domElement);
const scene = new THREE.Scene();
scene.background = new THREE.Color("#0c0f16");
const camera = new THREE.PerspectiveCamera(38, 1, 0.01, 500);
camera.position.set(4.2, 2.6, 3.4);
const orbit = new OrbitControls(camera, renderer.domElement);
orbit.enableDamping = true;
let group = new THREE.Group();
scene.add(group);

// ---- surfaces in S^3: the vertex shader rotates in R^4 and projects stereographically
const uniforms = { A: { value: 0 }, B: { value: 0 }, fade: { value: 9 } };
const vert = `attribute vec4 q, fn; attribute vec3 col; uniform float A, B; varying vec3 vC, vP, vN;
vec4 rot(vec4 x){ float c = cos(A), s = sin(A);
 x = vec4(c*x.x - s*x.w, x.y, x.z, s*x.x + c*x.w); c = cos(B); s = sin(B);
 return vec4(x.x, c*x.y - s*x.z, s*x.y + c*x.z, x.w); }
void main(){ vec4 x = rot(q), n = rot(fn);        // a face lies on the great sphere <x, fn> = 0
 vec3 p = x.xyz / max(1.0 - x.w, 1e-3); vC = col; vN = normalMatrix * (p * n.w + n.xyz); vec4 m = modelViewMatrix * vec4(p, 1.0);
 vP = m.xyz; gl_Position = projectionMatrix * m; }`;
const frag = `varying vec3 vC, vP, vN; uniform float lit;
void main(){ vec3 n = normalize(vN); vec3 v = normalize(-vP);
 if (dot(n, v) < 0.0) n = -n; vec3 l = normalize(vec3(-0.4, 0.7, 0.8));
 float d = 0.32 + 0.75 * max(dot(n, l), 0.0) + 0.2 * max(dot(n, vec3(0.8, -0.2, 0.5)), 0.0);
 float s = pow(max(dot(n, normalize(l + v)), 0.0), 40.0);
 gl_FragColor = vec4(mix(vC, vC * d + 0.35 * s, lit), 1.0);
 #include <colorspace_fragment>
}`;
const mat = (lit) => new THREE.ShaderMaterial({ vertexShader: vert, fragmentShader: frag,
  side: THREE.DoubleSide, uniforms: { ...uniforms, lit: { value: lit } },
  polygonOffset: lit > 0, polygonOffsetFactor: 1, polygonOffsetUnits: 1 });

function walls([p, q, r]) {
  const m = [p, q, r], G = [0, 1, 2, 3].map((i) => [0, 1, 2, 3].map((j) => i === j ? 1
    : Math.abs(i - j) === 1 ? -Math.cos(Math.PI / m[Math.min(i, j)]) : 0));
  const L = [0, 1, 2, 3].map(() => [0, 0, 0, 0]);
  for (let i = 0; i < 4; i++) for (let j = 0; j <= i; j++) {
    let s = G[i][j]; for (let k = 0; k < j; k++) s -= L[i][k] * L[j][k];
    L[i][j] = i === j ? Math.sqrt(s) : s / L[j][j];
  }
  return L;
}
function solve(M, b) {              // Gauss with pivoting, 4 x 4
  const A = M.map((r, i) => [...r, b[i]]);
  for (let c = 0; c < 4; c++) {
    let p = c; for (let i = c; i < 4; i++) if (Math.abs(A[i][c]) > Math.abs(A[p][c])) p = i;
    [A[c], A[p]] = [A[p], A[c]];
    for (let i = 0; i < 4; i++) if (i !== c) {
      const f = A[i][c] / A[c][c]; for (let j = c; j < 5; j++) A[i][j] -= f * A[c][j];
    }
  }
  return A.map((r, i) => r[4] / r[i]);
}
const mul = (A, B) => A.map((r) => [0, 1, 2, 3].map((j) => r.reduce((s, x, k) => s + x * B[k][j], 0)));
const app = (A, v) => A.map((r) => dot(r, v));

// reflect a hole of the surface to the projection point e_4
function aim(V, poles) {
  let best = poles[0], low = 2;
  for (const p of poles) { const m = Math.max(...V.map((v) => dot(v, p))); if (m < low) [best, low] = [p, m]; }
  const h = best.map((x, i) => x - (i === 3)), l = dot(h, h);
  return l < 1e-12 ? V : V.map((v) => { const t = 2 * dot(v, h) / l; return v.map((x, i) => x - t * h[i]); });
}
function normal4(a, b, c) {         // vector orthogonal to three vectors of R^4
  return [0, 1, 2, 3].map((i) => { const k = [0, 1, 2, 3].filter((j) => j !== i), m = [a, b, c].map((v) => k.map((j) => v[j]));
    return (i % 2 ? -1 : 1) * dot(m[0], cross(m[1], m[2])); });
}
function coxeter(name, split) {
  const N = walls(GROUPS[name]), d = [1, 1, 1, 1], u = norm(solve(N, d));   // equidistant from walls
  const R = N.map((n) => [0, 1, 2, 3].map((i) => [0, 1, 2, 3].map((j) => (i === j) - 2 * n[i] * n[j])));
  const key = (x) => x.map((t) => Math.round(t * 1e5) + 0).join();
  const I = [0, 1, 2, 3].map((i) => [0, 1, 2, 3].map((j) => +(i === j)));
  const el = [I], ix = new Map([[key(u), 0]]), nb = [];
  for (let i = 0; i < el.length; i++) nb.push(R.map((r) => {
    const g = mul(el[i], r), k = key(app(g, u));
    if (!ix.has(k)) { ix.set(k, el.length); el.push(g); }
    return ix.get(k);
  }));
  const V = el.map((g) => app(g, u)), faces = [];
  split[0].forEach((a, i) => split[1].forEach((b, j) => {
    const seen = new Set();
    V.forEach((_, v) => {
      if (seen.has(v)) return;
      const c = []; let w = v, t = a;
      do { c.push(w); seen.add(w); w = nb[w][t]; t = a + b - t; } while (w !== v || t !== a);
      faces.push([c, 2 * i + j]);
    });
  }));
  const E = []; nb.forEach((r, v) => r.forEach((w) => v < w && E.push([v, w])));
  const D = [0, 1, 2, 3].map((i) => norm(solve(N, d.map((_, j) => +(i === j)))));
  return { V: aim(V, D), E, faces };
}
function duoprism(n, m) {
  const V = [], E = [], faces = [], s = Math.SQRT1_2, ix = (i, j) => (i % n) * m + (j % m);
  for (let i = 0; i < n; i++) for (let j = 0; j < m; j++) {
    const a = 2 * Math.PI * (i + .5) / n, b = 2 * Math.PI * (j + .5) / m;
    V.push([s * Math.cos(a), s * Math.sin(a), s * Math.cos(b), s * Math.sin(b)]);
    E.push([ix(i, j), ix(i + 1, j)], [ix(i, j), ix(i, j + 1)]);
    faces.push([[ix(i, j), ix(i + 1, j), ix(i + 1, j + 1), ix(i, j + 1)], (i + j) % 2]);
  }
  return { V: aim(V, [[0, 0, 1, 0]]), E, faces };
}
let zoomed = false;
function show({ V, E, faces }, k) {
  shown = V; const q = [], col = [], fn = [], lq = [], lc = [];
  const mix = (a, b, t) => a.map((x, i) => x + (b[i] - x) * t);
  const put = (x, c) => { q.push(...norm(x)); col.push(c.r, c.g, c.b); fn.push(...N4); };
  let N4; for (const [f, t] of faces) {
    const P = f.map((i) => V[i]), c = V[0].map((_, i) => P.reduce((s, p) => s + p[i], 0) / P.length);
    N4 = norm(normal4(P[0], P[1], P[2]));
    P.forEach((a, i) => {
      const b = P[(i + 1) % P.length];
      const at = (r, j) => mix(c, mix(a, b, r ? j / r : 0), r / k);
      for (let r = 0; r < k; r++) for (let j = 0; j <= r; j++) {
        put(at(r, j), COL[t]); put(at(r + 1, j), COL[t]); put(at(r + 1, j + 1), COL[t]);
        if (j < r) { put(at(r, j), COL[t]); put(at(r + 1, j + 1), COL[t]); put(at(r, j + 1), COL[t]); }
      }
    });
  }
  for (const [a, b] of E) for (let i = 0; i < 10; i++) for (const t of [i / 10, (i + 1) / 10]) {
    lq.push(...norm(mix(V[a], V[b], t))); lc.push(1, .97, .92);
  }
  const geo = (q, c, n) => { const g = new THREE.BufferGeometry();
    g.setAttribute("position", new THREE.Float32BufferAttribute(new Float32Array(q.length / 4 * 3), 3));
    g.setAttribute("q", new THREE.Float32BufferAttribute(q, 4));
    g.setAttribute("fn", new THREE.Float32BufferAttribute(n, 4)); g.setAttribute("col", new THREE.Float32BufferAttribute(c, 3)); return g; };
  const m = new THREE.Mesh(geo(q, col, fn), mat(1)), l = new THREE.LineSegments(geo(lq, lc, new Float32Array(lq.length)), mat(0));
  m.frustumCulled = l.frustumCulled = false;
  reset(); group.add(m, l);
}
function reset() { zoomed = false;
  group.traverse((o) => { o.geometry?.dispose(); o.material?.dispose(); });
  scene.remove(group); group = new THREE.Group(); scene.add(group);
}

// ---- invariant minimal hypersurfaces: profile ODE and polar body
function profile(eps, m1, m2) {
  const f = (y) => { const x = y.slice(0, 3), T = y.slice(3), n = cross(x, T);
    const k = m1 * n[0] / x[0] + m2 * n[1] / x[1]; return [...T, ...x.map((t, i) => -t + k * n[i])]; };
  const k0 = m2 / Math.tan(eps) / (1 + m1), h0 = 1e-3 * eps;
  const acc = [0, Math.sin(eps), Math.cos(eps)].map((t, i) => -t + k0 * [0, Math.cos(eps), -Math.sin(eps)][i]);
  let y = [...norm([h0, Math.sin(eps) + h0 * h0 / 2 * acc[1], Math.cos(eps) + h0 * h0 / 2 * acc[2]]),
    1, h0 * acc[1], h0 * acc[2]];
  const out = []; let len = 0;
  const step = (y, h) => { const a = (u, v, t) => u.map((x, i) => x + t * v[i]);
    const k1 = f(y), k2 = f(a(y, k1, h / 2)), k3 = f(a(y, k2, h / 2)), k4 = f(a(y, k3, h));
    return y.map((x, i) => x + h / 6 * (k1[i] + 2 * k2[i] + 2 * k3[i] + k4[i])); };
  for (let i = 0; i < 20000 && y[2] > 0; i++) {
    out.push(y); const h = Math.min(0.004, 0.04 * Math.min(y[0], y[1])); const z = step(y, h);
    if (z[2] <= 0) { y = step(y, h * y[2] / (y[2] - z[2])); out.push(y); break; }
    y = z; len += h;
  }
  const n = m1 + m2 + 1;
  return out.map((y) => { const x = y.slice(0, 3), T = y.slice(3), nu = cross(x, T);
    const c1 = -nu[0] / x[0], c2 = nu[1] / x[1], w = (c1 ** m1 * c2 ** m2) ** (-1 / n);
    return { x, T, c1, c2, w, nu, a: n * c1 / (c1 + c2) - m2 }; });
}
const DIV = ["#7cc4ff", "#338ced", "#1c4f8f", "#3a3f4a", "#a33c12", "#e76624", "#ffb489"].map((c) => new THREE.Color(c));
const div = (t) => { t = Math.min(Math.max(t, 0), 1) * 6; const i = Math.min(Math.floor(t), 5);
  return DIV[i].clone().lerp(DIV[i + 1], t - i); };
function showBody(eps, m1, m2, kind) {
  let A = profile(eps, m1, m2); const n = m1 + m2 + 1, last = A[A.length - 1];
  const f = A.map((s) => [s.c1 - (m2 * s.c2 - m1 * s.c1), s.c2 + (m2 * s.c2 - m1 * s.c1)]);
  const low = Math.min(...A.map((s, i) => Math.min(f[i][0], f[i][1]) / (s.c1 + s.c2)));
  // heights p3, q3: P' = mu (0, x3, -x2), P - Q = w nu
  let p3 = 0; const S = [];
  A.forEach((s, i) => { if (i) { const g = (j) => A[j].x[1] * A[j].w * m1 * f[j][0] / (n * A[j].x[0] * A[j].c1);
    const ds = Math.hypot(...s.x.map((t, j) => t - A[i - 1].x[j])); p3 -= ds * (g(i) + g(i - 1)) / 2; }
    S.push({ p: s.w * s.nu[1], q: -s.w * s.nu[0], p3, q3: p3 - s.w * s.nu[2], a: s.a }); });
  const mid = (S[S.length - 1].p3 + S[S.length - 1].q3) / 2; S.forEach((s) => { s.p3 -= mid; s.q3 -= mid; });
  const step = Math.max(1, Math.floor(S.length / 160)), H = S.filter((_, i) => i % step === 0 || i === S.length - 1);
  const other = [...H].reverse().map((s) => kind === "exchange"
    ? { p: s.q, q: s.p, p3: -s.q3, q3: -s.p3, a: 1 - s.a } : { ...s, p3: -s.p3, q3: -s.q3 });
  const F = [...H, ...other];
  reset();
  const pos = [], col = [], K = 24, C1 = new THREE.Color("#338ced"), C2 = new THREE.Color("#e76624");
  const G = new THREE.Color("#4a505e"), hue = (t) => t < .5 ? C1.clone().lerp(G, 2 * t) : G.clone().lerp(C2, 2 * t - 1);
  const pt = (s, t, a, b) => [b * s.q * t, a * s.p * (1 - t), s.p3 * (1 - t) + s.q3 * t];
  for (const a of [1, -1]) for (const b of [1, -1]) for (let i = 0; i + 1 < F.length; i++)
    for (let j = 0; j < K; j++) for (const [u, v] of [[0, 0], [1, 0], [1, 1], [0, 0], [1, 1], [0, 1]]) {
      pos.push(...pt(F[i + u], (j + v) / K, a, b)); const c = hue((j + v) / K); col.push(c.r, c.g, c.b); }
  for (const s of [F[0], F[F.length - 1]]) {          // flat ends
    const c = [[0, s.p, s.p3], [s.q, 0, s.q3], [0, -s.p, s.p3], [-s.q, 0, s.q3]];
    for (const t of [[0, 1, 2], [0, 2, 3]]) for (const i of t) { pos.push(...c[i]); const h = i % 2 ? C2 : C1; col.push(h.r, h.g, h.b); }
  }
  const g = new THREE.BufferGeometry();
  g.setAttribute("position", new THREE.Float32BufferAttribute(pos, 3));
  g.setAttribute("color", new THREE.Float32BufferAttribute(col, 3)); g.computeVertexNormals();
  group.add(new THREE.Mesh(g, new THREE.MeshPhysicalMaterial({ vertexColors: true, roughness: .35, clearcoat: .5, side: 2 })));
  const tube = (c, k) => { const v = c.map((x) => new THREE.Vector3(...x));
    group.add(new THREE.Mesh(new THREE.TubeGeometry(new THREE.CatmullRomCurve3(v), 400, .015, 10),
      new THREE.MeshStandardMaterial({ color: k, roughness: .4 }))); };
  for (const s of [1, -1]) { if (Math.abs(F[0].p - F[60].p) > 1e-6) tube(F.map((t) => [0, s * t.p, t.p3]), "#7cc4ff");
    tube(F.map((t) => [s * t.q, 0, t.q3]), "#ffb489"); }
  group.rotation.x = -Math.PI / 2; group.scale.setScalar(1.9); shown = [];
  const miss = kind === "exchange" ? Math.abs(last.x[0] - last.x[1]) : Math.hypot(last.T[0], last.T[1]);
  $("info").innerHTML = `<b>Pinching:</b> lowest margin ${Math.max(low, 0).toExponential(1)} ${low > -1e-6 ? "(κ stays in [−c₂, c₁])" : "(violated)"}<br>` +
    `<b>Closed hypersurface:</b> ${miss < 2e-3 ? "yes. The body is convex and Alexandrov–Fenchel gives λ₁ = " + n
      : "no, closing error " + miss.toFixed(3) + ". Only the half up to the equator is a solution"}`;
}
scene.add(new THREE.HemisphereLight("#dfe9ff", "#3a2a22", 1.6));
for (const [p, c, i] of [[[4, 6, 3], "#fff1e0", 2.4], [[-5, 1, 2], "#bcd6ff", 1.2]]) {
  const l = new THREE.DirectionalLight(c, i); l.position.set(...p); scene.add(l); }

// ---- controls
const CLOSED = { "1,1": [["exotic S³", .19625243, "exchange"], ["S² × S¹", .05867153, "mirror"]],
  "2,1": [["S³ × S¹", .05102545, "mirror"]], "1,2": [["S² × S²", .10407736, "mirror"]],
  "2,2": [["exotic S⁵", .21323062, "exchange"], ["S³ × S²", .06710455, "mirror"]] };
const GENUS = { A4: { a: 6, b: 11 }, B4: { a: 17, b: 41 }, F4: { a: 73, b: 97 } };
let shown = [], phase = 0, kind = "mirror", auto = !matchMedia("(prefers-reduced-motion: reduce)").matches;
function update() {
  const mode = $("mode").value;
  $("c-skew").hidden = mode !== "skew"; $("c-duo").hidden = mode !== "duo";
  $("c-body").hidden = mode !== "body"; $("c-rot").hidden = mode === "body";
  if (mode === "skew") {
    const g = $("group").value, s = $("split").value;
    const d = coxeter(g, s === "a" ? [[0, 1], [2, 3]] : [[0, 3], [1, 2]]);
    show(d, g === "F4" ? 5 : 9);
    $("info").innerHTML = `<b>Genus ${GENUS[g][s]}</b>, ${d.V.length} vertices, ${d.E.length} arcs, ${d.faces.length} faces.<br>First eigenvalue of the net: exactly 1, multiplicity 4.`;
  } else if (mode === "duo") {
    const n = +$("n").value, m = +$("m").value; $("no").value = n; $("mo").value = m;
    show(duoprism(n, m), Math.max(2, Math.round(40 / Math.max(n, m))));
    $("info").innerHTML = `<b>${n} × ${m} grid on the Clifford torus.</b><br>First eigenvalue exactly 1 (proved in Lean for all N, M ≥ 3).`;
  } else {
    const [a, b] = $("sym").value.split(",").map(Number), ec = Math.atan(Math.sqrt(b / (1 + a)));
    const e = ec * +$("eps").value; $("eo").value = (e * 180 / Math.PI).toFixed(2) + "°";
    showBody($("eps").dataset.exact ? +$("eps").dataset.exact : e, a, b, kind);
  }
}
function presets() {
  const [a, b] = $("sym").value.split(",").map(Number), ec = Math.atan(Math.sqrt(b / (1 + a)));
  $("presets").replaceChildren(...CLOSED[$("sym").value].map(([t, e, k]) => { const x = document.createElement("button");
    x.textContent = t; x.onclick = () => { kind = k; $("eps").value = e / ec; $("eps").dataset.exact = e; update(); }; return x; }));
  $("presets").firstChild.click();
}
for (const i of ["group", "split", "n", "m"]) $(i).addEventListener("input", update);
$("mode").addEventListener("input", () => { if ($("mode").value === "body") presets(); update(); });
$("sym").addEventListener("input", presets);
$("eps").addEventListener("input", () => { delete $("eps").dataset.exact; kind = "mirror"; update(); });
$("rot").addEventListener("input", () => { auto = false; $("auto").checked = false; uniforms.A.value = +$("rot").value; });
$("auto").checked = auto; $("auto").addEventListener("input", () => { auto = $("auto").checked; });
function size() { const r = $("stage").getBoundingClientRect(); renderer.setSize(r.width, r.height);
  camera.aspect = r.width / r.height; camera.updateProjectionMatrix(); }
addEventListener("resize", size); size(); update();
let t0 = 0;
renderer.setAnimationLoop((t) => { const dt = Math.min(t - t0, 50) / 1000; t0 = t;
  if (auto) { phase += dt; uniforms.A.value = .45 * Math.sin(phase * .4); uniforms.B.value += dt * .1; $("rot").value = uniforms.A.value; }
  if (shown.length) {                // keep the picture the same size while it turns in R^4
    const c = Math.cos(uniforms.A.value), s = Math.sin(uniforms.A.value);
    const w = Math.max(...shown.map((v) => s * v[0] + c * v[3]));
    const goal = 1.55 / Math.sqrt((1 + w) / Math.max(1 - w, 1e-3));
    group.scale.setScalar(zoomed ? group.scale.x + (goal - group.scale.x) * Math.min(1, 4 * dt) : goal); zoomed = true;
  }
  orbit.update(); renderer.render(scene, camera); });
