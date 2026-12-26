"""Explorer, 8K figures, animation and 3D models for the report on desingularized Clifford tori.

    cd numerics/gluing_explorer && npm install && npm run bundle && cd ../..
    python3 numerics/gluing_yau.py
    python3 numerics/gluing_figures.py [explorer|renders|charts|animation|models|previews ...]

Renders need Node with Playwright (NODE_PATH) and Chromium.
"""
import base64
import json
import multiprocessing as mp
import subprocess
import sys
import tempfile
from functools import lru_cache
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from gluing_yau import OUT, ROOT, build, fem, oriented, pencil_exact
from PIL import Image
from scipy.interpolate import CubicSpline
from scipy.optimize import brentq, minimize
from scipy.sparse.linalg import eigsh

Image.MAX_IMAGE_PIXELS = None
VIS, MOD, SRC = ROOT / "visuals_gluing", ROOT / "models_gluing", ROOT / "numerics" / "gluing_explorer"
SURF = [(2, 1, 1, 28), (2, 1, -1, 28), (2, 2, 1, 20), (3, 1, 1, 22), (3, 1, -1, 22), (3, 2, 1, 14), (4, 1, 1, 18),
        (5, 1, -1, 14)]
BG, INK, DIM, GRID = "#0b0b1a", "#f3f1ff", "#b3b0cf", "#2b2950"
BLUE, ORANGE, AQUA = "#338ced", "#e76624", "#00a888"
plt.rcParams.update({"figure.facecolor": BG, "axes.facecolor": BG, "savefig.facecolor": BG, "text.color": INK,
                     "axes.labelcolor": INK, "xtick.color": DIM, "ytick.color": DIM, "axes.edgecolor": GRID,
                     "grid.color": GRID, "axes.spines.top": False, "axes.spines.right": False, "font.size": 13,
                     "axes.titlesize": 15, "axes.titlelocation": "left", "legend.frameon": False})


def pole(X):
    """A point of S^3 far from the surface: centre of the projection."""
    P = np.random.default_rng(1).normal(size=(3000, 4))
    P /= np.linalg.norm(P, axis=1)[:, None]
    p = P[np.argmin((X[::7] @ P.T).max(0))]
    r = minimize(lambda q: (X @ (q / np.linalg.norm(q))).max(), p, method="Nelder-Mead")
    return r.x / np.linalg.norm(r.x)


def stereographic(X, p):
    B = np.linalg.svd(p[None])[2][1:]
    return X @ B.T / (1 - X @ p)[:, None]


def pack(job):
    """Data of one surface for the explorer; `refine` > 1 interpolates the mesh for large pictures."""
    (k, l, kind, nx), refine = job
    b64 = lambda a, t="<f4": base64.b64encode(np.ascontiguousarray(a, t).tobytes()).decode()
    t = next(r for r in json.loads((OUT / "gluing.json").read_text())["surfaces"]
             if (r["k"], r["l"], r["kind"]) == (k, l, kind))
    q = build(k, l, kind, nx)
    X, T, idx, G = q.closed()
    K, M, _ = fem(X, T)
    lam, U = eigsh(K.tocsc(), 7, M.tocsc(), sigma=-0.1, v0=np.ones(len(X)))
    u = U[:, np.argsort(lam)[5]]
    ny, n1 = q.shape
    Y, S = np.meshgrid(np.linspace(0, np.pi / 2, ny), np.linspace(0, q.d, n1), indexing="ij")
    c, s, C, D = np.cos(Y).ravel(), np.sin(Y).ravel(), np.cos(S).ravel(), np.sin(S).ravel()
    flat = np.stack([c * C, c * D, s * C, s * D], 1)         # the window on the torus theta_1 = theta_2
    nf = np.stack([s * D, -s * C, -c * D, c * C], 1)
    N = q.normals()
    nf *= np.sign((nf * N).sum())
    w = np.einsum("gij,j->gi", G, flat[(ny // 2) * n1 + n1 // 2])
    torus = np.round((np.arctan2(w[:, 3], w[:, 2]) - np.arctan2(w[:, 1], w[:, 0])) * k / np.pi).astype(int) % k
    p = pole(X)
    r = np.linalg.norm(stereographic(X, p), axis=1).max()
    grid = [np.linspace(0, 1, refine * (n - 1) + 1) for n in (ny, n1)]

    def fine(A):                                             # (vertices of the quad, components)
        A = A.reshape(ny, n1, -1)
        for ax, n in ((0, ny), (1, n1)):
            A = CubicSpline(np.linspace(0, 1, n), A, axis=ax)(grid[ax])
        return A.reshape(-1, A.shape[-1])
    unit = lambda A: A / np.linalg.norm(A, axis=1)[:, None]
    val = fine(u[idx].T).T / np.abs(u).max()
    return dict(k=k, l=l, kind=kind, genus=t["genus"], lam=t["lam"][1], lam5=t["lam"][5], ny=len(grid[0]),
                nx=len(grid[1]), X=b64(unit(fine(q.X))), N=b64(np.vstack([unit(fine(N)), unit(fine(nf))])),
                F=b64(unit(fine(flat))), G=b64(G), torus=torus.tolist(),
                next=b64(np.round(32767 * np.clip(val, -1, 1)), "<i2"), pole=p.tolist(),
                open=[0, 0, np.cos(q.d / 2), np.sin(q.d / 2)], scale=1.75 / r)


def page(refine):
    with mp.Pool(4) as pool:
        data = pool.map(pack, [(s, refine) for s in SURF], chunksize=1)
    html = (SRC / "index.html").read_text().replace("/*DATA*/null", json.dumps(data))
    return html.replace("/*BUNDLE*/", (SRC / "bundle.js").read_text().replace("</script", "<\\/script"))


def explorer():
    (VIS / "explorer.html").write_text(page(1))


@lru_cache
def stills():
    """The same page with finer meshes, for pictures only."""
    f = Path(tempfile.mkdtemp()) / "stills.html"
    f.write_text(page(5))
    return f


SHOT = """
const { chromium } = require('playwright');
(async () => {
  const jobs = JSON.parse(require('fs').readFileSync(process.argv[2]));
  const b = await chromium.launch({ args: ['--use-gl=angle', '--use-angle=swiftshader', '--enable-unsafe-swiftshader'] });
  await Promise.all([0, 1, 2, 3].map(async w => {
    const p = await b.newPage({ viewport: { width: 1920, height: 1440 } });
    await p.addInitScript(() => { window.STILL = true; });
    await p.goto('file://' + process.argv[3]);
    await p.addStyleTag({ content: '.panel{display:none} body{overflow:hidden}' });
    const n = jobs.length;
    for (let i = Math.floor(n * w / 4); i < Math.floor(n * (w + 1) / 4); i++) {
      const o = jobs[i];
      await p.evaluate(o => window.shot(o), o);
      await p.screenshot({ path: `${process.argv[4]}/${i}.png`, clip: { x: 0, y: 0, width: o.tw, height: o.th } });
    }
  }));
  await b.close();
})();
"""


def shots(views, W, H, page_=None, tile=1920):
    """Render each view at W x H pixels, in tiles."""
    page_ = page_ or stills()
    jobs, where = [], []
    for v, o in enumerate(views):
        for y in range(0, H, 1440):
            for x in range(0, W, tile):
                tw, th = min(tile, W - x), min(1440, H - y)
                jobs.append(dict(o, W=W, H=H, x=x, y=y, tw=tw, th=th))
                where.append((v, x, y))
    out = [Image.new("RGB", (W, H)) for _ in views]
    with tempfile.TemporaryDirectory() as d:
        open(f"{d}/s.cjs", "w").write(SHOT)
        open(f"{d}/jobs.json", "w").write(json.dumps(jobs))
        subprocess.run(["node", f"{d}/s.cjs", f"{d}/jobs.json", str(page_), d], check=True)
        for i, (v, x, y) in enumerate(where):
            out[v].paste(Image.open(f"{d}/{i}.png").convert("RGB"), (x, y))
    return out


W8, H8 = 7680, 4320
A, B, C = [4.0, 3.2, 6.0], [-1.9, -2.8, 7.1], [5.7, 3.8, -3.8]


def canvas(title, sub):
    """An 8K figure: 38.4 x 21.6 inches at 200 dpi."""
    fig = plt.figure(figsize=(W8 / 200, H8 / 200))
    fig.text(0.02, 0.962, title, fontsize=58, va="center")
    fig.text(0.02, 0.922, sub, fontsize=31, color=DIM, va="center")
    return fig


def board(items, ncol, title, sub, name):
    """A grid of (view, title, subtitle), 7680 x 4320 pixels."""
    nrow = len(items) // ncol
    w, top, text = W8 // ncol, 430, 210
    h = (H8 - top) // nrow - text
    fig = canvas(title, sub)
    for n, (im, (_, t, st)) in enumerate(zip(shots([i[0] for i in items], w - 60, h), items)):
        x, y = n % ncol * w + 30, H8 - top - (n // ncol + 1) * (h + text)
        a = fig.add_axes([x / W8, y / H8, (w - 60) / W8, h / H8])
        a.imshow(im, interpolation="none")
        a.axis("off")
        fig.text((x + 60) / W8, (y + h + 145) / H8, t, fontsize=36, va="center")
        fig.text((x + 60) / W8, (y + h + 50) / H8, st, fontsize=25, va="center", color=DIM)
    save(fig, name)


def save(fig, name):
    fig.savefig(VIS / name, dpi=200, **(dict(pil_kwargs=dict(quality=88)) if name.endswith("jpg") else {}))
    plt.close(fig)
    assert Image.open(VIS / name).size == (W8, H8)


def surfaces():
    return {(r["k"], r["l"], r["kind"]): r for r in json.loads((OUT / "gluing.json").read_text())["surfaces"]}


def renders():
    T = surfaces()
    lam = lambda i, n: "%.3f" % T[SURF[i][:3]]["lam"][n]
    for name, o in (("01_genus81_8k.jpg", dict(id=7, cam=B, fov=33)), ("02_genus49_8k.jpg", dict(id=6, cam=A, fov=33)),
                    ("03_genus49_angle_8k.jpg", dict(id=5, cam=C, fov=33, color="angle"))):
        shots([o], W8, H8)[0].save(VIS / name, quality=88)
    cols = ((0, 2), (3, 3), (6, 4))
    board([(dict(id=i, s=0, cam=A), f"{k} Clifford tori", "they cross along two great circles; λ₁ = 2 exactly") for i, k in cols]
          + [(dict(id=i, cam=A), f"glued: genus {T[SURF[i][:3]]['genus']}", f"embedded and minimal; λ₁ = {lam(i, 1)} computed")
             for i, k in cols], 3, "From crossing tori to embedded minimal surfaces",
          "Each circle of intersection is replaced by a ring of tunnels. Colours show the torus that each window came from.",
          "04_tori_to_surfaces_8k.jpg")
    order = [0, 1, 2, 3, 4, 5, 6, 7]
    board([(dict(id=i, cam=(A, B, C)[n % 3], color=("torus", "angle")[n % 2]), f"genus {T[SURF[i][:3]]['genus']}",
            f"{SURF[i][0]} tori, λ₁ = {lam(i, 1)}, next {lam(i, 5)}") for n, i in enumerate(order)], 4,
          "Eight embedded minimal surfaces from glued Clifford tori",
          "Stereographic projection from a point of the white circle, clipped by a ball. Computed eigenvalues.",
          "05_gallery_8k.jpg")
    board([(dict(id=i, cam=A, color=c), t, f"genus {T[SURF[i][:3]]['genus']}, eigenvalue {lam(i, n)}")
           for c, t, n in (("first", "First eigenfunction: a coordinate", 1), ("next", "The next eigenfunction", 5))
           for i in (1, 3, 5)], 3, "First and next eigenfunctions",
          "Blue: negative. Magenta: positive. Black lines: zeros. No function vibrates more slowly than the coordinates.",
          "06_eigenfunctions_8k.jpg")


def style(a, xl, yl):
    a.set_xlabel(xl, fontsize=32, labelpad=18)
    a.set_ylabel(yl, fontsize=32, labelpad=18)
    a.tick_params(labelsize=27, length=0, pad=12)
    a.grid(lw=1.5)
    a.set_axisbelow(True)


def charts():
    D = json.loads((OUT / "gluing.json").read_text())
    # force and first eigenvalue
    fig = canvas("Balanced forces are exactly Yau’s equality case",
                 "Half-tori glued along two great circles. Curve: Theorem 1. Dots: 60 random unions with random weights, "
                 "solved numerically.")
    a = fig.add_axes([0.07, 0.11, 0.5, 0.74])
    s = np.linspace(0, 1, 600)
    a.plot(s, 1 + (2 / np.pi * np.arccos(s)) ** 2, color=BLUE, lw=7, zorder=2)
    a.scatter([p["force"] for p in D["pencils"]], [p["numeric"] for p in D["pencils"]], s=420, color=ORANGE,
              edgecolor=BG, lw=3, zorder=3)
    style(a, "size of the total force, |Σ w e^{iφ}| / Σ w", "first eigenvalue λ₁")
    a.set(xlim=(-0.02, 1.02), ylim=(0.95, 2.08))
    a.annotate("force 0: λ₁ = 2, Yau’s value.\nOnly these can be glued\ninto minimal surfaces", (0.004, 2), (0.16, 1.93),
               fontsize=30, va="center", arrowprops=dict(arrowstyle="-", color=DIM, lw=2))
    a.annotate("all sheets on one side:\nλ₁ → 1, the Choi–Wang bound", (0.998, 1.0), (0.55, 1.06), fontsize=30,
               va="center", arrowprops=dict(arrowstyle="-", color=DIM, lw=2))
    for n, (phi, t) in enumerate((([0, 60, 120, 180, 240, 300], "three tori"), ([0, 130, 215], "three half-tori"),
                                  ([-35, 0, 35], "a fan"))):
        phi = np.radians(phi)
        f = np.exp(1j * phi).mean()
        b = fig.add_axes([0.63, 0.6 - 0.265 * n, 0.14, 0.249])
        b.axis("off")
        b.set(xlim=(-1.1, 1.1), ylim=(-1.1, 1.1), aspect="equal")
        for q in phi:
            b.plot([0, np.cos(q)], [0, np.sin(q)], color=BLUE, lw=9, solid_capstyle="round")
        if abs(f) > 1e-9:
            b.annotate("", (f.real, f.imag), (0, 0), arrowprops=dict(arrowstyle="-|>,head_width=0.9,head_length=1.3",
                                                                    color=ORANGE, lw=9), zorder=5)
        b.scatter([0], [0], s=500, color=INK, zorder=6)
        y = 0.6 - 0.265 * n + 0.14
        fig.text(0.79, y, t, fontsize=36, va="center")
        fig.text(0.79, y - 0.042, f"force {abs(f):.3f},  λ₁ = {pencil_exact(phi, np.ones(len(phi))):.3f}", fontsize=29,
                 va="center", color=DIM)
    fig.text(0.63, 0.87, "Cross-section at a circle: sheets (blue) and mean force (orange)", fontsize=29, color=DIM)
    save(fig, "07_force_balance_8k.png")

    # spectra of the closed surfaces
    fig = canvas("Sixteen embedded surfaces, no counterexample",
                 "Computed eigenvalues of the Laplacian. Yau’s conjecture fails only if a dot appears left of 2.")
    a = fig.add_axes([0.13, 0.11, 0.83, 0.76])
    R = sorted(D["surfaces"], key=lambda r: (r["genus"], r["k"], -r["kind"]))[::-1]
    for y, r in enumerate(R):
        a.scatter(r["lam"][1:5], [y] * 4, s=900, color=ORANGE, edgecolor=BG, lw=3, zorder=3)
        a.scatter(r["lam"][5:10], [y] * 5, s=620, color=BLUE, edgecolor=BG, lw=3, zorder=3)
        a.text(2.07, y, f"{r['lam'][1]:.4f}", va="center", fontsize=26)
    a.axvspan(0.95, 2, color="#ff2e88", alpha=0.10, lw=0)
    a.axvline(2, color=INK, lw=2.5)
    a.text(1.475, len(R) - 0.25, "counterexamples would be here", ha="center", fontsize=28, color=DIM)
    a.set(yticks=range(len(R)), xlim=(0.95, 5.6), ylim=(-0.7, len(R) + 0.3))
    a.set_yticklabels([f"genus {r['genus']}, {r['k']} tori, {'A' if r['kind'] > 0 else 'B'}" for r in R])
    style(a, "eigenvalue", "")
    a.legend(handles=[plt.Line2D([], [], ls="", marker="o", ms=26, color=ORANGE, label="first eigenvalue (four times)"),
                      plt.Line2D([], [], ls="", marker="o", ms=22, color=BLUE, label="next five eigenvalues")],
             fontsize=28, loc="lower right", bbox_to_anchor=(1, 0.02))
    save(fig, "08_spectra_8k.png")

    # necks of the doubled Clifford torus
    fig = canvas("How thin the necks of a doubled Clifford torus are",
                 "m × m necks, matched asymptotic model. Balance makes them exponentially thin, yet far thicker than "
                 "the size at which λ₁ would drop below 2.")
    a = fig.add_axes([0.09, 0.11, 0.72, 0.76])
    m = np.array([r["m"] for r in D["necks"]])
    bal, cr = (np.array([r[n] for r in D["necks"]]) for n in ("balanced", "critical"))
    alt = [brentq(lambda t: t * np.log(1 / t) - 1 / q ** 2, 1e-12, 0.2) for q in m]
    for v, c, t in ((alt, AQUA, "τ log(1/τ) = 1/m²\n(not the balance law)"), (bal, BLUE, "force balance\nτ ≈ e^(−m²/4π) / m"),
                    (cr, ORANGE, "λ₁ would drop\nbelow 2 under this")):
        a.semilogy(m, v, "-o", color=c, lw=7, ms=20, mec=BG, mew=3)
        a.text(20.4, v[-1], t, fontsize=30, va="center")
    style(a, "m  (there are m² necks)", "neck radius τ")
    a.set(xlim=(3.6, 20.2), xticks=range(4, 21, 2))
    save(fig, "09_necks_8k.png")


def animation(steps=30, hold=12, width=560):
    """Three crossing tori open up into the surface of genus 25 and close again."""
    s = np.r_[np.zeros(hold), np.arange(1, steps + 1) / (steps + 1), np.ones(hold)]
    s = np.r_[s, s[::-1]]
    s = s * s * (3 - 2 * s)
    az = 0.59 + 2 * np.pi * np.arange(len(s)) / len(s)
    im = shots([dict(id=3, s=float(q), cam=[7.2 * np.sin(t), 3.2, 7.2 * np.cos(t)]) for q, t in zip(s, az)], 1920, 1080,
               VIS / "explorer.html")
    with tempfile.TemporaryDirectory() as d:
        for i, f in enumerate(im):
            f.save(f"{d}/{i:03d}.png")
        run = lambda *a: subprocess.run(["ffmpeg", "-y", "-loglevel", "error", "-framerate", "12", "-i", f"{d}/%03d.png", *a],
                                        check=True)
        run("-c:v", "libx264", "-crf", "18", "-pix_fmt", "yuv420p", str(VIS / "gluing.mp4"))
        run("-vf", f"crop=1500:1080,scale={width}:-1:flags=lanczos,fps=10,split[a][b];[a]palettegen[p];[b][p]paletteuse",
            str(VIS / "gluing.gif"))


def previews(width=1600):
    for f in sorted(VIS.glob("*_8k.*")):
        im = Image.open(f).convert("RGB")
        im.resize((width, width * im.height // im.width), Image.LANCZOS).save(
            VIS / "previews" / (f.stem.replace("_8k", "") + ".jpg"), quality=86)


def model(job):
    """Closed surface in R^3 by stereographic projection: coloured GLB, and an STL solid 100 mm wide."""
    import trimesh
    from trimesh.exchange.gltf import export_glb
    k, l, kind, nx = job
    q = build(k, l, kind, nx)
    X, T, idx, G = q.closed()
    T = oriented(T)
    p = pole(X)
    P = stereographic(X, p)
    P -= (P.max(0) + P.min(0)) / 2
    P *= 100 / np.ptp(P, axis=0).max()
    solid = trimesh.Trimesh(P, T, process=False)
    if solid.volume < 0:
        solid.invert()
    assert solid.is_watertight and solid.is_winding_consistent
    genus = 1 - solid.euler_number // 2
    name = f"genus{genus}_{k}tori_{'A' if kind > 0 else 'B'}"
    solid.export(MOD / f"{name}.stl")
    # colour: angle theta_1 + theta_2
    ang = np.arctan2(X[:, 1] * X[:, 2] + X[:, 0] * X[:, 3], X[:, 0] * X[:, 2] - X[:, 1] * X[:, 3])
    rgb = matplotlib.colors.hsv_to_rgb(np.stack([ang / 2 / np.pi % 1, 0 * ang + 0.95, 0 * ang + 1], 1))
    lin = np.where(rgb < 0.04045, rgb / 12.92, ((rgb + 0.055) / 1.055) ** 2.4)
    m = trimesh.Trimesh(solid.vertices / 50, solid.faces, process=False,
                        vertex_colors=np.c_[np.round(255 * lin), 0 * ang + 255].astype(np.uint8))

    def material(tree):
        tree["materials"] = [dict(doubleSided=True, pbrMetallicRoughness=dict(metallicFactor=0.1, roughnessFactor=0.35))]
        for a in tree["meshes"]:
            for b in a["primitives"]:
                b["material"] = 0
    (MOD / f"{name}.glb").write_bytes(export_glb(m, include_normals=True, tree_postprocessor=material))
    return f"{name}: {len(solid.faces)} triangles, watertight, {solid.volume / 1e3:.0f} cm3"


def models():
    with mp.Pool(4) as pool:
        print(*pool.map(model, [(k, l, e, max(nx // 2, 7)) for k, l, e, nx in SURF], chunksize=1), sep="\n")


if __name__ == "__main__":
    MOD.mkdir(exist_ok=True)
    (VIS / "previews").mkdir(parents=True, exist_ok=True)
    for step in sys.argv[1:] or ["explorer", "charts", "models", "renders", "animation", "previews"]:
        globals()[step]()
