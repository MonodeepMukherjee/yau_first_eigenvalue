"""Explorer, renders, figures and 3D models for the report on Lawson's tau_{m,k}.

    cd numerics/lawson_tau_explorer && npm install && npm run bundle && cd ../..
    python3 numerics/lawson_tau.py
    python3 numerics/lawson_tau_figures.py [explorer|charts|models|renders|animation|previews ...]

`renders` and `animation` need Node with Playwright (NODE_PATH) and Chromium.
"""
import io
import json
import subprocess
import sys
import tempfile

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from lawson_tau import OUT, ROOT, bounds, cone, mode, spectrum, weight
from scipy.linalg import eigh
from scipy.optimize import minimize

VIS, MOD = ROOT / "visuals_lawson_tau", ROOT / "models_lawson_tau"
SRC = ROOT / "numerics" / "lawson_tau_explorer"
SURF = [(1, 1), (2, 1), (3, 1), (3, 2), (4, 1), (4, 3), (5, 2), (5, 3), (7, 4)]
MORE = [(5, 1), (7, 3), (9, 7)]                        # further surfaces in the explorer
BG, INK, DIM, GRID = "#0b0b1a", "#f3f1ff", "#b3b0cf", "#2b2950"
BLUE, ORANGE, AQUA = "#338ced", "#e76624", "#00a888"   # first three slots, dark surface
plt.rcParams.update({"figure.facecolor": BG, "axes.facecolor": BG, "savefig.facecolor": BG,
                     "text.color": INK, "axes.labelcolor": INK, "xtick.color": DIM, "ytick.color": DIM,
                     "axes.edgecolor": GRID, "grid.color": GRID, "axes.spines.top": False,
                     "axes.spines.right": False, "font.size": 12, "axes.titlesize": 13,
                     "axes.titlelocation": "left", "legend.frameon": False})


def tau(m, k, x, y):
    return np.stack([np.cos(m * x) * np.cos(y), np.sin(m * x) * np.cos(y),
                     np.cos(k * x) * np.sin(y), np.sin(k * x) * np.sin(y)], -1)


def pole(m, k):
    """A point of S^3 far from the surface: the centre of a large empty ball."""
    x, y = np.meshgrid(np.linspace(0, np.pi, 160), np.linspace(0, 2 * np.pi, 160))
    X = tau(m, k, x, y).reshape(-1, 4)
    P = np.random.default_rng(1).normal(size=(3000, 4))
    P /= np.linalg.norm(P, axis=1)[:, None]
    p = P[np.argmin(np.concatenate([(X @ Q.T).max(0) for Q in np.split(P, 10)]))]
    r = minimize(lambda q: (X @ (q / np.linalg.norm(q))).max(), p, method="Nelder-Mead")
    return r.x / np.linalg.norm(r.x)


def rows():
    return json.loads((OUT / "lawson_tau.json").read_text())["rows"]


def explorer():
    y = 2 * np.pi * np.arange(256) / 256
    table = {(r["m"], r["k"]): r for r in rows()}
    out = []
    for m, k in SURF + MORE:
        r = table[m, k]
        _, j, i = spectrum(m, k)[1]
        _, u = mode(m, k, j, i)
        b = np.sqrt(m * m - k * k)
        out.append(dict(m=m, k=k, kind=r["kind"], lambda1=r["lambda1"], lower=r["lower"], upper=r["upper"],
                        index_of_2=r["index_of_2"], first=dict(j=j, u=u(y).round(5).tolist()),
                        f=np.arcsinh(b / k * np.cos(y)).round(5).tolist(),
                        g=np.arcsin(b / m * np.sin(y)).round(5).tolist(),
                        pole=pole(m, k).round(6).tolist()))
    html = (SRC / "index.html").read_text()
    html = html.replace("/*DATA*/null", json.dumps(dict(surfaces=out)))
    js = (SRC / "bundle.js").read_text().replace("</script", "<\\/script")
    (VIS / "explorer.html").write_text(html.replace("/*BUNDLE*/", js))


SHOT = """
const { chromium } = require('playwright');
(async () => {
  const jobs = JSON.parse(require('fs').readFileSync(process.argv[2]));
  const b = await chromium.launch({ args: ['--use-gl=angle', '--use-angle=swiftshader',
    '--enable-unsafe-swiftshader'] });
  await Promise.all([0, 1, 2].map(async w => {
    const p = await b.newPage({ viewport: { width: 700, height: 700 }, deviceScaleFactor: +process.argv[5] });
    await p.addInitScript(() => { window.STILL = true; });
    await p.goto('file://' + process.argv[3]);
    for (let i = w; i < jobs.length; i += 3) {
      await p.evaluate(o => window.shot(o), jobs[i]);
      await p.screenshot({ path: `${process.argv[4]}/${i}.png` });
    }
  }));
  await b.close();
})();
"""


def shots(jobs, scale=2):
    with tempfile.TemporaryDirectory() as d:
        open(f"{d}/s.cjs", "w").write(SHOT)
        open(f"{d}/jobs.json", "w").write(json.dumps(jobs))
        subprocess.run(["node", f"{d}/s.cjs", f"{d}/jobs.json", str(VIS / "explorer.html"), d, str(scale)],
                       check=True)
        return [plt.imread(io.BytesIO(open(f"{d}/{i}.png", "rb").read())) for i in range(len(jobs))]


def crop(images, pad=12):
    """Cut the common empty border."""
    bg = np.array(matplotlib.colors.to_rgb(BG))
    used = np.any([np.abs(i[..., :3] - bg).max(-1) > 0.05 for i in images], axis=0)
    r, c = np.flatnonzero(used.any(1)), np.flatnonzero(used.any(0))
    box = [slice(max(q[0] - pad, 0), q[-1] + pad) for q in (r, c)]
    return [i[box[0], box[1]] for i in images]


def board(items, ncol, title, sub, width=15, extra=0.0):
    """A grid of (image, title, subtitle) with the text above each image; sizes in inches."""
    gap, strip, top = 0.18, 0.74, 1.0
    w = (width - gap * (ncol + 1)) / ncol
    h = w * items[0][0].shape[0] / items[0][0].shape[1]
    nrow = -(-len(items) // ncol)
    H = top + nrow * (h + strip) + gap + extra
    fig = plt.figure(figsize=(width, H))
    fig.text(gap / width, 1 - 0.36 / H, title, fontsize=22, va="center")
    fig.text(gap / width, 1 - 0.76 / H, sub, fontsize=13, color=DIM, va="center")
    for n, (im, t, st) in enumerate(items):
        x, y = gap + n % ncol * (w + gap), H - top - (n // ncol + 1) * (h + strip)
        a = fig.add_axes([x / width, y / H, w / width, h / H])
        a.imshow(im, interpolation="lanczos")
        a.axis("off")
        fig.text((x + 0.06) / width, (y + h + 0.42) / H, t, fontsize=18, va="center")
        fig.text((x + 0.06) / width, (y + h + 0.13) / H, st, fontsize=12, va="center", color=DIM)
    return fig


def head(fig, title, sub, x, y, dy):
    fig.text(x, y, title, fontsize=21, va="center")
    fig.text(x, y - dy, sub, fontsize=12.5, color=DIM, va="center")


def jpg(fig, name):
    fig.savefig(VIS / name, dpi=200, pil_kwargs=dict(quality=90))
    plt.close(fig)


RING = dict(proj="ring", ribbons=False, curves=True, color="first", az=0.6, el=0.75, d=5.9, up=0.0)
BALL = dict(proj="ball", ribbons=True, curves=True, color="x", el=0.5, d=6.2, up=0.0)


def renders():
    table = {(r["m"], r["k"]): r for r in rows()}
    tori = [(3, 1), (5, 1), (7, 3)]
    ball = [(2, 1, 1.1, 0.1), (3, 2, 3.8, 0.2), (5, 3, 2.6, 0.2), (7, 4, 5.6, 0.2)]
    im = shots([dict(RING, m=m, k=k) for m, k in SURF]
               + [dict(RING, m=m, k=k, s=c) for c in (0, 1) for m, k in tori]
               + [dict(BALL, m=m, k=k, az=az, trim=trim) for m, k, az, trim in ball]
               + [dict(RING, m=4, k=1, color="f"), dict(RING, m=3, k=2, color="g")])
    text = []
    for m, k in SURF:
        r = table[m, k]
        text.append((rf"$\tau_{{{m},{k}}}$     $\lambda_1$ = {r['lambda1']:.4f}",
                     "Clifford torus: a single band, embedded" if m == 1 else
                     f"{'Torus' if r['kind'] == 'torus' else 'Klein bottle'}: {m} sheets cross on the yellow circle"))
    jpg(board([(i, *t) for i, t in zip(crop(im[:9]), text)], 3,
              "Only the embedded surface has λ₁ = 2; all the others stay below 1",
              "Lawson's surfaces in S³, cut open along a great circle (white edges). "
              "Colour: first eigenfunction, blue < 0 < magenta, zero set black."), "t1_gallery.jpg")
    text = [(rf"$\tau_{{{m},{k}}}$ in the round sphere", f"immersed: {m} sheets cross on the yellow circle")
            for m, k in tori] + [(rf"$T_{{{m},{k}}}$ in the branched cover",
                                  f"embedded; the cover has cone angles {2 * m}π and {2 * k}π") for m, k in tori]
    jpg(board([(i, *t) for i, t in zip(crop(im[9:15]), text)], 3,
              "The same torus twice: crossing sheets, or cone angles larger than 2π",
              "Both rows have the same metric and the same λ₁ < 1. "
              "Colour: first eigenfunction, a slow wave along the core circle of length 2πm."), "t2_unrolled.jpg")
    text = [(rf"$\tau_{{{m},{k}}}$", f"winds {m} times around the yellow great circle"
             + (f", {k} around the green one" if k > 1 else "")) for m, k, *_ in ball]
    jpg(board([(i, *t) for i, t in zip(crop(im[15:19]), text)], 2,
              "The whole sphere in a ball: every ribbon follows great circles",
              "Distance from the centre is geodesic distance; the outer shell is cut away. Colour: the angle x.",
              width=13), "t3_inside_the_sphere.jpg")
    solutions(crop(im[19:]))


def solutions(im):
    fig = board([(im[0], "$-\\Delta f = \\tanh f$", "f = arsinh(ρ cos y) on $\\tau_{4,1}$, largest on the yellow circle"),
                 (im[1], "$-\\Delta g = \\tan g$", "g = arcsin(κ sin y) on $\\tau_{3,2}$, zero on the yellow circle")], 2,
                "Two exact solutions give the lower bounds",
                "Barta's inequality with a positive function on a nodal domain. "
                "F = arcosh(m/k), ρ = √(m²−k²)/k, κ = √(m²−k²)/m.", width=14, extra=4.3)
    H = fig.get_figheight()
    s = np.linspace(-np.pi / 2, np.pi / 2, 400)[1:-1]
    f = np.arcsinh(np.sqrt(15) * np.cos(s))
    g = np.arcsin(np.sqrt(5) / 3 * np.cos(s))
    neck = bounds(4, 1)["neck"]
    for x, t, y, c, low, lab, title, name, ticks in (
            (0.9, s, np.tanh(f) / f, BLUE, neck, f"minimum tanh F / F = {neck:.3f}",
             "Eigenvalues on {cos y > 0} are ≥ tanh F / F", "−Δf / f", ["−π/2", "0", "π/2"]),
            (7.9, s + np.pi / 2, np.tan(g) / g, ORANGE, 1, "minimum 1",
             "Eigenvalues on {sin y > 0} are ≥ 1", "−Δg / g", ["0", "π/2", "π"])):
        a = fig.add_axes([x / 14, 0.75 / H, 5.85 / 14, 2.95 / H])
        a.plot(t, y, color=c, lw=2.5)
        a.axhline(low, color=DIM, lw=1.2, ls="--")
        span = y.max() - low
        a.text(t.mean(), low - 0.05 * span, lab, ha="center", va="top", color=INK)
        a.set(ylim=(low - 0.22 * span, y.max() + 0.08 * span), xlabel="y", ylabel=name, title=title)
        a.set_xticks([t[0], t.mean(), t[-1]], ticks)
        a.grid(True, lw=0.6)
        a.set_axisbelow(True)
    jpg(fig, "t4_exact_solutions.jpg")


def animation(m=3, k=1, steps=32, hold=9, width=480, strip=58):
    """tau_{m,k} unrolls to the embedded torus T_{m,k}: a looping GIF. In between, the surface is cut along
    one great circle and lies isometrically in the sphere with cone angles 2 pi m / M, 2 pi k / K."""
    from matplotlib.font_manager import FontProperties, findfont
    from PIL import Image, ImageDraw, ImageFont
    t = np.r_[np.zeros(hold), np.arange(1, steps + 1) / (steps + 1), np.ones(hold)]
    s = t * t * (3 - 2 * t)
    az = 0.6 + 0.9 * np.arange(len(t)) / len(t)
    im = crop(shots([dict(RING, m=m, k=k, s=float(q), az=float(a)) for q, a in zip(s, az)], 1), 6)
    font = [ImageFont.truetype(findfont(FontProperties()), n) for n in (19, 14)]
    lam = next(r["lambda1"] for r in rows() if (r["m"], r["k"]) == (m, k))
    frames = []
    for i, q in zip(im, s):
        i = Image.fromarray((i[..., :3] * 255).astype(np.uint8))
        i = i.resize((width, round(width * i.height / i.width)), Image.LANCZOS)
        f = Image.new("RGB", (width, strip + i.height), BG)
        f.paste(i, (0, strip))
        a = {0: f"τ({m},{k}) in the round sphere: {m} sheets cross", 1: f"T({m},{k}) in the branched cover: embedded"}
        d = ImageDraw.Draw(f)
        d.text((14, 8), a.get(q, "unrolling, cut along one great circle"), font=font[0], fill=INK)
        d.text((14, 33), f"cone angle {2 * m / (m + (1 - m) * q):.1f}π,  λ₁ = {lam:.4f} throughout", font=font[1], fill=DIM)
        frames.append(f.quantize(255, method=Image.Quantize.MEDIANCUT, dither=Image.Dither.FLOYDSTEINBERG))
    frames[0].save(VIS / "unroll.gif", save_all=True, append_images=frames[1:], duration=80, loop=0, optimize=True)


def previews(width=1640):
    """Small copies for the README."""
    from PIL import Image
    (VIS / "preview").mkdir(exist_ok=True)
    for name in ("t1_gallery.jpg", "t3_inside_the_sphere.jpg", "t6_cone_angle_threshold.png"):
        im = Image.open(VIS / name).convert("RGB")
        im.resize((width, round(width * im.height / im.width)), Image.LANCZOS).save(
            (VIS / "preview" / name).with_suffix(".jpg"), quality=86)


def ladder(top=3.1):
    """Spectra of the immersed tori, split by the rotation of order m."""
    P = [(1, 1), (3, 1), (5, 1), (5, 3), (7, 1), (7, 3), (7, 5), (9, 1), (9, 5), (9, 7)]
    fig, a = plt.subplots(figsize=(13, 7.4))
    fig.subplots_adjust(0.055, 0.085, 0.985, 0.8)
    a.axhspan(0.012, 2, color="#1b1838", lw=0)
    a.axhline(2, color=INK, lw=1.2, ls="--")
    for n, (m, k) in enumerate(P):
        ev = {(round(v, 6), j % m == 0) for v, j, _ in spectrum(m, k, top)}
        for v, sym in sorted(ev, key=lambda q: q[1]):
            a.plot([n - 0.33, n + 0.33], [v, v], color=BLUE if sym else ORANGE, lw=4 if sym else 1.7,
                   solid_capstyle="butt", zorder=4 if sym else 3)
    for c, w, lab in ((BLUE, 4, "invariant under the rotation of order m: proved λ = 0 or λ ≥ 2"), (ORANGE, 1.7, "all others")):
        a.plot([], [], color=c, lw=w, label=lab)
    a.set_xticks(range(len(P)), [rf"$\tau_{{{m},{k}}}$" for m, k in P], fontsize=14)
    a.set(ylim=(-0.06, top), xlim=(-0.6, len(P) - 0.4), ylabel="eigenvalue λ")
    a.text(-0.55, 2.03, "Yau's value 2", color=INK, va="bottom")
    a.tick_params(axis="x", length=0)
    a.grid(True, axis="y", lw=0.6)
    a.set_axisbelow(True)
    a.legend(loc="lower left", bbox_to_anchor=(0, 1.0), ncol=2)
    head(fig, "The eigenvalues that fall below 2 all break the rotational symmetry",
         "Spectra of the Clifford torus and of nine immersed tori. Divided by the rotation of order m about the yellow "
         "circle, every one of them has λ₁ = 2.", x=0.02, y=0.955, dy=0.05)
    fig.savefig(VIS / "t8_symmetric_spectrum.png", dpi=170)
    plt.close(fig)


def mu_ratio(t):
    """Lowest eigenvalue on {cos y > 0} for the metric with m / k = t (sector j = 0)."""
    n = np.arange(1, 2 * max(40, int(6 * t)), 2)
    y = 2 * np.pi * np.arange(16 * len(n)) / (16 * len(n))
    w = weight(t, 1, y)
    B, D = np.cos(np.outer(n, y)), -n[:, None] * np.sin(np.outer(n, y))
    return eigh((D * w) @ D.T, (B * w) @ B.T, eigvals_only=True, subset_by_index=[0, 0])[0]


def charts():
    first_eigenvalue()
    ladder()
    neck()
    cone_map()


def first_eigenvalue():
    R = rows()
    imm = [r for r in R if r["m"] > 1]
    fig, ax = plt.subplots(1, 2, figsize=(16, 7.4))
    fig.subplots_adjust(0.055, 0.095, 0.985, 0.83, 0.15)
    a = ax[0]
    a.axhspan(1, 2, color="#1b1838", lw=0)
    a.text(24.4, 1.42, "no surface of the family here", ha="right", va="center", color=DIM)
    for kind, c, lab in (("torus", BLUE, "tori"), ("klein", ORANGE, "Klein bottles")):
        r = [r for r in imm if r["kind"] == kind]
        a.scatter([q["m"] for q in r], [q["lambda1"] for q in r], s=46, color=c, ec=BG, lw=0.8, label=lab, zorder=3)
    a.scatter([1], [2], s=150, marker="*", color=INK, zorder=4)
    a.annotate("Clifford torus, embedded: λ₁ = 2", (1, 2), xytext=(1.8, 2.12), color=INK, va="center")
    ms = np.linspace(2.05, 24.5, 200)
    a.plot(ms, 4 / ms**2, color=INK, lw=1.4, ls="--")
    a.text(17, 4 / 17**2 * 0.72, "4 / m²", color=INK, va="top")
    a.set(yscale="log", ylim=(0.005, 2.7), xlabel="m = number of sheets along the yellow circle",
          ylabel="λ₁", title=f"First eigenvalue of all {len(R)} surfaces with m ≤ 24")
    a.set_yticks([0.01, 0.1, 1, 2], ["0.01", "0.1", "1", "2"])
    a.minorticks_off()
    a.legend(loc="lower left")
    a = ax[1]
    big = [r for r in imm if r["m"] >= 7]
    for key, c, lab in (("lambda1", ORANGE, "computed λ₁ / c"), ("lower", BLUE, "proved lower bound / c")):
        a.scatter([r["m"] for r in big], [r[key] / r["upper_e2"] for r in big], s=30, color=c, ec=BG, lw=0.5,
                  label=lab, zorder=3)
    a.axhline(1, color=INK, lw=1.4)
    a.text(24.4, 1.008, "proved upper bound c = 4K / (m²E)", ha="right", va="bottom", color=INK)
    a.set(ylim=(0.5, 1.05), xlabel="m", ylabel="ratio to c", title="The two bounds close in on λ₁ as m grows (m ≥ 7)")
    a.legend(loc="lower right")
    for a in ax:
        a.set_xlim(0, 25)
        a.grid(True, lw=0.6)
        a.set_axisbelow(True)
    head(fig, "λ₁ is 2 for the embedded surface and below 1 for every other one",
         "Lawson's surfaces with gcd(m, k) = 1, m ≥ k ≥ 1. One point per surface.", x=0.055, y=0.955, dy=0.052)
    fig.savefig(VIS / "t5_first_eigenvalue.png", dpi=170)
    plt.close(fig)


def cone_map(n=44):
    """lambda_1 of T_{a,b} as a function of the two cone angles."""
    from concurrent.futures import ProcessPoolExecutor
    from matplotlib.colors import LinearSegmentedColormap, TwoSlopeNorm
    s = np.geomspace(1 / 8, 8, 2 * n + 1)                # symmetric about 1
    pairs = [(a, b) for i, a in enumerate(s) for b in s[:i + 1]]
    with ProcessPoolExecutor() as ex:
        v = [q[0] for q in ex.map(cone, *zip(*pairs), chunksize=32)]
    L = np.zeros((len(s), len(s)))
    for (a, b), q in zip(pairs, v):
        i, j = np.searchsorted(s, a), np.searchsorted(s, b)
        L[i, j] = L[j, i] = q
    cmap = LinearSegmentedColormap.from_list("cone", [
        "#ffd84a", "#ff8a1f", "#e8352e", "#7a2a55", "#383551", "#1f5fae", "#1f9ff5", "#4fe0ff", "#d6fbff"])
    fig, a = plt.subplots(figsize=(11.6, 10.4))
    fig.subplots_adjust(0.085, 0.075, 0.945, 0.875)
    im = a.pcolormesh(s, s, L, cmap=cmap, norm=TwoSlopeNorm(2, 0, 4), shading="gouraud", rasterized=True)
    dark = "#14122b"
    for level, at, c in ((0.1, (6.2, 6.2), dark), (0.25, (7.4, 0.5), dark), (0.5, (3.6, 0.2), dark), (1, (1.75, 0.2), INK),
                         (1.5, (1.27, 0.2), INK), (3, (0.735, 0.2), INK), (3.5, (0.68, 0.3), dark)):
        a.clabel(a.contour(s, s, L, [level], colors=c, linewidths=0.9, alpha=0.7), fmt="%g", fontsize=11,
                 manual=[at], colors=c)
    a.plot([1 / 8, 1, 1], [1, 1, 1 / 8], color=INK, lw=3)
    a.text(0.143, 0.147, "λ₁ ≥ 2\nboth cone angles ≤ 2π,\ncurvature ≥ 1", fontsize=16, va="bottom", color=dark)
    a.text(0.16, 1.05, "λ₁ = 2 on this edge", fontsize=12, va="bottom")
    a.text(0.143, 5.0, "λ₁ < 2\na cone angle > 2π", fontsize=16, va="center", color=dark)
    for m, k in ((3, 1), (5, 1), (7, 1), (5, 3), (7, 3), (7, 5)):
        for p, q in ((m, k), (k, m)):
            a.plot(p, q, "o", ms=8, color=INK, mec=BG, mew=1.5)
        a.annotate(rf"$\tau_{{{m},{k}}}$", (m, k), xytext=(0, -9), textcoords="offset points", fontsize=14,
                   ha="center", va="top", color=dark)
    a.plot(1, 1, "*", ms=24, color=INK, mec=BG, mew=1.5)
    a.annotate("Clifford torus", (1, 1), xytext=(14, 14), textcoords="offset points", fontsize=14)
    t = [1 / 8, 1 / 4, 1 / 2, 1, 2, 4, 8]
    a.set(xscale="log", yscale="log", xlabel="cone angle α / 2π", ylabel="cone angle β / 2π")
    a.set_xticks(t, ["1/8", "1/4", "1/2", "1", "2", "4", "8"])
    a.set_yticks(t, ["1/8", "1/4", "1/2", "1", "2", "4", "8"])
    a.minorticks_off()
    cb = fig.colorbar(im, ax=a, pad=0.02, fraction=0.045, ticks=[0, 1, 2, 3, 4])
    cb.outline.set_visible(False)
    cb.set_label("λ₁")
    head(fig, "Yau's bound λ₁ ≥ 2 holds exactly up to cone angle 2π",
         "First eigenvalue of the embedded minimal torus T(α, β) in the sphere with cone angles 2πα, 2πβ. "
         "Dots: Lawson's tori, unrolled.", x=0.03, y=0.962, dy=0.036)
    fig.savefig(VIS / "t6_cone_angle_threshold.png", dpi=170)
    plt.close(fig)


def neck():
    fig, a = plt.subplots(figsize=(11, 6.8))
    fig.subplots_adjust(0.07, 0.1, 0.98, 0.83)
    t = np.geomspace(1.02, 60, 60)
    F = np.arccosh(t)
    mu = np.array([mu_ratio(s) for s in t])
    assert (np.tanh(F) / F < mu).all() and (mu < 1).all()
    a.fill_between(t, np.tanh(F) / F, 1, color="#1b1838", lw=0)
    a.plot(t, mu, color=ORANGE, lw=2.6, label="computed neck eigenvalue μ")
    a.plot(t, np.tanh(F) / F, color=BLUE, lw=2.2, label="proved lower bound tanh F / F, cosh F = m/k")
    a.plot(t[t > 2.5], 1 / np.log(2 * t[t > 2.5]), color=AQUA, lw=2, ls="--", label="1 / log(2m/k)")
    a.axhline(1, color=DIM, lw=1.2)
    a.text(60, 1.012, "proved upper bound 1", ha="right", color=DIM)
    a.set(xscale="log", ylim=(0, 1.1), xlim=(1, 62), xlabel="m / k", ylabel="μ")
    a.set_xticks([1, 2, 5, 10, 20, 50], ["1", "2", "5", "10", "20", "50"])
    a.minorticks_off()
    a.grid(True, lw=0.6)
    a.set_axisbelow(True)
    a.legend(loc="lower left")
    head(fig, "The two halves of a surface decouple only logarithmically",
         "μ: lowest rotation invariant eigenvalue on the half {cos y > 0}, zero on the edge.", x=0.03, y=0.952, dy=0.056)
    fig.savefig(VIS / "t7_neck_eigenvalue.png", dpi=170)
    plt.close(fig)


RADIUS, TUBE = 1.0, 0.58                                # the ring of the explorer


def ring_point(th, t, a):
    """Point of the ring at angle th, with polar coordinates (t, a) in the cross-section."""
    d = RADIUS + t * np.cos(a)
    return np.stack(np.broadcast_arrays(d * np.cos(th), t * np.sin(a), d * np.sin(th)), -1)


def quads(nu, nv, off=0):
    """Two triangles for each cell of an nu x nv vertex grid."""
    a = off + (np.arange(nu - 1)[:, None] * nv + np.arange(nv - 1)).ravel()
    return np.r_[np.c_[a, a + nv, a + 1], np.c_[a + nv, a + nv + 1, a + 1]]


def clip(V, T, A, r):
    """The part of a mesh with vertex attributes A inside the ball of radius r."""
    g = np.linalg.norm(V, axis=1) - r
    n = (g[T] < 0).sum(1)
    out, new, W = [T[n == 3]], len(V), np.c_[V, A]
    for count in (1, 2):                                # one vertex inside, one vertex outside
        Q = T[n == count]
        lone = ((g[Q] < 0) == (count == 1)).argmax(1)
        a, b, c = (Q[np.arange(len(Q)), (lone + i) % 3] for i in range(3))
        cut = [W[a] + (g[a] / (g[a] - g[q]))[:, None] * (W[q] - W[a]) for q in (b, c)]
        ab, ac = new + np.arange(len(Q)), new + len(Q) + np.arange(len(Q))
        W, new = np.concatenate([W, *cut]), new + 2 * len(Q)
        g = np.r_[g, np.zeros(2 * len(Q))]
        out += [np.c_[a, ab, ac]] if count == 1 else [np.c_[ab, b, c], np.c_[ab, c, ac]]
    return W[:, :3], np.concatenate(out), W[:, 3:]


def model(m, k, proj):
    """The surface coloured by its first eigenfunction, with its special curves, as a scene.
    'ball' consists of ribbons along great circles, without the outer shell."""
    import trimesh
    from matplotlib.colors import LinearSegmentedColormap
    cmap = LinearSegmentedColormap.from_list(
        "d", ["#1238ff", "#00a5ff", "#36e3e0", "#f4f1ea", "#ffb52e", "#ff4d4d", "#e0119d"])
    ny, cuts = (18, 1) if proj == "ring" else (73, max(6 * m, 12))
    ribbon = np.linspace(0, np.pi, 280) if proj == "ring" else np.linspace(0, 0.56, 4) * np.pi / cuts
    _, j, i = spectrum(m, k)[1]
    u = mode(m, k, j, i)[1]
    p = pole(m, k)
    Q = np.linalg.qr(np.c_[p, np.eye(4)[:, :3]] + 1e-9)[0]

    def place(x, y, half):
        if proj == "ring":
            return ring_point(m * x + np.pi * half, (np.pi - y if half else y) / (np.pi / 2) * TUBE, k * x)
        X = tau(m, k, x, y)
        h, Y = np.clip(X @ p, -1, 1), X @ Q[:, 1:]
        return Y * ((np.pi - np.arccos(h)) / np.linalg.norm(Y, axis=-1).clip(1e-9))[..., None]

    V, T, C, n = [], [], [], 0
    for half in (0, 1):
        y = np.linspace(-np.pi / 2, np.pi / 2, ny)[None] + np.pi * half
        uy = u(y.ravel())[None]
        for c in range(cuts):
            x = ribbon[:, None] + c * np.pi / cuts
            phi = uy * np.cos(j * x)
            T.append(quads(len(x), ny, n))
            V.append(place(x, y, half).reshape(-1, 3))
            C.append((cmap(0.5 + 0.5 * np.sign(phi) * abs(phi) ** 0.75) * 255).astype(np.uint8).reshape(-1, 4))
            n += phi.size
    V, T, C = np.concatenate(V), np.concatenate(T), np.concatenate(C)
    if proj == "ball":
        V, T, C = clip(V, T, C, 0.82 * np.pi)
    surface = trimesh.Trimesh(V, T, vertex_colors=C.astype(np.uint8), process=False)
    surface.remove_unreferenced_vertices()
    scene = trimesh.Scene(surface)

    def tube(curve, color, rad):
        c = curve(np.linspace(0, 1, 361))
        t = np.gradient(c, axis=0)
        t[0] = t[-1] = c[1] - c[-2]
        n = np.cross(t, [0.31, 0.95, 0.05])
        n /= np.linalg.norm(n, axis=1)[:, None]
        b = np.cross(t, n)
        b /= np.linalg.norm(b, axis=1)[:, None]
        a = np.linspace(0, 2 * np.pi, 9)
        P = c[:, None] + rad * (np.cos(a)[None, :, None] * n[:, None] + np.sin(a)[None, :, None] * b[:, None])
        scene.add_geometry(trimesh.Trimesh(P.reshape(-1, 3), quads(len(c), 9), process=False,
                                           vertex_colors=np.tile(np.uint8(color + [255]), (P[..., 0].size, 1))))
    tube(lambda s: place(2 * np.pi * s / m, 0 * s, 0), [255, 224, 46], 0.014 if proj == "ring" else 0.03)
    if proj == "ring":
        for half in range(1 + (m % 2 == 0)):
            for y in (-np.pi / 2, np.pi / 2):
                tube(lambda s: place(2 * np.pi * s, 0 * s + y + np.pi * half, half), [255, 255, 255], 0.01)
    elif k > 1:
        tube(lambda s: place(2 * np.pi * s / k, 0 * s + np.pi / 2, 0), [61, 255, 168], 0.03)
    return scene


def print_solid(m, k, thick=0.0625, scale=32.0, n=200):
    """The ring as one printable solid, 101 mm wide with 2 mm walls. Every cross-section is a star with 2m
    arms; it turns by k/m of a full turn on the way around, which maps the star to itself."""
    import trimesh
    h, arm = thick / 2, []
    base = h / np.sin(np.pi / (2 * m))
    for i in range(2 * m):
        a = i * np.pi / m
        rot = np.array([[np.cos(a), -np.sin(a)], [np.sin(a), np.cos(a)]])
        mid = (base + TUBE) / 2
        arm.append(np.array([[mid, -h], [TUBE, -h], [TUBE, h], [mid, h]]) @ rot.T)
        arm.append(base * np.array([[np.cos(a + np.pi / (2 * m)), np.sin(a + np.pi / (2 * m))]]))
    star = np.concatenate(arm)
    P = len(star)
    t, a = np.hypot(*star.T), np.arctan2(*star.T[::-1])
    th = 2 * np.pi * np.arange(n) / n
    V = ring_point(th[:, None], t[None], a[None] + k / m * th[:, None]).reshape(-1, 3) * scale
    i, q = np.meshgrid(np.arange(n), np.arange(P), indexing="ij")
    # after one turn the star has moved on by 2k arms of 5 vertices
    nxt = lambda i, q: np.where(i + 1 < n, (i + 1) * P + q, (q + 10 * k) % P)  # noqa: E731
    q1 = (q + 1) % P
    A, B, Cc, D = i * P + q, nxt(i, q), i * P + q1, nxt(i, q1)
    F = np.r_[np.c_[A.ravel(), Cc.ravel(), B.ravel()], np.c_[B.ravel(), Cc.ravel(), D.ravel()]]
    s = trimesh.Trimesh(V, F, process=False)
    if s.volume < 0:
        s.invert()
    assert s.is_watertight and s.is_winding_consistent and s.volume > 0, (m, k)
    return s


def models():
    from trimesh.exchange.gltf import export_glb

    def double_sided(tree):
        tree["materials"] = [dict(doubleSided=True, pbrMetallicRoughness=dict(metallicFactor=0.1, roughnessFactor=0.4))]
        for q in tree["meshes"]:
            for r in q["primitives"]:
                r["material"] = 0
    for m, k in SURF:
        for proj in ("ring", "ball"):
            (MOD / f"tau_{m}_{k}_{proj}.glb").write_bytes(
                export_glb(model(m, k, proj), include_normals=True, tree_postprocessor=double_sided))
        s = print_solid(m, k)
        s.export(MOD / f"tau_{m}_{k}_print.stl")
        print(m, k, "solid: %d triangles, %.0f mm wide, %.1f cm3" % (len(s.faces), np.ptp(s.vertices[:, 0]), s.volume / 1e3))


if __name__ == "__main__":
    VIS.mkdir(exist_ok=True)
    MOD.mkdir(exist_ok=True)
    for step in sys.argv[1:] or ["explorer", "charts", "models", "renders", "animation", "previews"]:
        globals()[step]()
