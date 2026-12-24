#!/usr/bin/env python3
"""Figures of the dip hunt -> visuals_dip/*.png, from results_dip/*.json.

Usage: python3 numerics/dip_figures.py [verdict doublings kaleidoscope limits fan certificates]
"""
import json
import math
import os
import pathlib
import sys

os.environ.setdefault("OPENBLAS_NUM_THREADS", "4")
import matplotlib  # noqa: E402
matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402
from matplotlib.collections import LineCollection  # noqa: E402
from matplotlib.lines import Line2D  # noqa: E402

import dip_core as D  # noqa: E402
import dip_hunt as H  # noqa: E402
import dip_render as R  # noqa: E402

ROOT = pathlib.Path(__file__).resolve().parent.parent
RES, VIS = ROOT / "results_dip", ROOT / "visuals_dip"
BG, PANEL, INK, MUTED, GRID = "#0a0c1c", "#12152b", "#f2f3fb", "#a3a8c6", "#262b4d"
# lowest degree of an invariant polynomial -> colour (four ordered classes, also labelled directly)
DEG = {1: "#2f9bff", 2: "#ffb11f", 3: "#ff5fae", 4: "#19d3a2"}
DIP = "#ff4a5c"
SHORT = {"A1+R2": "O(k), Otsuki", "A1xA1+R": "O(a)×O(b)", "A2+R": "A₂ + ℝ", "B2+R": "B₂ + ℝ",
         "G2+R": "G₂ + ℝ", "A1xA1xA1": "O(a)×O(b)×O(c)", "A2xA1": "A₂ × A₁", "B2xA1": "B₂ × A₁",
         "G2xA1": "G₂ × A₁", "A3": "A₃", "B3": "B₃"}
plt.rcParams.update({
    "font.family": ["Inter", "DejaVu Sans"], "text.color": INK, "axes.labelcolor": MUTED,
    "xtick.color": MUTED, "ytick.color": MUTED, "axes.edgecolor": GRID, "axes.facecolor": BG,
    "figure.facecolor": BG, "savefig.facecolor": BG, "axes.spines.top": False,
    "axes.spines.right": False, "font.size": 11, "axes.unicode_minus": False})


def load():
    return json.loads((RES / "dip_hunt.json").read_text())["families"]


def family(kind, mult):
    """The Family object of a result record."""
    mult = tuple(mult)
    return next(f for f in H.families(True) if f.kind == kind and f.mult == mult)


def title(fig, head, sub, x=0.035, y=0.965, gap=0.042):
    fig.text(x, y, head, fontsize=19, weight="bold", va="top")
    fig.text(x, y - gap, sub, fontsize=11.5, color=MUTED, va="top", linespacing=1.5)


def verdict(fams):
    """Every curve of the survey: ratio against n."""
    fig, ax = plt.subplots(figsize=(14, 9.2))
    fig.subplots_adjust(left=0.075, right=0.82, top=0.87, bottom=0.085)
    rng = np.random.default_rng(1)
    imm, emb = [], {d: [] for d in DEG}
    for f in fams:
        for c in f["curves"]:
            j = f["n"] * math.exp(rng.uniform(-0.02, 0.02))
            (emb[f["degree"]] if c["embedded"] else imm).append((j, c["ratio"]))
    imm = np.array(imm)
    ax.axhspan(1e-6, 1, color="#2a0f1f", alpha=0.75, lw=0)
    dip = imm[:, 1] < 1 - 1e-6
    low = imm[:, 1] < 1.2e-4
    ax.scatter(*imm[dip & ~low].T, s=15, color=DIP, alpha=0.55, lw=0, zorder=2)
    ax.scatter(imm[low, 0], np.full(low.sum(), 1.25e-4), s=26, color=DIP, alpha=0.8, lw=0,
               marker="v", zorder=2)
    ax.scatter(*imm[~dip].T, s=15, color="#8188ad", alpha=0.6, lw=0, zorder=2)
    for d, pts in emb.items():
        pts = np.array(pts)
        ax.scatter(*pts.T, s=44, color=DEG[d], ec=BG, lw=0.7, zorder=4)
    ax.axhline(1, color=INK, lw=1.4, zorder=3)
    lo = 1e-4
    ax.set(xscale="log", yscale="log", xlim=(1.8, 170), ylim=(lo, 20))
    ax.set_xticks([2, 3, 5, 10, 20, 50, 100], ["2", "3", "5", "10", "20", "50", "100"])
    ax.minorticks_off()
    ax.grid(axis="y", color=GRID, lw=0.7)
    ax.set_axisbelow(True)
    ax.set_xlabel("dimension n of the hypersurface (small horizontal jitter)")
    ax.set_ylabel("lowest invariant eigenvalue / n")
    n_emb = sum(len(v) for v in emb.values())
    lab = {1: "an invariant coordinate:\nexactly 1 (equators: more)",
           2: "three factors, or\nrank 2 × rank 1: above 2",
           3: "A₃: above 3", 4: "B₃: above 4"}
    for d, y in ((1, 0.95), (2, 2.35), (3, 4.6), (4, 7.4)):
        ax.annotate("●", (1.012, y), xycoords=("axes fraction", "data"), color=DEG[d], fontsize=12,
                    va="center", annotation_clip=False)
        ax.annotate(lab[d], (1.032, y), xycoords=("axes fraction", "data"), fontsize=10.5,
                    va="center", annotation_clip=False, linespacing=1.25)
    ax.annotate("●", (1.012, 0.03), xycoords=("axes fraction", "data"), color=DIP, fontsize=12,
                va="center", annotation_clip=False)
    ax.annotate("immersed curves\n(triangles: below\nthe plotted range)", (1.032, 0.03), va="center", fontsize=10.5,
                xycoords=("axes fraction", "data"), annotation_clip=False, linespacing=1.25)
    ax.text(1.9, 0.82, "below this line an embedded curve would disprove Yau's conjecture",
            fontsize=10.5, color="#ffb3bd", va="top", zorder=5,
            bbox={"fc": "#240e1f", "ec": "none", "alpha": 0.85, "pad": 2})
    title(fig, "Every dip below n belongs to a self-intersecting hypersurface",
          f"{len(fams)} symmetry groups, {n_emb} embedded and {len(imm)} immersed profile curves. "
          f"{int(dip.sum())} immersed curves fall below n; no embedded one does.")
    fig.savefig(VIS / "verdict.png", dpi=200)
    plt.close(fig)


def doublings(fams):
    """Closed curves that run along an embedded arc and back: ratio against self-crossings."""
    pts = [(c["crossings"], c["ratio"], f, c) for f in fams for c in f["curves"]
           if c.get("found_by") == "neck"]
    show = [("G2xA1", (1, 1, 1)), ("G2+R", (1, 1)), ("B3", (1, 1)), ("A1xA1+R", (1, 1))]
    fig = plt.figure(figsize=(15, 11.6))
    ax = fig.add_axes([0.075, 0.075, 0.895, 0.40])
    rng = np.random.default_rng(3)
    ax.axhspan(1e-12, 1, color="#2a0f1f", alpha=0.75, lw=0)
    ax.axhline(1, color=INK, lw=1.4, zorder=2)
    lo = 1e-5
    for k, r, f, c in pts:
        x = k + rng.uniform(-0.22, 0.22)
        col = DEG[f["degree"]] if c["embedded"] else DIP
        ax.scatter(x, max(r, lo * 1.25), s=62 if c["embedded"] else 34, color=col, ec=BG, lw=0.7,
                   marker="o" if r > lo else "v", zorder=4 if c["embedded"] else 3)
    ax.set(yscale="log", ylim=(lo, 9), xlim=(-0.6, 18.6))
    ax.set_xticks(range(19))
    ax.minorticks_off()
    ax.grid(axis="y", color=GRID, lw=0.7)
    ax.set_axisbelow(True)
    ax.set_xlabel("self-crossings of the doubled profile curve")
    ax.set_ylabel("lowest invariant eigenvalue / n")
    ax.text(18.5, 1.15, "embedded doublings stay on or above n", ha="right", fontsize=11,
            color=MUTED)
    ax.text(18.5, 0.80, "triangles: below the plotted range", ha="right", va="top", fontsize=11,
            color="#ffb3bd")
    for k, (kind, mult) in enumerate(show):
        q = [(n, r, f, c) for n, r, f, c in pts if f["kind"] == kind and tuple(f["mult"]) == mult]
        n, r, f, c = min(q, key=lambda q: (q[0], q[3]["L"]))
        fam = family(kind, mult)
        a = fig.add_axes([0.035 + 0.243 * k, 0.55, 0.215, 0.30])
        X = D.trace(fam, np.array(c["start"]), c["L"])[:, 1:4]
        o = D.centre(fam) if kind != "A1xA1+R" else D._unit(X.mean(0))
        e1 = D._unit(X[np.argmax(np.linalg.norm(X - o, axis=1))] - o)
        e1 = D._unit(e1 - (e1 @ o) * o)
        e2 = np.cross(o, e1)
        if (e2 @ [0.1, 0.2, 1]) < 0:
            e2 = -e2
        proj = lambda P: np.stack([P @ e1, P @ e2], -1) / (1 + P @ o)[..., None]
        for i in range(len(fam.walls)):
            u, v, l0, h0 = D.wall_segment(fam, i)
            s = np.linspace(l0, h0, 400)
            q = proj(np.cos(s)[:, None] * u + np.sin(s)[:, None] * v)
            a.plot(*q.T, color="#59608c", lw=1.6)
        z = proj(X)
        col = matplotlib.colormaps["turbo"](np.linspace(0.05, 0.95, len(z) - 1))
        a.add_collection(LineCollection(np.stack([z[:-1], z[1:]], 1), colors=col, lw=2.4,
                                          capstyle="round"))
        pad = 0.10 * np.ptp(z, axis=0).max()
        a.set(xlim=(z[:, 0].min() - pad, z[:, 0].max() + pad),
              ylim=(z[:, 1].min() - pad, z[:, 1].max() + pad))
        a.set_aspect("equal", adjustable="datalim")
        a.axis("off")
        a.set_title(f"{SHORT[kind]}  ({', '.join(map(str, mult))})", fontsize=13.5, weight="bold",
                    color=INK, pad=8)
        what = "embedded" if n == 0 else f"{n} crossing" + "s" * (n > 1)
        a.text(0.5, -0.04, f"{what},  λ = {r:.4f} n", transform=a.transAxes, ha="center", va="top",
               fontsize=12, color=MUTED)
    title(fig, "Doublings, the natural place for a counterexample: the ones that dip cross themselves",
          "A curve that runs along an arc and back is two sheets joined by thin necks. A function "
          "that is + on one sheet and − on the other\nhas a tiny eigenvalue. Such curves exist in "
          "many families, but every one that dips below n crosses itself.", gap=0.036, y=0.972)
    fig.savefig(VIS / "doublings.png", dpi=190)
    plt.close(fig)


def pick(fams, kind, mult, embedded=True):
    f = next(q for q in fams if q["kind"] == kind and tuple(q["mult"]) == tuple(mult))
    c = [q for q in f["curves"] if q["type"] == "closed" and q["embedded"] == embedded]
    return f, max(c, key=lambda q: q["separation"])


def kaleidoscope(fams):
    show = [("A1xA1+R", (1, 1), (1, 0.75, 0.32)), ("A2+R", (1,), (1, 0.45, 0.35)),
            ("B2+R", (1, 1), (1, 0.5, 0.42)), ("G2+R", (2, 2), (1, 0.4, 0.5)),
            ("A1xA1xA1", (1, 1, 1), (1, 0.62, 0.52)), ("A2xA1", (1, 1), (1, 0.3, 0.55)),
            ("A3", (1,), (1, 0.45, 0.35)), ("B3", (1, 2), (1, 0.6, 0.42))]
    fig = plt.figure(figsize=(18, 11.2))
    title(fig, "Kaleidoscopes: minimal hypersurfaces of spheres, cut by a flat 3-space",
          "White lines are the mirrors of the symmetry group; brightness is the volume of the "
          "orbit. Each ring is one image of the profile curve,\ncoloured by the lowest invariant "
          "eigenfunction (blue positive, red negative). λ is its eigenvalue; Yau's conjecture "
          "requires λ ≥ n.", gap=0.04)
    for k, (kind, mult, view) in enumerate(show):
        f, c = pick(fams, kind, mult)
        fam = family(kind, mult)
        im = R.sphere(fam, [R.closed_curve(fam, c)], view, size=880)
        ax = fig.add_axes([0.012 + 0.247 * (k % 4), 0.475 - 0.44 * (k // 4), 0.235, 0.378])
        ax.imshow(im, interpolation="lanczos")
        ax.axis("off")
        m = ", ".join(map(str, mult))
        ax.text(0.5, -0.015, f"{SHORT[kind]}   ({m})", transform=ax.transAxes, ha="center",
                va="top", fontsize=13.5, weight="bold")
        r = "λ = n exactly" if abs(c["ratio"] - 1) < 1e-7 else f"λ = {c['ratio']:.4f} n"
        ax.text(0.5, -0.075, f"n = {f['n']},  {r}", transform=ax.transAxes, ha="center", va="top",
                fontsize=12, color=MUTED)
    fig.savefig(VIS / "kaleidoscope_spheres.png", dpi=190)
    plt.close(fig)


def limits(fams):
    """Closed embedded curves: how the ratio approaches the lowest invariant degree."""
    fig, axes = plt.subplots(1, 3, figsize=(15, 6.6), sharex=True)
    fig.subplots_adjust(left=0.055, right=0.985, top=0.74, bottom=0.11, wspace=0.16)
    groups = [(2, "No invariant coordinate: limit 2",
               [("A1xA1xA1", "#ffb11f"), ("A2xA1", "#2f9bff"), ("B2xA1", "#ff5fae"),
                ("G2xA1", "#19d3a2")]),
              (3, "A₃: limit 3", [("A3", "#ff5fae")]), (4, "B₃: limit 4", [("B3", "#19d3a2")])]
    for ax, (d, head, kinds) in zip(axes, groups):
        top = d
        for kind, col in kinds:
            pts = np.array([(f["n"], c["ratio"]) for f in fams if f["kind"] == kind
                            for c in f["curves"] if c["embedded"] and c["type"] == "closed"
                            and c["wall_distance"] > 0.01])
            ax.scatter(*pts.T, s=52, color=col, ec=BG, lw=0.8, zorder=3, label=SHORT[kind])
            top = max(top, pts[:, 1].max())
        ax.axhline(d, color=INK, lw=1.3)
        span = top - d
        ax.set(xscale="log", xlim=(3.5, 160), ylim=(d - 0.16 * span, top + 0.1 * span))
        ax.set_xticks([5, 10, 20, 50, 100], ["5", "10", "20", "50", "100"])
        ax.minorticks_off()
        ax.grid(axis="y", color=GRID, lw=0.7)
        ax.set_axisbelow(True)
        ax.set_title(head, loc="left", fontsize=13, weight="bold", color=INK, pad=10)
        ax.set_xlabel("dimension n")
        ax.text(150, d - 0.03 * span, f"lowest invariant degree = {d}", ha="right", va="top",
                fontsize=10.5, color=MUTED)
        if len(kinds) > 1:
            ax.legend(frameon=False, loc="upper right", labelcolor=INK, handletextpad=0.3)
    axes[0].set_ylabel("lowest invariant eigenvalue / n")
    title(fig, "In high dimensions the ratio settles on an invariant degree: 2, 3 or 4",
          "Closed embedded curves. As n grows, the curve shrinks towards the largest orbit, and "
          "λ/n tends to the lowest degree (other than |x|²)\nof a polynomial invariant under the "
          "symmetry group. Every curve found lies above that limit.", gap=0.06, y=0.965)
    fig.savefig(VIS / "large_n_limits.png", dpi=200)
    plt.close(fig)


def fan(fams):
    """All geodesics that leave one wall orthogonally, with the arcs that arrive orthogonally."""
    show = [("A1xA1+R", (1, 1), 0, 2.6), ("A2xA1", (1, 1), 2, 1.9), ("B3", (1, 1), 2, 1.25)]
    fig, axes = plt.subplots(1, 3, figsize=(17, 8.6))
    fig.subplots_adjust(left=0.02, right=0.98, top=0.80, bottom=0.10, wspace=0.05)
    cmap = matplotlib.colormaps["turbo"]
    for ax, (kind, mult, wall, tmax) in zip(axes, show):
        fam = family(kind, mult)
        f = next(q for q in fams if q["kind"] == kind and tuple(q["mult"]) == mult)
        c0 = D.centre(fam)
        up = np.array([0, 0, 1.0]) if kind != "B3" else fam.roots[fam.walls[2]]
        e2 = D._unit(up - (up @ c0) * c0)
        e1 = np.cross(e2, c0)
        proj = lambda P: np.stack([P @ e1, P @ e2], -1) / (1 + P @ c0)[..., None]
        u, v, lo, hi = D.wall_segment(fam, wall)
        ts = lo + (hi - lo) * (0.5 - 0.5 * np.cos(np.linspace(0.02, 0.98, 260) * math.pi))
        for t in ts:
            P = math.cos(t) * u + math.sin(t) * v
            try:
                Y = D.trace(fam, D.wall_start(fam, wall, P), tmax, 300)
            except RuntimeError:
                continue
            q = proj(Y[:, 1:4])
            fade = np.linspace(0.75, 0.08, len(q) - 1)
            col = np.tile(cmap(0.04 + 0.92 * (t - lo) / (hi - lo)), (len(q) - 1, 1))
            col[:, 3] = fade
            ax.add_collection(LineCollection(np.stack([q[:-1], q[1:]], 1), colors=col, lw=0.8))
        for i in range(len(fam.walls)):
            a, b, l0, h0 = D.wall_segment(fam, i)
            s = np.linspace(l0, h0, 300)
            q = proj(np.cos(s)[:, None] * a + np.sin(s)[:, None] * b)
            ax.plot(*q.T, color=INK, lw=1.6, solid_capstyle="round")
        for c in f["curves"]:
            if not c["embedded"]:
                continue
            if c["type"] == "closed":
                q = proj(D.trace(fam, np.array(c["start"]), c["L"])[:, 1:4])
                ax.plot(*q.T, color="#ffffff", lw=3.0, zorder=5)
            else:
                P = np.array(c["start"])
                o = D.start_offset(fam, c["walls"][0], P)
                q = proj(D.trace(fam, D.wall_start(fam, c["walls"][0], P),
                                 c["L"] - 2 * o)[:, 1:4])
                ax.plot(*q.T, color="#ffffff", lw=1.7, zorder=4, alpha=0.9)
        ax.autoscale_view()
        ax.set_aspect("equal")
        ax.axis("off")
        ax.set_title(f"{SHORT[kind]}  ({', '.join(map(str, mult))}),  n = {fam.n}", fontsize=13.5,
                     weight="bold", color=INK, pad=12)
    fig.legend(handles=[Line2D([], [], color=cmap(0.75), lw=2, label="geodesics that leave one "
                               "wall orthogonally (colour: starting point)"),
                        Line2D([], [], color="white", lw=1.7, label="embedded arcs: they arrive "
                               "orthogonally"),
                        Line2D([], [], color="white", lw=3.2, label="embedded closed curve")],
               loc="lower center", ncol=3, frameon=False, labelcolor=MUTED, fontsize=11.5)
    title(fig, "The search: shooting geodesics through the orbit triangle",
          "Every invariant minimal hypersurface is a geodesic of the triangle for the metric "
          "weighted by orbit volume.\nThe walls repel, so almost all geodesics bounce; only the "
          "white ones close up into a hypersurface.", gap=0.05)
    fig.savefig(VIS / "geodesic_fan.png", dpi=200)
    plt.close(fig)


def certificates(_):
    data = json.loads((RES / "certificates.json").read_text())["certificates"]
    data = [r for r in data if r["ok"]]
    groups = [("dip", "λ < n proved (immersed controls)", DIP),
              ("=", "λ = n proved", DEG[1]), (">", "λ > n proved", DEG[2])]
    key = lambda r: r["conclusion"][0] if r["want"] == "embedded" else "dip"
    rows = [(g, sorted([r for r in data if key(r) == g[0]], key=lambda r: (r["ratio_lo"], r["n"])))
            for g in groups]
    total = sum(len(v) for _, v in rows) + 2 * len(rows)
    fig, ax = plt.subplots(figsize=(13, 0.29 * total + 2.6))
    H0 = fig.get_figheight()
    fig.subplots_adjust(left=0.235, right=0.80, top=1 - 1.55 / H0, bottom=0.65 / H0)
    y, ticks = 0, []
    for (g, head, col), rs in rows:
        ax.text(0.012, y, head, fontsize=12, weight="bold", color=INK, va="center", zorder=5,
                bbox={"fc": BG, "ec": "none", "pad": 2})
        y += 1
        for r in rs:
            x = r["ratio_lo"]
            ax.plot([1, x], [y, y], color=col, lw=2, alpha=0.45, solid_capstyle="round")
            ax.scatter([x], [y], s=62, color=col, ec=BG, lw=0.8, zorder=3)
            m = ", ".join(map(str, r["mult"]))
            ticks.append((y, f"{SHORT[r['kind']]}  ({m})   n = {r['n']}"))
            lab = "exactly n" if g == "=" else enclosure(r["ratio_lo"], r["ratio_hi"])
            ax.text(1.02, y, lab, transform=ax.get_yaxis_transform(), va="center", fontsize=10.5,
                    color=MUTED)
            y += 1
        y += 1
    ax.axvline(1, color=INK, lw=1.4, zorder=1)
    ax.set(xlim=(0, 3.4), ylim=(y - 1, -0.8))
    ax.set_yticks([t[0] for t in ticks], [t[1] for t in ticks], fontsize=10.5)
    ax.tick_params(length=0)
    ax.spines["left"].set_visible(False)
    ax.grid(axis="x", color=GRID, lw=0.7)
    ax.set_axisbelow(True)
    ax.set_xlabel("lowest invariant eigenvalue / n")
    ax.text(1.02, -0.35, "certified enclosure", transform=ax.get_yaxis_transform(), fontsize=10.5,
            weight="bold", va="center")
    fig.text(0.03, 1 - 0.35 / H0, "Certified by interval arithmetic: no dip on embedded curves, "
             "real dips on immersed ones", fontsize=17, weight="bold", va="top")
    fig.text(0.03, 1 - 0.80 / H0, f"{len(data)} closed profile curves. Existence of the curve and "
             "the bounds on λ are proved in ball arithmetic; the bars are far narrower than the "
             "dots.", fontsize=11.5, color=MUTED, va="top")
    fig.savefig(VIS / "certificates.png", dpi=190)
    plt.close(fig)


def enclosure(a, b):
    """The bounds rounded outwards to 9 decimals."""
    return f"{math.floor(a * 1e9 - 1e-3) / 1e9:.9f} … {math.ceil(b * 1e9 + 1e-3) / 1e9:.9f}"


ALL = {f.__name__: f for f in (verdict, doublings, kaleidoscope, limits, fan, certificates)}

if __name__ == "__main__":
    VIS.mkdir(exist_ok=True)
    fams = load() if (RES / "dip_hunt.json").exists() else []
    for name in sys.argv[1:] or ALL:
        ALL[name](fams)
        print("wrote", name, flush=True)
