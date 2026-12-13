"""Generate the README figures from the checked-in benchmark data.

Usage (from the repo root):
    python3 numerics/make_figures.py

Writes PNGs to docs/figures/. Requires numpy and matplotlib.
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

import matplotlib.pyplot as plt
import numpy as np
from matplotlib.patches import FancyBboxPatch

ROOT = Path(__file__).resolve().parent.parent
BENCH = ROOT / "benchmarks"
OUT = ROOT / "docs" / "figures"

INK = "#1f2430"
MUTED = "#6b7280"
GRID = "#e5e7eb"
BLUE = "#2563eb"
ORANGE = "#ea580c"
GREEN = "#059669"
PURPLE = "#7c3aed"
RED = "#dc2626"

plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "font.size": 11,
    "axes.edgecolor": MUTED,
    "axes.labelcolor": INK,
    "axes.titlecolor": INK,
    "axes.titleweight": "bold",
    "axes.titlesize": 13,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "axes.grid": True,
    "grid.color": GRID,
    "grid.linewidth": 0.8,
    "xtick.color": MUTED,
    "ytick.color": MUTED,
    "legend.frameon": False,
    "savefig.dpi": 180,
    "savefig.bbox": "tight",
    "savefig.facecolor": "white",
})


def load_jsonl(name: str) -> list[dict]:
    with open(BENCH / name) as fh:
        return [json.loads(line) for line in fh if line.strip()]


def finest_per_surface(rows: list[dict]) -> dict[tuple, dict]:
    """Keep the finest mesh (most vertices) for each (m, k) / named surface."""
    best: dict[tuple, dict] = {}
    for r in rows:
        key = (r.get("surface") or f"xi_{r['m']},{r['k']}", r["m"], r["k"])
        if key not in best or r["vertices"] > best[key]["vertices"]:
            best[key] = r
    return best


# --------------------------------------------------------------------------- 1
def fig_lawson_lambda1() -> None:
    rows = load_jsonl("yau_lawson_lambda1.jsonl") + load_jsonl("yau_lawson_m1_sweep.jsonl")
    pp = load_jsonl("yau_lambda1_pp.jsonl")

    fig, ax = plt.subplots(figsize=(9, 4.8))
    ax.axhspan(2 * 0.99, 2 * 1.01, color=GREEN, alpha=0.08, lw=0)
    ax.axhline(2, color=GREEN, lw=2, zorder=1)
    ax.text(2.5, 1.9955, r"Yau: $\lambda_1 = n = 2$", color=GREEN, va="top",
            ha="left", fontsize=11, weight="bold")

    def genus(r):
        return r["m"] * r["k"]

    by_key: dict[tuple, list[dict]] = {}
    for r in rows:
        by_key.setdefault((r["m"], r["k"]), []).append(r)
    for (m, k), rs in by_key.items():
        rs.sort(key=lambda r: r["vertices"])
        g = m * k
        xs = [g] * len(rs)
        ys = [r["lambda1"] for r in rs]
        ax.plot(xs, ys, color=GRID, lw=2, zorder=2)
        ax.scatter(xs[:-1], ys[:-1], s=30, color="white", edgecolor=BLUE, lw=1.4, zorder=3)
        ax.scatter(xs[-1:], ys[-1:], s=55, color=BLUE, zorder=4)

    kps = [r for r in pp if r.get("surface") == "kps6"]
    kps.sort(key=lambda r: r["vertices"])
    ax.scatter([6.25] * len(kps), [r["lambda1"] for r in kps], marker="D", s=40,
               color=ORANGE, zorder=4)

    ax.scatter([], [], s=30, color="white", edgecolor=BLUE, label="Lawson $\\xi_{m,k}$, coarser mesh")
    ax.scatter([], [], s=55, color=BLUE, label="Lawson $\\xi_{m,k}$, finest mesh")
    ax.scatter([], [], marker="D", s=40, color=ORANGE, label="Karcher–Pinkall–Sterling genus 6")
    ax.legend(loc="upper right", fontsize=9.5)

    ax.set_xlabel("genus  $g = mk$")
    ax.set_ylabel(r"discrete $\lambda_1$")
    ax.set_xlim(0.3, 12.8)
    ax.set_ylim(1.975, 2.03)
    ax.set_xticks(range(1, 13))
    ax.set_title(r"Minimal surfaces in $\mathbb{S}^3$: numerically $\lambda_1 \to 2$ under refinement",
                 loc="left")
    ax.text(0, -0.17, "Shaded band: ±1%. Each column is one surface; lines join successive mesh refinements.",
            transform=ax.transAxes, color=MUTED, fontsize=9)
    fig.savefig(OUT / "lawson_lambda1.png")
    plt.close(fig)


# --------------------------------------------------------------------------- 2
def fig_lawson_spectrum() -> None:
    rows = finest_per_surface(load_jsonl("yau_lawson_lambda1.jsonl")
                              + load_jsonl("yau_lawson_m1_sweep.jsonl"))
    items = sorted(rows.values(), key=lambda r: (r["m"] * r["k"], r["k"]))
    fig, ax = plt.subplots(figsize=(9, 5))
    for i, r in enumerate(items):
        lam = np.array(r["lambda"][1:])
        near2 = np.abs(lam - 2) < 0.05
        ax.scatter(np.full(near2.sum(), i), lam[near2], s=36, color=BLUE, zorder=3)
        ax.scatter(np.full((~near2).sum(), i), lam[~near2], s=18, color=MUTED, alpha=0.55, zorder=2)
    ax.axhline(2, color=GREEN, lw=1.5)
    ax.axhline(1, color=RED, lw=1.2, ls="--")
    ax.text(len(items) - 0.4, 1.05, r"Choi–Wang lower bound $n/2 = 1$", color=RED,
            ha="right", fontsize=9.5)
    ax.text(len(items) - 0.4, 2.12, r"$\lambda = 2$: coordinate functions (mult. 4)", color=GREEN,
            ha="right", fontsize=9.5)
    ax.set_xticks(range(len(items)))
    ax.set_xticklabels([rf"$\xi_{{{r['m']},{r['k']}}}$" for r in items], fontsize=9.5)
    ax.set_ylabel("eigenvalue")
    ax.set_ylim(0, 12)
    ax.set_title("Low Laplace spectrum of Lawson surfaces (finest mesh)", loc="left")
    ax.text(0, -0.13, "Blue: eigenvalues within 0.05 of 2. Nothing falls into the gap (0, 2).",
            transform=ax.transAxes, color=MUTED, fontsize=9)
    fig.savefig(OUT / "lawson_spectrum.png")
    plt.close(fig)


# --------------------------------------------------------------------------- 3
def fig_clifford() -> None:
    """Spectrum of the minimal Clifford hypersurface S^k(√(k/n)) × S^{n-k}(√((n-k)/n))."""
    fig, axes = plt.subplots(1, 2, figsize=(11, 4.6), gridspec_kw={"width_ratios": [1.15, 1], "wspace": 0.45})

    ax = axes[0]
    n, k = 5, 2
    J = 6
    vals = np.zeros((J, J))
    for i in range(J):
        for j in range(J):
            vals[i, j] = i * (i + k - 1) * n / k + j * (j + n - k - 1) * n / (n - k)
    im = ax.imshow(vals, cmap="Blues", origin="lower")
    for i in range(J):
        for j in range(J):
            v = vals[i, j]
            hit = abs(v - n) < 1e-9
            ax.text(j, i, f"{v:.3g}", ha="center", va="center", fontsize=8.5,
                    color=("white" if v > vals.max() * 0.55 else INK),
                    weight="bold" if hit else "normal")
            if hit:
                ax.add_patch(plt.Rectangle((j - .5, i - .5), 1, 1, fill=False, ec=ORANGE, lw=2.5))
    ax.grid(False)
    ax.set_xlabel(r"degree $\ell$ on $S^{n-k}$")
    ax.set_ylabel(r"degree $j$ on $S^{k}$")
    ax.set_title(rf"$S^{k}\times S^{{{n-k}}}$ ($n={n}$): $\mu_{{j,\ell}}$", loc="left")
    fig.colorbar(im, ax=ax, fraction=0.046, pad=0.03)

    ax = axes[1]
    ns = range(2, 11)
    for n in ns:
        for k in range(1, n):
            mus = sorted({i * (i + k - 1) * n / k + j * (j + n - k - 1) * n / (n - k)
                          for i in range(6) for j in range(6)} - {0.0})
            ax.scatter([n] * 3, [m / n for m in mus[:3]], s=14, color=MUTED, alpha=0.35)
            ax.scatter([n], [mus[0] / n], s=40, color=BLUE, zorder=3)
    ax.axhline(1, color=GREEN, lw=1.5)
    ax.set_xlabel("dimension $n$ (all $1\\leq k<n$)")
    ax.set_ylabel(r"$\mu / n$")
    ax.set_ylim(0, 4.5)
    ax.set_title(r"$\lambda_1 = n$ for every Clifford hypersurface", loc="left")
    ax.text(0, -0.17, "Blue: λ₁/n (always 1). Grey: next eigenvalues. Proved in Lean: CliffordSpectrum (IsLeast).",
            transform=ax.transAxes, color=MUTED, fontsize=8.5)
    fig.savefig(OUT / "clifford_spectrum.png")
    plt.close(fig)


# --------------------------------------------------------------------------- 4
def fig_roadmap() -> None:
    """Number line of the bounds plus formalization status."""
    fig, ax = plt.subplots(figsize=(11, 4.2))
    ax.axis("off")
    ax.set_xlim(0, 10)
    ax.set_ylim(0, 4.2)

    # number line
    y = 3.2
    ax.annotate("", xy=(9.6, y), xytext=(0.4, y),
                arrowprops=dict(arrowstyle="-|>", color=INK, lw=1.4))
    x0, xh, xn = 1.0, 4.4, 7.8
    ax.add_patch(FancyBboxPatch((xh, y - 0.12), xn - xh, 0.24, boxstyle="round,pad=0.02",
                                fc=BLUE, alpha=0.18, ec="none"))
    for x, lab, c in [(x0, "0", MUTED), (xh, "n/2", RED), (xn, "n", GREEN)]:
        ax.plot([x, x], [y - 0.18, y + 0.18], color=c, lw=2.5)
        ax.text(x, y + 0.32, lab, ha="center", color=c, fontsize=14, weight="bold")
    ax.text(9.6, y - 0.35, r"$\lambda_1(\Sigma)$", ha="right", color=INK, fontsize=12)
    ax.text((xh + xn) / 2, y - 0.45, "known window for λ₁ — Yau: it collapses to the right end",
            ha="center", color=BLUE, fontsize=10)

    cards = [
        (0.2, "Lower bound", "Choi–Wang  λ₁ ≥ n/2", "Frankel + Rayleigh formal;\nReilly assumed", RED),
        (2.65, "Upper bound", "Coordinates  λ₁ ≤ n", "Mathlib integrals;\npointwise identities assumed", GREEN),
        (5.1, "Proved cases", "Clifford  λ₁ = n", "full product spectrum,\nIsLeast in Lean", BLUE),
        (7.55, "Conditional", "Isoparametric  λ₁ = n", "Cartan–Münzner algebra\nformal; Tang–Yan assumed", PURPLE),
    ]
    for x, head, title, body, c in cards:
        ax.add_patch(FancyBboxPatch((x, 0.15), 2.25, 2.1, boxstyle="round,pad=0.04,rounding_size=0.12",
                                    fc="white", ec=c, lw=1.8))
        ax.add_patch(FancyBboxPatch((x, 1.85), 2.25, 0.4, boxstyle="round,pad=0.04,rounding_size=0.12",
                                    fc=c, ec=c, lw=1.8))
        ax.text(x + 1.125, 2.05, head.upper(), ha="center", va="center", color="white",
                fontsize=9.5, weight="bold")
        ax.text(x + 1.125, 1.35, title, ha="center", va="center", color=INK, fontsize=11, weight="bold")
        ax.text(x + 1.125, 0.7, body, ha="center", va="center", color=MUTED, fontsize=9)
    fig.savefig(OUT / "roadmap.png")
    plt.close(fig)


# --------------------------------------------------------------------------- 5
def fig_clifford_torus() -> None:
    """Clifford torus (= Lawson xi_{1,1}) stereographically projected from S^3 to R^3,
    coloured by a first eigenfunction: the ambient coordinate x_1 (eigenvalue n = 2)."""
    from matplotlib import cm
    from matplotlib.colors import LightSource

    u, v = np.meshgrid(np.linspace(0, 2 * np.pi, 220), np.linspace(0, 2 * np.pi, 220))
    r = 1 / np.sqrt(2)
    x1, x2, x3, x4 = r * np.cos(u), r * np.sin(u), r * np.cos(v), r * np.sin(v)
    d = 1 - x4  # pole (0,0,0,1) is off the torus: image is a torus of revolution
    X, Y, Z = x1 / d, x2 / d, x3 / d

    fig = plt.figure(figsize=(11, 4.6))
    for i, (f, lab) in enumerate([(x1, r"$f = x_1$"), (x3, r"$f = x_3$")]):
        ax = fig.add_subplot(1, 2, i + 1, projection="3d")
        ls = LightSource(azdeg=315, altdeg=40)
        rgb = ls.shade_rgb(cm.RdBu_r(0.08 + 0.84 * (f - f.min()) / np.ptp(f)), Z, vert_exag=2.5,
                           blend_mode="soft")
        ax.plot_surface(X, Y, Z, facecolors=rgb, rstride=2, cstride=2, linewidth=0,
                        antialiased=True, shade=False)
        ax.set_box_aspect((np.ptp(X), np.ptp(Y), np.ptp(Z)))
        ax.view_init(elev=38, azim=-55)
        ax.set_axis_off()
        ax.set_title(lab + r":  $\Delta f = 2f$", color=INK, fontsize=12, y=0.95)
    fig.suptitle(r"First eigenfunctions of the Clifford torus $\xi_{1,1}\subset\mathbb{S}^3$ "
                 r"(stereographic view)", x=0.06, ha="left", weight="bold", color=INK, fontsize=13)
    fig.text(0.06, 0.04, "Colour = restriction of an ambient coordinate of R⁴. Each of the four coordinates is "
             "an eigenfunction with eigenvalue n = 2, exactly as Yau's conjecture predicts.",
             color=MUTED, fontsize=9)
    fig.savefig(OUT / "clifford_torus.png")
    plt.close(fig)


# --------------------------------------------------------------------------- 6
def fig_convergence() -> None:
    """|lambda_1 - 2| against mesh size, all surfaces, log-log."""
    rows = (load_jsonl("yau_lawson_lambda1.jsonl") + load_jsonl("yau_lawson_m1_sweep.jsonl")
            + load_jsonl("yau_lambda1_pp.jsonl"))
    fig, axes = plt.subplots(1, 2, figsize=(12, 4.6), gridspec_kw={"wspace": 0.42})
    cmap = plt.get_cmap("viridis")
    by: dict[str, list[dict]] = {}
    for r in rows:
        src = "pp" if "close_vertex_pairs" in r else "lawson"
        by.setdefault((src, r.get("surface") or f"xi_{r['m']},{r['k']}"), []).append(r)
    genus = lambda r: 6 if r.get("surface") == "kps6" else r["m"] * r["k"]

    ax = axes[0]
    for name, rs in by.items():
        rs.sort(key=lambda r: r["vertices"])
        g = genus(rs[0])
        c = ORANGE if name[1] == "kps6" else cmap(g / 13)
        ax.plot([r["vertices"] for r in rs], [r["lambda1"] for r in rs], "-o", color=c,
                ms=4, lw=1.2, alpha=0.85)
    ax.axhline(2, color=GREEN, lw=1.8)
    ax.axhspan(1.995, 2.005, color=GREEN, alpha=0.08, lw=0)
    ax.set_xscale("log")
    ax.xaxis.set_minor_formatter(plt.NullFormatter())
    ax.set_xlabel("mesh vertices")
    ax.set_ylabel(r"discrete $\lambda_1$")
    ax.set_title(r"Every surface, every refinement", loc="left")
    sm = plt.cm.ScalarMappable(cmap=cmap, norm=plt.Normalize(0, 13))
    cb = fig.colorbar(sm, ax=ax, fraction=0.046, pad=0.02)
    cb.set_label("genus  (orange: KPS genus 6)", color=MUTED)

    ax = axes[1]
    err = np.array([abs(r["lambda1"] - 2) for r in rows])
    V = np.array([r["vertices"] for r in rows])
    G = np.array([genus(r) for r in rows])
    sc = ax.scatter(V, err, c=G, cmap=cmap, vmin=0, vmax=13, s=34, edgecolor="white", lw=0.6, zorder=3)
    m = err > 0
    slope, icpt = np.polyfit(np.log(V[m]), np.log(err[m]), 1)
    xs = np.geomspace(V.min(), V.max(), 50)
    ax.plot(xs, np.exp(icpt) * xs ** slope, color=INK, lw=1.2, ls="--",
            label=rf"fit: error $\propto V^{{{slope:.2f}}}$")
    ax.set_xscale("log"); ax.set_yscale("log")
    ax.xaxis.set_minor_formatter(plt.NullFormatter())
    ax.set_xlabel("mesh vertices")
    ax.set_ylabel(r"$|\lambda_1 - 2|$")
    ax.set_title("Discretisation error shrinks with refinement", loc="left")
    ax.legend(loc="lower left", fontsize=9.5)
    fig.text(0.06, -0.04, f"{len(rows)} meshes from benchmarks/yau_lawson_*.jsonl and yau_lambda1_pp.jsonl. "
             "Shaded band (left): ±0.25%. Most Plateau solves are not fully converged.",
             color=MUTED, fontsize=9)
    fig.savefig(OUT / "convergence.png")
    plt.close(fig)


# --------------------------------------------------------------------------- 7
def fig_heat_and_focal() -> None:
    hk = load_jsonl("yau_heat_kernel.jsonl")
    fw = load_jsonl("yau_focal_width.jsonl")
    fig, axes = plt.subplots(1, 3, figsize=(14, 4.4), gridspec_kw={"wspace": 0.38,
                                                                 "width_ratios": [1.2, 1, 1]})
    fine = {}
    for r in hk:
        if "t" not in r:  # summary rows without a heat-trace series
            continue
        if r["surface"] not in fine or r["vertices"] > fine[r["surface"]]["vertices"]:
            fine[r["surface"]] = r
    cols = [BLUE, ORANGE, GREEN, PURPLE, RED]

    ax = axes[0]
    for c, (name, r) in zip(cols, fine.items()):
        t = np.array(r["t"])
        ax.plot(t, np.array(r["Z"]) * t, color=c, lw=2, label=rf"$\xi_{{{name[3:]}}}$")
        ax.plot(t, np.array(r["MP_pred"]) * t, color=c, lw=1, ls=":")
    ax.set_xlabel("$t$")
    ax.set_ylabel(r"$t\,Z(t) = t\sum_j e^{-\lambda_j t}$")
    ax.set_title("Heat trace vs. Weyl term (dotted)", loc="left")
    ax.legend(fontsize=9, ncol=2)

    ax = axes[1]
    names = list(fine)
    x = np.arange(len(names))
    ax.bar(x - 0.2, [fine[n]["heat_lambda1"] for n in names], 0.4, color=BLUE, label=r"$\lambda_1$ (heat decay)")
    ax.bar(x + 0.2, [fine[n]["heat_lambda5"] for n in names], 0.4, color=MUTED, alpha=0.5,
           label=r"$\lambda_5$ (next mode)")
    ax.axhline(2, color=GREEN, lw=1.5)
    ax.set_xticks(x, [rf"$\xi_{{{n[3:]}}}$" for n in names])
    ax.set_ylabel("eigenvalue")
    ax.set_title(r"$\lambda_1$ from heat-flow decay", loc="left")
    ax.legend(fontsize=9, loc="upper right")

    ax = axes[2]
    ms = [r["m"] for r in fw]
    ax.plot(ms, [r["rho_focal"] for r in fw], "-o", color=RED, label=r"focal radius $\rho = 1/\kappa_{max}$")
    ax.plot(ms, [r["W_min"] for r in fw], "-s", color=BLUE, label=r"min. half-width $W$")
    ax.plot(ms, [r["pi_over_2(m+1)"] for r in fw], "--", color=MUTED, label=r"$\pi/2(m+1)$")
    ax.axhline(np.pi / 4, color=GREEN, lw=1, ls=":")
    ax.text(ms[-1], np.pi / 4 + 0.02, r"$\pi/4$", color=GREEN, ha="right")
    ax.set_xticks(ms, [rf"$\xi_{{{m},1}}$" for m in ms])
    ax.set_ylabel("distance in $\\mathbb{S}^3$")
    ax.set_ylim(0, 0.95)
    ax.set_title("Focal width of the two sides", loc="left")
    ax.legend(fontsize=8.5, loc="lower left")
    fig.text(0.06, -0.05, "Left/centre: benchmarks/yau_heat_kernel.jsonl (finest mesh per surface). "
             "Right: benchmarks/yau_focal_width.jsonl — each complementary side stays π/4-wide "
             "while the focal radius shrinks like 1/κ.", color=MUTED, fontsize=9)
    fig.savefig(OUT / "heat_and_focal.png")
    plt.close(fig)


# --------------------------------------------------------------------------- 8
def fig_hyperkahler_spectrum() -> None:
    """Sp(1)-isotypic low spectrum of two quaternionic minimal hypersurfaces in S^7."""
    rows = [r for r in load_jsonl("hyperkahler_checks.jsonl") if "low_spectrum" in r
            and r.get("lambda1_eq_n")]
    spin_col = {"0/2": GREEN, "1/2": BLUE, "2/2": ORANGE, "3/2": PURPLE}
    labels = {"clifford_S3xS3": r"$S^3(1/\sqrt{2})\times S^3(1/\sqrt{2})$"
              "\n(g = 2, exact quadrature)",
              "fkm_g4_21": "FKM g = 4, (m₁,m₂) = (2,1)\n(coarea Monte Carlo)"}
    fig, ax = plt.subplots(figsize=(9.5, 5))
    ax.axhspan(0, 6, color=RED, alpha=0.05, lw=0)
    ax.axhline(6, color=GREEN, lw=2, zorder=1)
    ax.text(1.62, 6.3, r"$\lambda_1 = n = 6$", color=GREEN, weight="bold")
    ax.text(1.62, 3, "spectral gap (0, 6):\nno eigenvalues", color=RED, alpha=0.7, fontsize=9)
    seen = set()
    for i, r in enumerate(rows):
        last_y = -10.0
        for c in r["low_spectrum"]:
            lam = c["lambda"]
            if lam > 33:
                continue
            x0 = i - 0.32
            for spin, cnt in sorted(c["spin_counts"].items()):
                dim = int(spin.split("/")[0]) + 1
                width = 0.64 * cnt / c["mult"]
                lab = f"spin {spin.replace('0/2', '0').replace('2/2', '1')}"
                ax.barh(lam, width, left=x0, height=0.55, color=spin_col.get(spin, MUTED),
                        label=lab if lab not in seen else None, alpha=0.9)
                seen.add(lab)
                if width > 0.12 and c["mult"] >= 4 and abs(lam - round(lam)) < 0.2:
                    ax.text(x0 + width / 2, lam + 0.45, f"{cnt // dim}×", ha="center",
                            fontsize=7, color=MUTED)
                x0 += width
            if lam - last_y > 1.0:
                ax.text(i + 0.36, lam, f"{abs(lam):.3f}  (×{c['mult']})", va="center",
                        fontsize=8, color=INK)
                last_y = lam
    ax.set_xticks(range(len(rows)), [labels.get(r["surface"], r["surface"]) for r in rows])
    ax.set_xlim(-0.6, len(rows) - 0.1)
    ax.set_ylim(-1, 33)
    ax.set_ylabel(r"Laplace eigenvalue $\lambda$")
    ax.grid(axis="x", visible=False)
    ax.legend(loc="upper left", ncol=4, fontsize=9)
    ax.set_title(r"Sp(1)-isotypic low spectrum of quaternionic minimal hypersurfaces in "
                 r"$\mathbb{S}^7$", loc="left")
    fig.text(0.06, -0.02, "Bar width = share of each Sp(1) spin in the eigenspace (Casimir "
             "4s(s+1)). λ₁ = 6 is spanned by the 8 coordinates (spin ½); the first invariant "
             "(spin 0) mode is at λ = 12.", color=MUTED, fontsize=8.5)
    fig.savefig(OUT / "hyperkahler_spectrum.png")
    plt.close(fig)


def fig_hyperkahler_hopf() -> None:
    """Quaternionic Hopf projection of the FKM (2,1) minimal hypersurface in S^7."""
    import sys
    sys.path.insert(0, str(ROOT / "numerics"))
    import hyperkahler_spectrum as hk

    def hopf(X):  # (q1, q2) -> (|q1|^2 - |q2|^2, 2 conj(q1) q2), constant on Sp(1)-orbits
        q1, q2 = X[:, :4], X[:, 4:]
        c1 = q1 * np.array([1, -1, -1, -1])
        return np.concatenate([((q1 ** 2).sum(1) - (q2 ** 2).sum(1))[:, None],
                               2 * hk.qmul(c1, q2)], 1)

    panels = []
    for E in (hk.L4[0], hk.R4[0]):
        X, nu, W, _ = hk.fkm_surface(E, -1 / 3, n_target=150000, seed=11)
        panels.append((X, hk.structure_angles(X, nu)))
    fig = plt.figure(figsize=(13, 4.8))
    specs = [(panels[0], "angle", r"$\theta_1^2+\theta_2^2+\theta_3^2$ on a non-invariant copy"),
             (panels[1], "angle", r"$\theta_1^2+\theta_2^2+\theta_3^2 \equiv 0$ (Sp(1)-invariant)"),
             (panels[1], "spin", r"spin-$\frac{1}{2}$ energy $x_1^2+x_{I1}^2+x_{J1}^2+x_{K1}^2$")]
    for i, ((X, th), kind, title) in enumerate(specs):
        ax = fig.add_subplot(1, 3, i + 1, projection="3d")
        Y = hopf(X)                                   # in S^4 subset R^5
        sl = np.abs(Y[:, 4]) < 0.04                   # equatorial S^3 slice
        Z = Y[sl, :4] / np.linalg.norm(Y[sl, :4], axis=1, keepdims=True)
        P = Z[:, :3] / (1.0001 - Z[:, 3:4])           # stereographic S^3 -> R^3
        keep = np.linalg.norm(P, axis=1) < 2.5
        if kind == "angle":
            col, cmap, lim = th[sl], "magma", (0, 1)
        else:  # |q1|^2: sum of squares of the spin-1/2 multiplet of x_1 (Sp(1)-invariant)
            col, cmap, lim = (X[sl, :4] ** 2).sum(1), "viridis", (0, 1)
        ax.scatter(*P[keep].T, c=col[keep], s=2.5, cmap=cmap, vmin=lim[0], vmax=lim[1],
                   alpha=0.85, linewidths=0)
        ax.set_box_aspect((1, 1, 1))
        ax.view_init(elev=24, azim=-58)
        ax.set_axis_off()
        ax.set_title(title, fontsize=10.5, color=INK)
    fig.suptitle(r"FKM $g=4$, $(m_1,m_2)=(2,1)$ minimal hypersurface $\Sigma^6\subset"
                 r"\mathbb{S}^7$ through the quaternionic Hopf map $\mathbb{S}^7\to"
                 r"\mathbb{S}^4$", x=0.04, ha="left", weight="bold", color=INK, fontsize=13)
    fig.text(0.04, 0.02, "Points of Σ mapped by (q₁,q₂) ↦ (|q₁|²−|q₂|², 2q̄₁q₂) and "
             "slice y₄ ≈ 0 of S⁴, projected stereographically to R³. Invariance under Sp(1) kills the structure "
             "angles θᵢ = ⟨ν, Iᵢx⟩ (Lean: sp1_invariant_angles_zero).", color=MUTED, fontsize=8.5)
    fig.savefig(OUT / "hyperkahler_hopf_projection.png")
    plt.close(fig)


# --------------------------------------------------------------------------- sheaf
def fig_sheaf_four_pillars() -> None:
    """2x2 summary of numerics/sheaf_four_pillars.py (run that script first)."""
    src = ROOT / "numerics" / "output" / "sheaf_four_pillars.json"
    if not src.exists():
        print(f"skip sheaf_four_pillars: {src.relative_to(ROOT)} missing")
        return
    rows = json.loads(src.read_text())
    cols = [BLUE, ORANGE, PURPLE, GREEN]
    names = [r["surface"].replace("xi_", r"$\xi_{") + ("}$" if "xi" in r["surface"] else "")
             for r in rows]
    fig, axs = plt.subplots(2, 2, figsize=(12, 8.6))

    ax = axs[0, 0]
    for r, c, nm in zip(rows, cols, names):
        e = r["symbol_energy"]
        ax.plot(range(len(e)), e, "o-", color=c, ms=4, label=nm)
    ax.axhline(2, color=GREEN, lw=1.5, ls="--")
    ax.set_xlabel("mode index $k$")
    ax.set_ylabel(r"$\langle|\xi|^2\rangle = \int|\nabla u_k|^2/\int u_k^2$")
    ax.set_title(r"1  Microlocal symbol energy  ($n=2$)")
    ax.legend()

    ax = axs[0, 1]
    x = np.arange(len(rows))
    ax.bar(x - 0.2, [r["gamma_reg_edges"] for r in rows], 0.4, color=BLUE,
           label=r"$\Gamma_{reg}$ (sign-changing edges)")
    ax.bar(x + 0.2, [r["gamma_sing_vertices"] for r in rows], 0.4, color=RED,
           label=r"$\Gamma_{sing}$ (near-critical nodal vertices)")
    for i, r in enumerate(rows):
        ax.text(i, r["gamma_reg_edges"] + 4, f"{r['nodal_domains']} domains",
                ha="center", color=INK, fontsize=10)
    ax.set_xticks(x, names)
    ax.set_title(r"2  Perverse nodal strata of $u_1$")
    ax.legend(loc="lower right")

    ax = axs[1, 0]
    for i, (r, c) in enumerate(zip(rows, cols)):
        ranks = [h["rank"] for h in r["hemispheres"]]
        ax.plot(np.arange(8) + 0.08 * (i - 1), ranks, "o", color=c, ms=7, label=names[i])
    ax.axhline(4, color=GREEN, lw=1.5, ls="--")
    ax.set_xticks(range(8), [f"$H_{h['a'] + 1}^{'+' if h['sign'] > 0 else '-'}$"
                             for h in rows[0]["hemispheres"]])
    ax.set_ylim(0, 5)
    ax.set_ylabel(r"rank of $\iota^*$ on $\Sigma\cap H_a^\pm$")
    ax.set_title(r"3  Čech hemisphere restriction rank ($n+2=4$)")
    ax.legend(loc="lower right")

    ax = axs[1, 1]
    w = 0.25
    for i, (r, c) in enumerate(zip(rows, cols)):
        sv = np.array(r["flux_singular_values"]) / r["area"]
        ax.bar(np.arange(4) + (i - 1) * w, sv, w, color=c, label=names[i])
    ax.set_xticks(range(4), [f"$s_{j + 1}$" for j in range(4)])
    ax.set_ylabel(r"singular values of $\int_\Sigma x_i\,\nu_j$ / area")
    ax.set_title("4  Verdier boundary flux pairing")
    txt = "\n".join(f"{nm}: Hessian defect / energy = "
                    f"{sum(r['hessian_defect']) / sum(r['coord_energy']):.2f}"
                    for nm, r in zip(names, rows))
    ax.text(0.98, 0.97, txt, transform=ax.transAxes, ha="right", va="top", fontsize=9,
            color=MUTED)
    ax.legend(loc="center right")

    fig.suptitle("Four-pillar sheaf framework: numerical cross-checks on minimal surfaces "
                 "in $S^3$", fontsize=14, weight="bold", color=INK)
    fig.tight_layout()
    fig.savefig(OUT / "sheaf_four_pillars.png")
    plt.close(fig)


def fig_frolicher_nijenhuis() -> None:
    src = ROOT / "numerics" / "output" / "frolicher_nijenhuis.json"
    if not src.exists():
        print(f"skip frolicher_nijenhuis_gap.png: run numerics/frolicher_nijenhuis.py first")
        return
    data = json.loads(src.read_text())
    tau = data["tau"]
    cols = {1: GREEN, 2: ORANGE, 3: BLUE, 4: PURPLE, 5: RED}
    fig, axes = plt.subplots(1, 3, figsize=(15, 4.6))

    ax = axes[0]
    ms = [r["m"] for r in tau]
    vals = [r["fn_torsion_L2sq_over_area"] for r in tau]
    for m, v in zip(ms, vals):
        if v > 1e-12:
            ax.bar(m, v, color=cols[m], width=0.62, zorder=3)
            ax.text(m, v * 1.25, f"{v:.3g}", ha="center", color=INK, fontsize=9)
    ax.set_yscale("log")
    ax.set_ylim(1, max(vals) * 8)
    ax.scatter([1], [1.25], marker="o", s=70, color=GREEN, zorder=4, clip_on=False)
    ax.text(1, 2.0, "0\n(Clifford,\n∇A = 0)", ha="center", color=GREEN, fontsize=9)
    ax.set_xticks(ms, [rf"$\tau_{{{m},1}}$" for m in ms])
    ax.set_ylabel(r"$\|\frac{1}{2}[A,A]_{FN}\|^2_{L^2}\,/\,|\Sigma|$")
    ax.set_title("(a) FN torsion of the shape operator", loc="left")
    ax.grid(axis="y", which="major")

    ax = axes[1]
    for name, rows in data["modes"].items():
        m = int(name.split("_")[1].split(",")[0])
        lam = np.array([q["lambda"] for q in rows])
        val = np.array([q["bracket_L2sq_over_f_L2sq"] for q in rows])
        val[val < 1e-9] = 0.0
        ax.scatter(lam, val, s=34, color=cols[m], edgecolor="white", lw=0.6, zorder=3,
                   label=(r"Clifford $\tau_{1,1}$" if m == 1 else rf"$\tau_{{{m},1}}$ (immersed)"))
    ax.axvline(2, color=GREEN, lw=1.2, ls="--", zorder=1)
    ax.axvline(1, color=RED, lw=1.0, ls=":", zorder=1)
    ax.set_yscale("symlog", linthresh=1)
    ax.set_ylim(-0.3, None)
    ax.set_xlabel(r"Laplace eigenvalue $\lambda$ of $f$")
    ax.set_ylabel(r"$\|[A,H_f]_{FN}\|^2\,/\,\|f\|^2$")
    ax.set_title(r"(b) mixed bracket $[A,H_f]_{FN}$ on low modes", loc="left")
    ax.text(2.1, 0.15, "Clifford coordinates:\n$[A,H_f] = 0$", color=GREEN, fontsize=8.5)
    ax.legend(frameon=False, fontsize=8.5, loc="upper left")

    ax = axes[2]
    c = np.logspace(-4, 0, 300)
    for name, rows in data["modes"].items():
        m = int(name.split("_")[1].split(",")[0])
        lam1 = rows[0]["lambda"]
        T = max(q["bracket_L2sq_over_f_L2sq"] for q in rows if abs(q["lambda"] - lam1) < 1e-6)
        T = 0.0 if T < 1e-9 else T
        ax.plot(c, np.maximum(2 - c * T, 0), color=cols[m], lw=2, zorder=3,
                label=rf"$\tau_{{{m},1}}$: $\hat T={T:.3g}$, $\lambda_1={lam1:.3f}$")
        ax.axhline(lam1, color=cols[m], lw=1, ls=(0, (2, 2)), zorder=2)
    ax.axhline(1, color=RED, lw=1.2, ls="--")
    ax.text(1.2e-4, 1.04, r"Choi–Wang $n/2 = 1$ (embedded only)", color=RED, fontsize=8.5)
    ax.text(1.2e-4, 2.04, r"$n = 2$", color=GREEN, fontsize=8.5)
    ax.set_xscale("log")
    ax.set_ylim(0, 2.35)
    ax.set_xlabel(r"assumed comparison constant $c$ in $D \leq c\,T\,E$")
    ax.set_ylabel(r"conditional bound $n - c\,\hat T$")
    ax.set_title(r"(c) conditional closure $\lambda_1 \geq n - c\,\hat T$", loc="left")
    ax.legend(frameon=False, fontsize=8, loc="lower left")

    fig.suptitle(r"Frölicher–Nijenhuis bracket on $\Omega^1(\Sigma, T\Sigma)$ for minimal "
                 r"surfaces in $\mathbb{S}^3$ ($n = 2$)", x=0.02, ha="left", weight="bold",
                 color=INK, fontsize=13)
    fig.text(0.02, -0.04,
             "Lawson τ_{m,k}: explicit minimal tori/Klein bottles, spectral discretization; only τ_{1,1} "
             "(Clifford) is embedded. Checked: H = 0, Codazzi, |½[A,A]|² = |A|²|∇A|² and the "
             "FN–Hessian identity (Lean: fn_bracket_shape_hessian) to ≤ 1e-9.\n"
             "Dashed lines in (c): measured λ₁. The improved Reilly inequality and D ≤ cTE are "
             "hypotheses of fn_gap_closure_conditional, not results; the bound reaches n only "
             "when T̂ = 0.", color=MUTED, fontsize=8.5)
    fig.tight_layout()
    fig.savefig(OUT / "frolicher_nijenhuis_gap.png")
    plt.close(fig)


def fig_calabi_yau_stenzel() -> None:
    rows = load_jsonl("calabi_yau_stenzel_checks.jsonl")
    sys.path.insert(0, str(ROOT / "numerics"))
    from calabi_yau_stenzel_spectrum import solve_stenzel

    cols = {1: GREEN, 2: ORANGE, 3: BLUE, 4: PURPLE}
    fig, axes = plt.subplots(2, 2, figsize=(13, 9.6))

    ax = axes[0, 0]
    sols = {m: solve_stenzel(m) for m in range(1, 5)}
    for m, s in sols.items():
        g, r = s["grid"][::25], s["cone_ratio"][::25]
        ax.plot(g, r, color=cols[m], lw=2, label=f"m = {m}  (T*S$^{{{m + 1}}}$)")
    ax.axhline(1, color=MUTED, ls="--", lw=1)
    ax.set_xlim(0, 12)
    ax.set_ylim(0, 1.08)
    ax.set_xlabel(r"$\tau$   ($\cosh\tau = |z|^2/\varepsilon^2$)")
    ax.set_ylabel(r"$F'(\tau)^{m+1} \,/\, \frac{c\,e^{m\tau}}{m\,2^m}$")
    ax.set_title("(a) Stenzel profile → Ricci-flat cone")
    ax.legend(frameon=False, loc="lower right")

    ax = axes[0, 1]
    for m, s in sols.items():
        dev = np.abs(s["ratios"] / np.median(s["ratios"]) - 1)
        ax.semilogy(s["taus"], np.maximum(dev, 1e-17), ".", ms=3, color=cols[m],
                    label=f"m = {m}")
    ax.axhline(1e-8, color=RED, ls=":", lw=1)
    ax.text(0.3, 1.6e-8, "tolerance 1e-8", color=RED, fontsize=9)
    ax.set_ylim(1e-17, 1e-6)
    ax.set_xlabel(r"$\tau$")
    ax.set_ylabel(r"$|\det(i\partial\bar\partial K) / |\Omega|^2 \,/\, \mathrm{median} - 1|$")
    ax.set_title("(b) Monge–Ampère ratio is constant (DOP853)")
    ax.legend(frameon=False, ncol=4, loc="upper right")

    ax = axes[1, 0]
    spec = {r["m"]: r for r in rows if r["check"] == "quadric_link_spectrum"}
    qcol = {0: GREEN, 1: BLUE, 2: ORANGE, 3: PURPLE}
    seen = set()
    for m, r in spec.items():
        for c in r["low_spectrum"][1:9]:
            q = int(round(c["abs_q"]))
            if abs(c["abs_q"] - q) > 0.05:
                continue
            lab = f"|q| = {q}" if q not in seen else None
            seen.add(q)
            ax.scatter(m + 0.12 * (q - 1.5), c["lambda"], s=18 + 4 * c["mult"],
                       color=qcol.get(q, MUTED), alpha=0.85, zorder=3, label=lab)
        ax.plot([m - 0.32, m + 0.32], [2 * m + 1] * 2, color=INK, lw=2)
        ax.plot([m - 0.32, m + 0.32], [4 * m] * 2, color=GREEN, lw=1.2, ls="--")
        ax.text(m + 0.34, 2 * m + 1, f"n={2 * m + 1}", va="center", fontsize=8.5, color=INK)
    ax.set_xticks([1, 2, 3])
    ax.set_xlim(0.5, 3.75)
    ax.set_xlabel("m   (Σ$^{2m+1}$ ⊂ S$^{2m+3}$)")
    ax.set_ylabel(r"eigenvalue of $\Delta_\Sigma$ (marker area ∝ multiplicity)")
    ax.set_title("(c) Link spectrum by Reeb charge: λ₁ = n, basic ≥ 4m")
    ax.legend(frameon=False, loc="upper left", fontsize=9)

    ax = axes[1, 1]
    geo = [r for r in rows if r["check"] == "quadric_link_geometry"]
    ms = np.array([r["m"] for r in geo])
    ax.bar(ms - 0.2, [r["normA_sq_mean"] for r in geo], 0.38, color=BLUE, zorder=3,
           label=r"computed $|A|^2$ (= 4m)")
    ax.bar(ms + 0.2, [r["normA_sq_claimed_3n"] for r in geo], 0.38, color=GRID, zorder=3,
           edgecolor=RED, hatch="//", label=r"hypersurface formula $3n$ (does not apply)")
    for r in geo:
        ax.text(r["m"] - 0.2, r["normA_sq_mean"] + 0.4, f"{r['normA_sq_mean']:.0f}",
                ha="center", fontsize=9, color=INK)
        ax.text(r["m"] + 0.2, r["normA_sq_claimed_3n"] + 0.4, f"{r['normA_sq_claimed_3n']}",
                ha="center", fontsize=9, color=RED)
        ax.text(r["m"], -3.2, f"Ric: {r['eta_einstein'][0]}, {r['eta_einstein'][1]}",
                ha="center", fontsize=8.5, color=MUTED)
    ax.set_xticks([1, 2, 3])
    ax.set_ylim(-4.5, 25)
    ax.axhline(0, color=MUTED, lw=0.8)
    ax.set_xlabel("m")
    ax.set_ylabel(r"$|A|^2$")
    ax.set_title(r"(d) Second fundamental form; $\eta$-Einstein, not Einstein")
    ax.legend(frameon=False, loc="upper left", fontsize=9)

    fig.text(0.01, -0.02,
             "Stenzel ODE ((F')^{m+1})' = c sinh^m τ, DOP853 rtol 1e-13 / atol 1e-15, 50,000 "
             "grid points. Link spectrum: exact Δ_Σ matrix on degree ≤ 4 polynomials from "
             "250,000 Haar samples (Lean: GMT/CalabiYauStenzelConifold).", color=MUTED,
             fontsize=8.5)
    fig.tight_layout()
    fig.savefig(OUT / "calabi_yau_stenzel_spectrum.png")
    plt.close(fig)


def main() -> None:
    OUT.mkdir(parents=True, exist_ok=True)
    if len(sys.argv) > 1:  # e.g. `make_figures.py frolicher_nijenhuis` draws only that figure
        for name in sys.argv[1:]:
            globals()[f"fig_{name}"]()
        return
    fig_roadmap()
    fig_lawson_lambda1()
    fig_lawson_spectrum()
    fig_clifford()
    fig_clifford_torus()
    fig_convergence()
    fig_heat_and_focal()
    fig_hyperkahler_spectrum()
    fig_hyperkahler_hopf()
    fig_frolicher_nijenhuis()
    fig_sheaf_four_pillars()
    fig_calabi_yau_stenzel()
    for p in sorted(OUT.glob("*.png")):
        print(p.relative_to(ROOT))


if __name__ == "__main__":
    main()
