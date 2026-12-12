"""Generate the README figures from the checked-in benchmark data.

Usage (from the repo root):
    python3 numerics/make_figures.py

Writes PNGs to docs/figures/. Requires numpy and matplotlib.
"""
from __future__ import annotations

import json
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


def main() -> None:
    OUT.mkdir(parents=True, exist_ok=True)
    fig_roadmap()
    fig_lawson_lambda1()
    fig_lawson_spectrum()
    fig_clifford()
    for p in sorted(OUT.glob("*.png")):
        print(p.relative_to(ROOT))


if __name__ == "__main__":
    main()
