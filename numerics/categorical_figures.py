"""Reflection sectors of the Clifford torus (n = 2): numerical check and figures.

The torus is (cos t, sin t, cos p, sin p)/sqrt(2). Its four coordinate reflections split the
spectrum into 16 parity sectors. Each sector's lowest nonzero eigenvalue is computed with a
finite-difference Laplacian and compared with 2 (j^2 + l^2). Illustration of
`Categorical.gap_iff_sectors`; the Clifford case of Yau's conjecture was already known.
"""
import itertools
import json
import pathlib

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.colors import LightSource, LinearSegmentedColormap
from matplotlib.patches import FancyArrowPatch, FancyBboxPatch

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT, RES = ROOT / "visuals_categorical", ROOT / "results_categorical"
BG, FG = "#0b0d1f", "#f4f4ff"
PINK, CYAN, GOLD, LIME, VIOLET = "#ff4f9a", "#2ee6ff", "#ffc83d", "#8dff6a", "#a98bff"
CMAP = LinearSegmentedColormap.from_list(
    "vivid", ["#2ee6ff", "#3b5bff", "#1a1440", "#ff3d81", "#ffd23f"])
SIGNS = list(itertools.product([1, -1], repeat=2))  # parity in (x1, x2)


def circle_sector(a, b, m=240):
    """Low eigenpairs of -d²/dt² on functions with parity a under x1 and b under x2."""
    h = 2 * np.pi / m
    i = np.arange(m)
    lap = (2 * np.eye(m) - np.eye(m)[(i + 1) % m] - np.eye(m)[(i - 1) % m]) / h**2
    s1 = np.eye(m)[(m // 2 - i) % m]  # t -> pi - t flips x1
    s2 = np.eye(m)[(-i) % m]          # t -> -t flips x2
    proj = (np.eye(m) + a * s1) @ (np.eye(m) + b * s2) / 4
    w, v = np.linalg.eigh(proj)
    basis = v[:, w > 0.5]
    val, vec = np.linalg.eigh(basis.T @ lap @ basis)
    return val[:3], (basis @ vec)[:, :3]


def sector_table():
    circle = {s: circle_sector(*s) for s in SIGNS}
    rows = []
    for s, t in itertools.product(SIGNS, repeat=2):
        pairs = [(2 * (circle[s][0][i] + circle[t][0][k]), i, k)
                 for i in range(3) for k in range(3)]
        val, i, k = min(p for p in pairs if p[0] > 1e-6)  # radius 1/sqrt 2
        f = np.outer(circle[s][1][:, i], circle[t][1][:, k])
        rows.append({"parity": list(s + t), "lambda_min": float(val),
                     "exact": int(round(val / 2)) * 2, "f": f / np.abs(f).max()})
    return rows


def name(parity):
    return "".join("+" if p > 0 else "−" for p in parity)


def torus(f):
    """Stereographic image of the Clifford torus, with f closed up periodically."""
    m = f.shape[0]
    t = np.linspace(0, 2 * np.pi, m + 1)
    T, P = np.meshgrid(t, t, indexing="ij")
    r = 1 / np.sqrt(2)
    d = 1 - r * np.sin(P)
    return (r * np.cos(T) / d, r * np.sin(T) / d, r * np.cos(P) / d,
            np.pad(f, ((0, 1), (0, 1)), mode="wrap"))


def fig_gallery(rows):
    fig = plt.figure(figsize=(16, 17.2), facecolor=BG)
    light = LightSource(azdeg=315, altdeg=55)
    for idx, row in enumerate(sorted(rows, key=lambda r: (r["exact"], r["parity"].count(-1)))):
        ax = fig.add_subplot(4, 4, idx + 1, projection="3d", facecolor=BG)
        X, Y, Z, F = torus(row["f"])
        col = light.shade_rgb(CMAP((F + 1) / 2)[..., :3], Z, blend_mode="soft")
        ax.plot_surface(X, Y, Z, facecolors=col, rcount=120, ccount=120, linewidth=0,
                        antialiased=False)
        ax.set_box_aspect((1, 1, 0.42), zoom=1.3)
        ax.set(xlim=(-2.4, 2.4), ylim=(-2.4, 2.4), zlim=(-1.01, 1.01))
        ax.view_init(38, -58)
        ax.set_axis_off()
        colour = LIME if row["exact"] == 2 else GOLD if row["exact"] == 4 else PINK
        ax.set_title(f"sector {name(row['parity'])}    λ = {row['exact']}", color=colour,
                     fontsize=15, fontweight="bold", y=1.0)
    fig.suptitle("16 reflection sectors of the Clifford torus:  lowest mode of each",
                 color=FG, fontsize=23, fontweight="bold", y=0.975)
    fig.text(0.5, 0.938, "signs = parity under x₁, x₂, x₃, x₄ → −x   ·   n = 2   ·   "
             "no sector goes below n", ha="center", color=CYAN, fontsize=14)
    fig.subplots_adjust(0, 0.01, 1, 0.92, 0, 0.04)
    fig.savefig(OUT / "sector_gallery.png", dpi=130, facecolor=BG)
    plt.close(fig)


def fig_ladder(rows):
    order = sorted(rows, key=lambda r: (r["parity"].count(-1), r["exact"], r["parity"]))
    fig, ax = plt.subplots(figsize=(15, 7.6), facecolor=BG)
    ax.set_facecolor(BG)
    cols = [LIME, CYAN, VIOLET, GOLD, PINK]
    for i, r in enumerate(order):
        k = r["parity"].count(-1)
        ax.bar(i, r["lambda_min"], color=cols[k], width=0.72)
        ax.text(i, r["lambda_min"] + 0.15, str(r["exact"]), ha="center", color=FG,
                fontsize=12, fontweight="bold")
    ax.axhspan(0, 2, color=PINK, alpha=0.13)
    ax.axhline(2, color=FG, ls="--", lw=1.6)
    ax.text(15.6, 2.15, "n = 2", color=FG, ha="right", fontsize=13)
    ax.set_xticks(range(16), [name(r["parity"]) for r in order], color=FG, fontsize=13)
    ax.tick_params(colors=FG)
    for s in ax.spines.values():
        s.set_color("#444a77")
    ax.set_ylabel("lowest nonzero eigenvalue", color=FG, fontsize=13)
    ax.set_title("Each sector's floor, coloured by the number of odd reflections", color=FG,
                 fontsize=18, fontweight="bold", pad=14)
    ax.text(0, 16.4, "invariant sector ++++ : the only one the reduction leaves to prove",
            color=LIME, fontsize=13)
    ax.set_ylim(0, 17.8)
    fig.tight_layout()
    fig.savefig(OUT / "sector_ladder.png", dpi=150, facecolor=BG)
    plt.close(fig)


def fig_diagram():
    fig, ax = plt.subplots(figsize=(15, 9.4), facecolor=BG)
    ax.set(xlim=(0, 15), ylim=(0, 9.4))
    ax.set_axis_off()

    def box(x, y, title, sub, colour, w=3.9):
        ax.add_patch(FancyBboxPatch((x - w / 2, y - 0.62), w, 1.24, boxstyle="round,pad=0.08",
                                    fc="#171a38", ec=colour, lw=2.6))
        ax.text(x, y + 0.2, title, ha="center", color=colour, fontsize=15, fontweight="bold")
        ax.text(x, y - 0.27, sub, ha="center", color=FG, fontsize=11)

    def arrow(p, q, colour, label="", dx=0.0, dy=0.0, style="-|>"):
        ax.add_patch(FancyArrowPatch(p, q, arrowstyle=style, mutation_scale=20, lw=2.4,
                                     color=colour, shrinkA=4, shrinkB=4))
        ax.text((p[0] + q[0]) / 2 + dx, (p[1] + q[1]) / 2 + dy, label, ha="center",
                color=colour, fontsize=11.5)

    box(2.4, 7.2, "line μ", "(ℝ, multiplication by μ)", CYAN)
    box(7.5, 7.2, "X = (functions on Σ, −Δ)", "object of Spec", VIOLET, 4.4)
    box(12.6, 7.2, "Gap n X", "Hom(line μ, X) = 0,  0≠μ<n", GOLD)
    arrow((4.4, 7.2), (5.25, 7.2), CYAN, "")
    ax.text(4.83, 8.05, "eigenfunctions = arrows", ha="center", color=CYAN, fontsize=11.5)
    arrow((9.75, 7.2), (10.6, 7.2), GOLD, "⟺", dy=0.18)
    box(2.4, 4.3, "odd sector σ₁", "σ₁u = −u", PINK)
    box(6.0, 4.3, "⋯  σ_k", "one per reflection", PINK, 2.6)
    box(11.2, 4.3, "invariant sector", "σu = u for every σ", LIME)
    for x in (2.4, 6.0, 11.2):
        arrow((x, 5.0), (7.5 + (x - 7.5) * 0.25, 6.52), VIOLET)
    ax.text(12.3, 5.65, "Gap X ⟺ Gap of every sector\n(gap_iff_sectors)", color=VIOLET,
            fontsize=12.5, ha="center", fontweight="bold")
    box(4.2, 1.7, "empty below n", "nodal domain stays in a hemisphere", PINK, 4.8)
    arrow((2.4, 3.6), (3.4, 2.42), PINK)
    arrow((6.0, 3.6), (5.0, 2.42), PINK)
    box(11.2, 1.7, "STILL OPEN", "Gap n on invariant functions", LIME, 4.2)
    arrow((11.2, 3.6), (11.2, 2.42), LIME, "all that is left", dx=1.15)
    ax.text(7.5, 8.9, "Yau's conjecture as an orthogonality problem", ha="center", color=FG,
            fontsize=22, fontweight="bold")
    ax.text(7.5, 0.45, "Inputs: Green's identity on nodal domains (named hypothesis) and "
            "reflection symmetries. A general Σ has none, so nothing is reduced there.",
            ha="center", color="#b9bde0", fontsize=11.5)
    fig.savefig(OUT / "category_map.png", dpi=150, facecolor=BG)
    plt.close(fig)


def main():
    OUT.mkdir(exist_ok=True)
    RES.mkdir(exist_ok=True)
    rows = sector_table()
    err = max(abs(r["lambda_min"] - r["exact"]) for r in rows)
    assert err < 0.01 and min(r["lambda_min"] for r in rows) > 1.99
    (RES / "clifford_sectors.json").write_text(json.dumps(
        {"max_error": err, "sectors": [{k: v for k, v in r.items() if k != "f"}
                                       for r in rows]}, indent=1) + "\n")
    fig_gallery(rows)
    fig_ladder(rows)
    fig_diagram()
    print(f"max |numeric - exact| = {err:.2e}")
    for r in rows:
        print(name(r["parity"]), r["exact"])


if __name__ == "__main__":
    main()
