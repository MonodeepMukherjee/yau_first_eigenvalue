"""Figures for docs/REGGE_CALCULUS_ATTACK.md, from benchmarks/regge_yau.json."""
import json
import math
import os
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402
from matplotlib.colors import LinearSegmentedColormap, TwoSlopeNorm  # noqa: E402
from mpl_toolkits.mplot3d.art3d import Poly3DCollection  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "numerics"))
import regge_yau_attack as ry  # noqa: E402

BLUE, ORANGE, AQUA, INK, MUTED = "#257de0", "#f47230", "#00b894", "#191919", "#666666"
plt.rcParams.update({"font.size": 10, "axes.spines.top": False, "axes.spines.right": False,
                     "axes.edgecolor": "#bbbbbb", "xtick.color": MUTED, "ytick.color": MUTED,
                     "axes.labelcolor": MUTED, "text.color": INK, "axes.titlelocation": "left",
                     "axes.titlesize": 11, "axes.titleweight": "bold"})
TEX = {"equator S2": r"equator $S^2$", "Clifford": "Clifford torus", "xi_2,1": r"$\xi_{2,1}$",
       "xi_3,1": r"$\xi_{3,1}$", "xi_2,2": r"$\xi_{2,2}$",
       "tau_3,1 (immersed)": r"$\tau_{3,1}$ (immersed)"}


def stereo(X):
    P = np.random.default_rng(0).standard_normal((4000, 4))
    P /= np.linalg.norm(P, axis=1, keepdims=True)
    p = P[(P @ X.T).max(1).argmin()]
    B = np.linalg.svd(p[None])[2][1:]
    return (X @ B.T) / (1 - X @ p)[:, None]


def surfaces():
    cmap = LinearSegmentedColormap.from_list("k", ["#0d4f9e", BLUE, "#ececec", "#f7a779", ORANGE])
    norm = TwoSlopeNorm(0, -4, 1)
    fig = plt.figure(figsize=(12, 9.6))
    fig.subplots_adjust(left=0, right=.86, bottom=0, top=.93, wspace=0, hspace=.02)
    names = ["Clifford", "xi_2,1", "xi_2,2", "tau_3,1 (immersed)"]
    for i, name in enumerate(names):
        X, F = ry.SURFACES[name][0](8)
        R = ry.Regge(F, len(X))
        q = R.lengths2(X)
        K = R.deficits(q) / R.dual_areas(q)
        Y = stereo(X)
        P = Y[F]
        n = np.cross(P[:, 1] - P[:, 0], P[:, 2] - P[:, 0])
        n /= np.linalg.norm(n, axis=1, keepdims=True)
        shade = 0.72 + 0.28 * np.abs(n @ np.array([.4, -.5, .77]))
        col = cmap(norm(K[F].mean(1)))
        col[:, :3] *= shade[:, None]
        ax = fig.add_subplot(2, 2, i + 1, projection="3d")
        ax.add_collection3d(Poly3DCollection(P, facecolors=col, edgecolors=(0, 0, 0, .35),
                                             linewidths=.25))
        c, r = (Y.max(0) + Y.min(0)) / 2, np.ptp(Y, axis=0).max() / 2
        z = .8 if name == "Clifford" else .62
        for f, m in zip((ax.set_xlim, ax.set_ylim, ax.set_zlim), c):
            f(m - z * r, m + z * r)
        ax.set_box_aspect((1, 1, 1))
        ax.view_init(32, -55)
        ax.set_axis_off()
        lam = D["surfaces"][name]["lambda1_extrapolated"]
        ax.set_title(f"{TEX[name]}: genus {D['surfaces'][name]['genus']}, "
                     rf"$\lambda_1\approx{lam:.3f}$", y=.97, loc="center")
    cb = fig.colorbar(plt.cm.ScalarMappable(norm, cmap), cax=fig.add_axes([.89, .25, .018, .45]),
                      extend="min", ticks=[-4, -3, -2, -1, 0, 1])
    cb.set_label("curvature = deficit angle / dual area")
    cb.outline.set_visible(False)
    fig.suptitle("Minimal surfaces of $S^3$ as Regge manifolds (stereographic projection)",
                 fontsize=14, fontweight="bold", y=.97)
    fig.savefig(os.path.join(OUT, "regge_deficit_surfaces.png"), dpi=200, bbox_inches="tight",
                facecolor="white")


def attack():
    fig, axs = plt.subplots(2, 2, figsize=(13, 9.4))
    S = D["surfaces"]
    ax = axs[0, 0]
    for i, (k, r) in enumerate(S.items()):
        y, c = len(S) - i, BLUE if r["embedded"] else ORANGE
        v = r["lambda1_extrapolated"]
        ax.plot(v, y, "o", color=c, ms=9)
        ax.annotate(f"{v:.3f}", (v, y), xytext=(-10 if v > 1 else 10, 0), va="center",
                    textcoords="offset points", ha="right" if v > 1 else "left")
    ax.axvline(2, color=MUTED, lw=1, ls="--")
    ax.set_yticks(range(len(S), 0, -1), [TEX[k] for k in S], color=INK)
    ax.set(xlim=(0, 2.3), ylim=(.4, len(S) + .6), xlabel=r"$\lambda_1$ (extrapolated in $h^2$)")
    ax.set_title("A. Embedded surfaces sit at 2; the immersed torus does not")

    ax = axs[0, 1]
    for k, r in S.items():
        c = BLUE if r["embedded"] else ORANGE
        h = [x["h"] for x in r["levels"]]
        ax.loglog(h, [x["stress_M"] for x in r["levels"]], "o-", color=c, lw=2, ms=6)
        ax.loglog(h, [x["stress_K"] for x in r["levels"]], "s", color=c, ms=6, mfc="white")
    ax.plot([], [], "o-", color=MUTED, label=r"mass part: $O(h^2)$")
    ax.plot([], [], "s", color=MUTED, mfc="white", label="Dirichlet part: rounding error")
    ax.plot([], [], "-", color=BLUE, lw=4, label="embedded")
    ax.plot([], [], "-", color=ORANGE, lw=4, label=r"immersed $\tau_{3,1}$")
    ax.set(ylim=(1e-16, 1), xlabel="mean edge length $h$", ylabel="relative residual")
    ax.set_xticks([.06, .1, .2], ["0.06", "0.1", "0.2"])
    ax.minorticks_off()
    ax.legend(frameon=False, loc="center left", fontsize=9)
    ax.set_title("B. Coordinate Regge stress vanishes for both kinds")

    col = {"Clifford": BLUE, "tau_3,1 (immersed)": ORANGE, "xi_2,1": AQUA}
    for ax, mode in ((axs[1, 0], "conformal"), (axs[1, 1], "all")):
        for k, c in col.items():
            r = D["ascent"][f"{k}|{mode}"]
            y = np.array(r["history"])
            ax.plot(y, color=c, lw=2, label=TEX[k])
            ax.plot(len(y) - 1, r["end_refined"], "D", color=c, ms=8, mec="white")
        ax.plot([], [], "D", color=MUTED, label="end metric, refined")
        ax.set(xlabel="ascent step", ylabel=r"$\lambda_1\cdot$Area", xlim=(-2, 135))
    ax = axs[1, 0]
    ax.axhline(4 * math.pi ** 2, color=MUTED, lw=1, ls="--")
    ax.text(134, 4 * math.pi ** 2 - .25, r"$4\pi^2$", ha="right", va="top", color=MUTED)
    ax.set_ylim(31, 47)
    ax.legend(frameon=False, ncol=2, fontsize=9, loc="upper left")
    ax.set_title("C. Conformal ascent: large gain only for the immersed torus")
    ax = axs[1, 1]
    ax.axhline(8 * math.pi ** 2 / math.sqrt(3), color=MUTED, lw=1, ls="--")
    ax.text(0, 45.95, r"torus maximum $8\pi^2/\sqrt{3}$", ha="left", va="bottom", color=MUTED)
    ax.set_ylim(31, 49)
    ax.legend(frameon=False, fontsize=9, loc="lower right")
    ax.set_title("D. General ascent: all three surfaces gain")
    fig.tight_layout(h_pad=2.5, w_pad=2.5)
    fig.savefig(os.path.join(OUT, "regge_yau_attack.png"), dpi=200, facecolor="white")


if __name__ == "__main__":
    OUT = os.path.join(ROOT, "docs/figures")
    with open(os.path.join(ROOT, "benchmarks/regge_yau.json")) as fh:
        D = json.load(fh)
    {"surfaces": surfaces, "attack": attack}[sys.argv[1]]()
