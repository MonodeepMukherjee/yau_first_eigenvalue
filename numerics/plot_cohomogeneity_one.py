"""Figure for the cohomogeneity-one attack -> visuals_cohom1/profile_curves.png.

Profile curves of O(2) x O(2)-invariant minimal hypersurfaces of S^4 in the quarter
r1, r2 >= 0 of S^2, seen in stereographic projection from -(1, 1, 0)/sqrt 2, coloured by the sign
of the lowest non-constant invariant eigenfunction.
Usage: python3 numerics/plot_cohomogeneity_one.py    (a few seconds)
"""
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import cohomogeneity_one as C  # noqa: E402  (sets the thread count)
import matplotlib  # noqa: E402
matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402
from matplotlib.collections import LineCollection  # noqa: E402
from matplotlib.lines import Line2D  # noqa: E402

VIS = C.ROOT / "visuals_cohom1"
INK, MUTED, AXIS, WASH = "#191919", "#666666", "#c2c2c2", "#f9f9f9"
PLUS, MINUS = "#257de0", "#ec4647"
plt.rcParams.update({"font.family": ["Inter", "DejaVu Sans"], "text.color": INK,
                     "figure.facecolor": "white", "savefig.facecolor": "white"})


def project(p):
    """(r1, r2, z) -> plane; great circles through (1, 1, 0) become lines."""
    d = 1 + (p[0] + p[1]) / np.sqrt(2)
    return np.array([(p[0] - p[1]) / np.sqrt(2), p[2]]) / d


def panel(ax, c, title, note):
    t = np.linspace(-np.pi / 2, np.pi / 2, 200)
    side = project(np.array([np.cos(t), 0 * t, np.sin(t)]))
    ax.fill(np.r_[side[0], -side[0, ::-1]], np.r_[side[1], side[1, ::-1]], fc=WASH, ec=AXIS, lw=1)
    w = side[0].max()
    ax.plot([-w, w], [0, 0], color=MUTED, lw=1.5, dashes=(4, 2.7), zorder=1)
    lam, x, U = C.spectrum(c)
    s = np.linspace(0, c.L, 3000)
    u = np.interp(s, x, U[:, 1])
    u = u * np.sign(u[np.argmax(np.abs(c(s)[2]))] * c(s)[2][np.argmax(np.abs(c(s)[2]))])
    P = project(c(s)[:3]).T
    col = np.where((u[:-1] + u[1:]) > 0, PLUS, MINUS)
    ax.add_collection(LineCollection(np.stack([P[:-1], P[1:]], 1), colors=col, lw=2.4,
                                     capstyle="round", zorder=3))
    z = c(s)[2]
    k = np.where(z[1:-1] * z[2:] < 0)[0] + 1
    if c.closed:  # starts on z = 0
        k = np.array([0, np.argmin(np.abs(s - c.sA))])
    small = np.abs(u[k]) < 1e-2 * np.abs(u).max()
    for i, zero in zip(k, small):
        ax.plot(*P[i], "o", ms=9, mec="white", mew=1.6, zorder=4,
                color=INK if zero else PLUS if u[i] > 0 else MINUS)
    ax.set(xlim=(-0.47, 0.47), ylim=(-1.04, 1.04), aspect="equal")
    ax.axis("off")
    ax.text(0, 1.29, title, ha="center", fontsize=12.5, weight="bold")
    ax.text(0, 1.10, note, ha="center", fontsize=10.5, color=MUTED, linespacing=1.45)
    return lam[1]


def main():
    VIS.mkdir(exist_ok=True)
    m = (1, 1)
    arc = C.find_arcs(m, "P", 1, np.arange(1.4, 1.8, 0.1))[0]
    bad = C.find_arcs(m, "P", 2, np.arange(0.1, 0.4, 0.1))[0]
    tori = {C.embedded(c): c for c in C.find_tori(m, C.torus_range(m))}
    fig, ax = plt.subplots(1, 4, figsize=(12.6, 7.9))
    fig.subplots_adjust(left=0.02, right=0.98, top=0.765, bottom=0.085, wspace=0.12)
    lams = [panel(ax[0], arc, "Embedded sphere S³", "crosses z = 0 once\nλ₁ = 3 = n"),
            panel(ax[1], tori[True], "Embedded torus S¹×S¹×S¹",
                  "crosses z = 0 twice, r₁ = r₂ twice\nλ₁ = 3 = n"),
            panel(ax[2], bad, "Immersed sphere S³", "crosses z = 0 three times\nλ₁ = 0.18 < n"),
            panel(ax[3], tori[False], "Immersed torus S¹×S¹×S¹",
                  "crosses z = 0 twice, r₁ = r₂ six times\nλ₁ = 0.18 < n")]
    assert np.allclose(lams, [3, 3, 0.18, 0.18], atol=5e-3), lams
    a = ax[0]
    a.text(-0.45, 0.03, "z = 0", fontsize=9.5, color=MUTED, ha="right")
    a.text(-0.40, -0.62, "r₁ = 0", fontsize=9.5, color=MUTED, ha="center")
    a.text(0.40, -0.62, "r₂ = 0", fontsize=9.5, color=MUTED, ha="center")
    fig.text(0.03, 0.952, "Below λ = n, an eigenfunction has to take both signs on the equator "
             "z = 0", fontsize=16, weight="bold")
    fig.text(0.03, 0.917, "Profile curves of O(2)×O(2)-invariant minimal hypersurfaces of S⁴ "
             "(n = 3) and the sign of the lowest non-constant invariant eigenfunction u",
             fontsize=11, color=MUTED)
    fig.legend(handles=[
        Line2D([], [], color=PLUS, lw=2.4, label="u > 0"),
        Line2D([], [], color=MINUS, lw=2.4, label="u < 0"),
        Line2D([], [], color=INK, marker="o", ls="", ms=8, label="u = 0 on the equator"),
        Line2D([], [], color=PLUS, marker="o", ls="", ms=8, label="u > 0 on the equator"),
        Line2D([], [], color=MINUS, marker="o", ls="", ms=8, label="u < 0 on the equator")],
        loc="lower center", ncol=5, frameon=False, fontsize=10.5, labelcolor=MUTED,
        columnspacing=2.2, handletextpad=0.7)
    fig.savefig(VIS / "profile_curves.png", dpi=200)


if __name__ == "__main__":
    main()
