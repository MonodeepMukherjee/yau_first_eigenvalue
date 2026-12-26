"""Picture of the mirror test and the criterion (7680 x 4320 pixels): visuals_gluing/15_chiral_gap_8k.png.

    python3 numerics/chiral_gap.py && python3 numerics/chiral_figures.py
"""
import json

import chiral_gap as cg
import gluing_figures as gf
import hessian_resonance as hr
import matplotlib.pyplot as plt
import numpy as np
from gluing_figures import AQUA, BG, BLUE, DIM, INK, canvas, style

PINK = "#ff2e88"


def disk(ax, g, A, bins=150):
    """Density of the image on S^2 modulo +-1, in the equal-area projection along the main axis, relative to the mean."""
    w, V = np.linalg.eigh((g * A[:, None]).T @ g)
    y = g @ V[:, [0, 1, 2]]
    y = y * np.where(y[:, 2:] < 0, -1, 1)
    r = np.sqrt(2 * (1 - y[:, 2:]) / np.maximum((y[:, :2] ** 2).sum(1, keepdims=True), 1e-12)) / np.sqrt(2)
    u = y[:, :2] * r
    H, e, _ = np.histogram2d(u[:, 0], u[:, 1], bins=bins, range=[[-1, 1]] * 2, weights=A / A.sum())
    from scipy.ndimage import gaussian_filter
    H = gaussian_filter(H, 1.6) * np.pi / (2 / bins) ** 2
    im = ax.imshow(np.log2(np.maximum(H.T, 2.0 ** -4)), extent=(-1, 1, -1, 1), origin="lower", cmap="magma", vmin=-4, vmax=4, interpolation="bicubic")
    c = plt.Circle((0, 0), 1, transform=ax.transData, facecolor="none", edgecolor=INK, lw=3)
    ax.add_patch(c)
    im.set_clip_path(c)
    ax.set(xlim=(-1.02, 1.02), ylim=(-1.02, 1.02), xticks=[], yticks=[])
    ax.axis("off")
    return im, w / w.sum()


def main():
    R = json.loads((hr.OUT / "chiral_gap.json").read_text())
    E = json.loads((hr.OUT / "even_gap.json").read_text())["surfaces"]
    fig = canvas("No mirror, and the Hessian criterion still holds",
                 "A mirror would exchange the left and the right Gauss map, so both images would agree up to a rotation. "
                 "The criterion fails only where the next eigenvalue is close to 2.")
    for row, (job, t1, t2) in enumerate(((("glued", 4, 1, 1, 8), "4 Clifford tori, desingularized", "genus 49: no mirror"),
                                         (("glued", 2, 1, -1, 20), "Lawson ξ₃ˌ₃", "genus 9: has mirrors"))):
        X, T, *_ = cg.mesh(*job)
        l, r, A = cg.gauss(X, T)
        y = 0.50 - 0.39 * row
        fig.text(0.02, y + 0.365, t1 + ", " + t2, fontsize=34, va="center")
        for col, g in enumerate((l, r)):
            ax = fig.add_axes([0.02 + 0.215 * col, y, 0.195, 0.195 * 16 / 9])
            im, w = disk(ax, g, A)
            fig.text(0.02 + 0.215 * col, y + 0.012, ("left", "right")[col], fontsize=30, color=DIM)
            fig.text(0.205 + 0.215 * col, y + 0.04, "\n".join(f"{q:.2f}" for q in w[::-1]), fontsize=25, color=DIM, ha="left", va="center")
    cax = fig.add_axes([0.10, 0.062, 0.25, 0.012])
    cb = fig.colorbar(im, cax=cax, orientation="horizontal", ticks=[-4, 0, 4])
    cb.ax.set_xticklabels(["≤ 1/16", "mean density", "≥ 16 ×"], fontsize=26, color=DIM)
    cb.outline.set_visible(False)
    a = fig.add_axes([0.55, 0.13, 0.42, 0.68])
    a.axhspan(1, 2, color=PINK, alpha=0.10, lw=0)
    a.axhline(2, color=INK, lw=4, ls=(0, (6, 6)))
    t = np.array([2, 5])
    a.plot(t, 2 * t - 2, color=DIM, lw=4)
    a.text(3.42, 5.12, "upper bound 2λ − 2", fontsize=28, color=DIM, rotation=np.degrees(np.arctan2(2 * 0.68 / 6.8 * 9, 0.42 / 2.8 * 16)), ha="center")
    has = lambda r: np.allclose(r["left"], r["right"], atol=0.02)
    old = {(r["kind"], *r["p"][:-1]): r for r in sorted(E, key=lambda r: r["p"][-1]) if r["kind"] != "crossed"}
    M = [(r["all"]["lam"], r["all"]["kappa"], k) for k, r in old.items()]
    N = {}
    for r in sorted(R, key=lambda r: r["p"][-1]):
        if r["kind"] == "glued" and not has(r):
            N[tuple(r["p"][:3])] = (r["lam"][0], r["kappa"])
    a.scatter(*zip(*[m[:2] for m in M]), s=1300, color=BLUE, edgecolor=BG, lw=4, zorder=3, label="with mirrors")
    a.scatter(*zip(*N.values()), s=1300, color=AQUA, marker="D", edgecolor=BG, lw=4, zorder=4, label=f"no mirror ({len(N)} surfaces)")
    for x, y, k in M:
        if k in (("xi", 1, 2), ("xi", 1, 5), ("xi", 1, 24)):
            a.text(x + 0.06, y - 0.05, f"ξ₁ˌ{str(k[2]).translate(str.maketrans('0123456789', '₀₁₂₃₄₅₆₇₈₉'))}", fontsize=30, va="top")
    a.text(4.95, 1.5, "criterion fails", fontsize=30, ha="right", va="center")
    style(a, "next eigenvalue after the coordinates", "min T / W over all densities")
    a.set(xlim=(2, 5), ylim=(1, 8), xticks=[2, 3, 4, 5], yticks=[2, 4, 6, 8])
    fig.legend(*a.get_legend_handles_labels(), loc="center left", bbox_to_anchor=(0.545, 0.855), ncol=2, frameon=False, fontsize=30, labelcolor=INK)
    fig.text(0.55, 0.035, "Numerical values, without error bounds. Numbers next to the disks: moment eigenvalues.", fontsize=26, color=DIM, va="center")
    gf.save(fig, "15_chiral_gap_8k.png")


if __name__ == "__main__":
    main()
