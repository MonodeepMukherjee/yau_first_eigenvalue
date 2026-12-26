"""Picture of the mirror-even Hessian gap (7680 x 4320 pixels): visuals_gluing/14_even_gap_8k.png.

    python3 numerics/even_gap.py && python3 numerics/even_figures.py
"""
import json

import gluing_figures as gf
import hessian_resonance as hr
import matplotlib.pyplot as plt
import numpy as np
from gluing_figures import AQUA, BG, BLUE, INK, canvas, style

PINK = "#ff2e88"


def main():
    S = json.loads((hr.OUT / "even_gap.json").read_text())["surfaces"]
    best = {}
    for r in S:                                                        # the finest mesh of each surface
        k = (r["kind"], *r["p"][:-1])
        if k not in best or r["p"][-1] > best[k]["p"][-1]:
            best[k] = r
    sub = str.maketrans("0123456789", "₀₁₂₃₄₅₆₇₈₉")
    name = {"xi": lambda p: f"Lawson ξ{str(p[0]).translate(sub)}ˌ{str(p[1]).translate(sub)}",
            "doubled": lambda p: f"doubled torus, {p[0]}×{p[0]} necks", "crossed": lambda p: "sheets crossing (not embedded)"}
    order = ["crossed", "doubled", "xi"]
    R = sorted(best.values(), key=lambda r: (order.index(r["kind"]), -r["p"][0], -r["p"][1]))
    fig = canvas("With one mirror the Hessian criterion holds on every embedded surface tested",
                 "Smallest ratio T / W of Hessian term and energy over all test densities. Above 2, the criterion gives λ₁ = 2. "
                 "Below 2 it says nothing.")
    a = fig.add_axes([0.17, 0.13, 0.41, 0.68])
    a.axvspan(-2, 2, color=PINK, alpha=0.10, lw=0)
    a.axvline(2, color=INK, lw=4, ls=(0, (6, 6)))
    for i, r in enumerate(R):
        x = r["all"]["kappa"], max(r["one"].values()), r["even"]["kappa"]
        a.plot([min(x), max(x)], [i, i], color=INK, lw=3, alpha=0.35, zorder=1)
        for v, c, s in zip(x, (PINK, BLUE, AQUA), (2800, 1000, 1000)):
            a.scatter(v, i, s=s, color=c, edgecolor=BG, lw=4, zorder=3 if c != PINK else 2)
        a.text(max(x) + 0.45, i, f"{x[0]:.2f} → {x[1]:.2f}" if x[1] - x[0] > 0.01 else f"{x[0]:.2f}", fontsize=27, va="center")
    style(a, "min T / W", "")
    a.set(xlim=(-1.2, 19.5), ylim=(-0.7, len(R) - 0.3), yticks=range(len(R)))
    a.set_yticklabels([f"{name[r['kind']](r['p'])}" for r in R], fontsize=29)
    h = [plt.Line2D([], [], color=c, marker="o", ms=30, lw=0, label=t) for c, t in
         ((PINK, "all densities"), (BLUE, "even in the best single mirror"), (AQUA, "even in all mirrors"))]
    fig.legend(handles=h, loc="center left", bbox_to_anchor=(0.165, 0.855), ncol=3, frameon=False, fontsize=30, labelcolor=INK)
    b = fig.add_axes([0.66, 0.13, 0.31, 0.68])
    t = np.geomspace(1, 200, 400)
    lim = 2 * np.sqrt(t) / (1 + t)
    b.fill_between(t, lim, 1, color=PINK, alpha=0.10, lw=0)
    b.plot(t, lim, color=INK, lw=6)
    b.text(28, 0.62, "T < 2W on\nsome combination", fontsize=30, ha="center", va="center")
    b.text(4, 0.30, "T ≥ 2W on\nall combinations", fontsize=30, ha="center", va="center")
    for r in R:
        if r["kind"] == "xi":
            l, m = r["pair"]["lam"]
            q = (m - 2) / (l - 2)
            b.scatter(q, r["pair"]["rho"], s=1100, color=BLUE, edgecolor=BG, lw=4, zorder=3)
            if tuple(r["p"][:2]) in ((1, 24), (1, 5), (1, 9), (2, 2)):
                b.text(q, r["pair"]["rho"] - 0.035, name["xi"](r["p"])[7:], fontsize=28, ha="center", va="top")
    b.set_xscale("log")
    style(b, "ratio of the two gaps, (λⱼ − 2) / (λᵢ − 2)", "correlation |ρ| of the two eigenfunctions")
    b.set(xlim=(1, 200), ylim=(0, 0.8), xticks=[1, 10, 100])
    b.set_xticklabels(["1", "10", "100"])
    b.minorticks_off()
    fig.text(0.66, 0.855, "Why it fails: a low and a high mode couple", fontsize=36, va="center")
    fig.text(0.02, 0.04, "Numerical values in finite spans of eigenfunctions, without error bounds. For the crossing surface T stands for "
             "T + 2X;\nits first eigenfunction (λ₁ = 0.94) is odd in the mirror that swaps the sheets, so the criterion does not apply.", fontsize=27, va="center")
    gf.save(fig, "14_even_gap_8k.png")


if __name__ == "__main__":
    main()
