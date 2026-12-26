"""Picture of the lower bounds (7680 x 4320 pixels): visuals_gluing/16_thickness_8k.png.

    python3 numerics/thickness_bound.py && python3 numerics/thickness_figures.py
"""
import json

import gluing_figures as gf
import hessian_resonance as hr
import numpy as np
from gluing_figures import AQUA, BG, BLUE, DIM, INK, ORANGE, canvas, style

PINK = "#ff2e88"


def main():
    D = json.loads((hr.OUT / "thickness.json").read_text())
    x = np.geomspace(1, 20, 300)
    fig = canvas("How far beyond Choi and Wang's bound? What thickness gives, and what it cannot",
                 "Gain λ₁ − 1 for embedded minimal surfaces in S³ whose principal curvatures are at most Λ. Yau's conjecture is a gain of 1.")
    a = fig.add_axes([0.07, 0.13, 0.62, 0.74])
    B = [r for r in D["bound"] if r["Lam"] >= 1]
    lines = [(x, 1 / (6 * (1 + x * x)), AQUA, "proved here: 1 / 6(1 + Λ²)"),
             ([r["Lam"] for r in B], [r["B"] / 2 for r in B], BLUE, "same method, best constant (numerical)"),
             (x, 4 / (27 * (np.sqrt(2 * x * x + 4) + np.sqrt(2) * x) ** 2), ORANGE, "Yu 2026, as quoted in a search result"),
             (x, 1 / (384 * (1 + x * x)), DIM, "earlier in this repository")]
    for u, v, c, t in lines:
        a.plot(u, v, color=c, lw=9)
        a.text(21, v[-1], t, fontsize=30, va="center", clip_on=False)
    a.axhline(1, color=INK, lw=5, ls=(0, (6, 6)))
    a.text(21, 1, "Yau's conjecture", fontsize=30, va="center", clip_on=False)
    best = {}
    for r in D["sides"]:
        if r["n"] > best.get((r["m"], r["k"]), {"n": 0})["n"]:
            best[r["m"], r["k"]] = r
    sub = str.maketrans("0123456789", "₀₁₂₃₄₅₆₇₈₉")
    for (m, k), r in best.items():
        y = min(s["kappa"] for s in r["sides"]) / 2
        a.scatter(r["curvature"], y, s=1500, color=PINK, edgecolor=BG, lw=4, zorder=4, clip_on=False)
        a.text(r["curvature"] * (1.08 if m == k == 1 else 1), y * (1.3 if m == k == 1 else 0.74), f"ξ{str(m).translate(sub)}ˌ{str(k).translate(sub)}", fontsize=30, ha="center", va="center")
    a.text(21, 0.31, "pink: most that any argument on\none side at a time could give there", fontsize=30, va="center", clip_on=False)
    style(a, "largest principal curvature Λ", "gain  λ₁ − 1")
    a.set(xscale="log", yscale="log", xlim=(0.93, 20), ylim=(4e-6, 2), xticks=[1, 2, 5, 10, 20])
    a.set_xticklabels(["1", "2", "5", "10", "20"])
    a.minorticks_off()
    fig.text(0.07, 0.035, "The proved bound has its one-variable core in Lean; the geometric steps are on paper. Curvatures of ξ₁ˌ₅ and ξ₁ˌ₉ are rough mesh values.",
             fontsize=27, color=DIM, va="center")
    gf.save(fig, "16_thickness_8k.png")


if __name__ == "__main__":
    main()
