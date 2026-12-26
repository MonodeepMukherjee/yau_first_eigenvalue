"""Eigenvalues of glued Clifford tori as the number of tunnels grows, against the limit W_k.

    python3 numerics/high_genus.py        writes results_gluing/high_genus.json and visuals_gluing/10_gap_8k.png
"""
import json
import multiprocessing as mp

import numpy as np
from gluing_yau import OUT, low, pencil, surface

JOBS = [(2, 1, 1), (2, 2, 1), (2, 3, 1), (2, 4, 1), (2, 5, 1), (2, 6, 1), (3, 1, 1), (3, 2, 1), (3, 3, 1)]


def run(j):
    k, l, e = j
    r = surface((k, l, e, {2: (6, 9)}.get(k, (6, 8)), 0))
    return dict(k=k, l=l, kind=e, genus=r["genus"], lam=r["lam"])


def figure(D):
    import gluing_figures as gf
    import matplotlib.pyplot as plt
    fig = gf.canvas("The gap that protects Yau’s bound at high genus",
                    "Eigenvalues of glued Clifford tori against the number of tunnels. The coordinates fill all four "
                    "places at 2; the fifth eigenvalue tends to 4.")
    for n, k in enumerate((2, 3)):
        a = fig.add_axes([0.07 + 0.47 * n, 0.15, 0.41, 0.66])
        R = [r for r in D["surfaces"] if r["k"] == k]
        end = max(r["l"] for r in R) + 1
        a.axhspan(2.06, 3.94, color=gf.AQUA, alpha=0.13, lw=0)
        a.axhspan(0.06, 1.94, color="#ff2e88", alpha=0.10, lw=0)
        a.text(0.62, 3, "gap: no eigenvalue of the limit", fontsize=29, va="center", color=gf.DIM)
        a.text(0.62, 1, "a counterexample needs an eigenvalue here", fontsize=29, va="center", color=gf.DIM)
        for r in R:
            v = np.array(r["lam"])
            a.scatter([r["l"]], [0], s=500, color=gf.INK, zorder=3)
            a.scatter([r["l"]] * 4, v[1:5], s=900, color=gf.ORANGE, edgecolor=gf.BG, lw=3, zorder=3)
            a.scatter([r["l"]] * 7, v[5:12], s=500, color=gf.BLUE, edgecolor=gf.BG, lw=3, zorder=3)
        lim = [x for x, _ in D["limit"][str(k)]]
        a.scatter([end], [0], s=500, color=gf.INK, zorder=3)
        a.scatter([end], [2], s=900, color=gf.ORANGE, edgecolor=gf.BG, lw=3, zorder=3)
        a.scatter([end] * len(lim[5:]), lim[5:], s=500, color=gf.BLUE, edgecolor=gf.BG, lw=3, zorder=3)
        gf.style(a, "l  (there are 4kl windows along each circle)", "eigenvalue" if n == 0 else "")
        a.set(xlim=(0.5, end + 0.4), ylim=(-0.3, 5.6), xticks=list(range(1, end)) + [end])
        a.set_xticklabels([f"{r['l']}\ngenus {r['genus']}" for r in R] + ["∞\ntori"])
        fig.text(0.07 + 0.47 * n, 0.845, f"{k} Clifford tori", fontsize=38, va="center")
    fig.legend(handles=[plt.Line2D([], [], ls="", marker="o", ms=26, color=c, label=t) for c, t in
                        ((gf.ORANGE, "2, four times: the coordinates"), (gf.BLUE, "next eigenvalues"))],
               loc="lower center", ncol=2, fontsize=29, bbox_to_anchor=(0.5, 0.015))
    gf.save(fig, "10_gap_8k.png")


if __name__ == "__main__":
    with mp.Pool(4) as pool:
        S = sorted(pool.imap_unordered(run, JOBS[::-1]), key=lambda r: (r["k"], r["l"]))
    D = dict(surfaces=S, limit={k: low(lambda j: pencil(np.pi * np.arange(2 * k) / k, j)) for k in (2, 3)})
    D = json.loads(json.dumps(D, default=float))
    (OUT / "high_genus.json").write_text(json.dumps(D, indent=1) + "\n")
    figure(D)
