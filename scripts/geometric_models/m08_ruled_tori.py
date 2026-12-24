"""Model 8: Lawson's ruled surfaces tau_{m,k}, the spectral price of self-intersection.

tau_{m,k}(x, y) = (e^{imx} cos y, e^{ikx} sin y) is minimal in S^3 with metric w^2 dx^2 + dy^2,
w^2 = m^2 cos^2 y + k^2 sin^2 y.  It is embedded only for m = k = 1 (Clifford).  Modes e^{ijx} f(y):
     -(w f')'/w + j^2/w^2 f = lam f,   f(sigma y) = (-1)^j f(y),
where (x + pi, y) ~ (x, sigma y): sigma y = y + pi (m, k odd: torus), -y (m even), pi - y (k even)
(Klein bottles).  Solved by a Fourier-Galerkin method (spectral accuracy).
Check: for tori, 2 is the eigenvalue number 2[sqrt(m^2+k^2)/2] + m + k - 1 (Penskoi).
"""
from math import gcd

import numpy as np
from gm_common import BLUE, GREY, ORANGE, RED, far_pole, grid_tris, plt, save, stereo, surf3d
from scipy.linalg import eigh


def spectrum(m, k, nmax=48, nq=1024):
    y = 2 * np.pi * np.arange(nq) / nq
    w = np.sqrt((m * np.cos(y)) ** 2 + (k * np.sin(y)) ** 2)
    n = np.arange(nmax + 1)
    C, S = np.cos(np.outer(n, y)), np.sin(np.outer(n, y))
    dC, dS = -n[:, None] * S, n[:, None] * C
    kind = "torus" if m % 2 and k % 2 else ("klein_m" if m % 2 == 0 else "klein_k")
    ev = []
    for j in range(0, int(2 * max(m, k) + 2)):       # j^2/w^2 >= j^2/max^2 exceeds 4 beyond this
        o = j % 2
        if kind == "torus":
            c, s = n % 2 == o, n % 2 == o
        elif kind == "klein_m":
            c, s = np.full(len(n), o == 0), np.full(len(n), o == 1)
        else:
            c, s = n % 2 == o, n % 2 != o
        s = s & (n > 0)
        B, D = np.vstack([C[c], S[s]]), np.vstack([dC[c], dS[s]])
        lam = eigh((D * w) @ D.T + j * j * (B / w) @ B.T, (B * w) @ B.T, eigvals_only=True)[:12]
        ev += [(v, j) for v in lam for _ in range(1 if j == 0 else 2)]
    ev.sort()
    return np.array(ev), np.pi * w.mean() * 2 * np.pi


def main():
    rows = []
    for m in range(1, 13):
        for k in range(1, m + 1):
            if gcd(m, k) > 1:
                continue
            ev, area = spectrum(m, k)
            below = int((ev[:, 0] < 2 - 1e-8).sum())
            torus = bool(m % 2 and k % 2)
            rows.append(dict(m=m, k=k, torus=torus, lambda1=ev[1, 0], j1=int(ev[1, 1]), index_of_2=below,
                             penskoi=2 * int(np.sqrt(m * m + k * k) / 2) + m + k - 1, area=area,
                             err2=float(np.abs(ev[:, 0] - 2).min())))
    tor = [r for r in rows if r["torus"]]
    ok = all(r["index_of_2"] == r["penskoi"] for r in tor)
    print("Penskoi index matches on all", len(tor), "tori:", ok, "; max |lam - 2|:",
          max(r["err2"] for r in rows))
    kb = [r for r in rows if not r["torus"]]
    print("Klein bottles matching same formula:", sum(r["index_of_2"] == r["penskoi"] for r in kb), len(kb))
    print([(r["m"], r["k"], round(r["lambda1"], 4), r["j1"], r["index_of_2"]) for r in rows[:14]])
    fig = plt.figure(figsize=(15, 8.8))
    for i, (m, k) in enumerate([(1, 1), (3, 1), (5, 3)]):
        ax = fig.add_subplot(2, 3, 1 + i, projection="3d")
        x, y = (g.ravel() for g in np.meshgrid(np.linspace(0, np.pi, 181),
                                               np.linspace(0, 2 * np.pi, 121), indexing="ij"))
        X = np.c_[np.cos(m * x) * np.cos(y), np.sin(m * x) * np.cos(y), np.cos(k * x) * np.sin(y),
                  np.sin(k * x) * np.sin(y)]
        T = grid_tris(181, 121)
        Y = stereo(X, far_pole(X))
        T = T[Y[T][:, :, 0].mean(1) < 0.15] if m > 1 else T
        surf3d(ax, Y, T, np.cos(y) ** 2, "viridis", cut=99)
        ax.view_init(20, 15 if m > 1 else 40)
        r = [r for r in rows if (r["m"], r["k"]) == (m, k)][0]
        ax.set_title(f"τ_({m},{k}){', cut open' if m > 1 else ' = Clifford'}: "
                     f"λ₁ = {r['lambda1']:.3f}, 2 is λ_{r['index_of_2']}")
    ax = fig.add_subplot(2, 3, 4)
    G = np.full((13, 13), np.nan)
    for r in rows:
        G[r["k"], r["m"]] = r["lambda1"]
    im = ax.imshow(G[1:, 1:], origin="lower", extent=(0.5, 12.5, 0.5, 12.5), cmap="viridis", vmin=0, vmax=2)
    fig.colorbar(im, ax=ax, label="λ₁")
    ax.set(xlabel="m", ylabel="k", title="λ₁(τ_(m,k)), coprime m ≥ k")
    ax.grid(False)
    ax = fig.add_subplot(2, 3, 5)
    for t, col, lab in ((True, BLUE, "tori"), (False, ORANGE, "Klein bottles")):
        R = [r for r in rows if r["torus"] == t]
        ax.plot([r["m"] for r in R], [r["lambda1"] for r in R], "o", color=col, label=lab, alpha=0.8)
    ax.axhline(2, color=RED, ls="--", label="n = 2")
    ax.axhline(1, color=GREY, ls="--", label="Choi–Wang n/2 (embedded only)")
    ax.set(xlabel="m = most sheets through one point", ylabel="λ₁",
           title="More sheets, lower λ₁: both bounds fail")
    ax.legend(fontsize=9, loc="center right", bbox_to_anchor=(1, 0.72))
    ax = fig.add_subplot(2, 3, 6)
    ax.plot([r["penskoi"] for r in tor], [r["index_of_2"] for r in tor], "o", color=BLUE)
    ax.plot([0, 35], [0, 35], color=GREY, lw=1)
    ax.set(xlabel="Penskoi's formula", ylabel="computed index of eigenvalue 2",
           title=f"Solver check: exact on all {len(tor)} tori")
    fig.suptitle("Model 8. Ruled minimal tori: only the embedded one has λ₁ = 2", fontsize=13)
    fig.tight_layout()
    save("m08_ruled_tori", dict(rows=rows, penskoi_match_all_tori=ok, status=(
        "numerical, spectral accuracy; immersed surfaces, so not counterexamples to Yau")), fig)


if __name__ == "__main__":
    main()
