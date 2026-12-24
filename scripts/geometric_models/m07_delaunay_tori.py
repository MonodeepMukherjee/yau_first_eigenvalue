"""Model 7: Delaunay tori in S^3.  Is "embedded and almost minimal" enough for lambda_1 = 2?

Rotational surfaces of constant mean curvature H in S^3 include embedded tori with q >= 2 lobes.  They
branch off the round torus sin r = 1/q (since the angular advance near a round torus is 2 pi sin r)
and end in a necklace of q round spheres.  For q = 2 the family runs over 0 < H < 1/sqrt 3, and H -> 0
at the necklace end: two almost-equators joined by two shrinking necks.
Metric ds^2 + sin^2 r dphi^2, so -Delta splits into 1D periodic problems, one per e^{i mu phi}.
"""
import numpy as np
from gm_common import (BLUE, GREEN, GREY, ORANGE, RED, closed_rot, far_pole, plt, rot_profile, save,
                    stereo, surf3d)
from scipy.optimize import brentq
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import eigsh


def spectrum(H, r0, q, nev=3):
    t, adv, sol = rot_profile(H, r0)
    b = np.clip(np.unique(sol.ts), 1e-6, t)
    b = np.unique(np.r_[b, t])
    s = np.unique(np.concatenate([np.linspace(b[i], b[i + 1], 5) for i in range(len(b) - 1)]))
    r, a, sg = sol(s)
    embedded = bool((np.sin(sg) > 0).all())
    s = s - s[0]
    full = np.r_[s, 2 * s[-1] - s[-2:0:-1]]
    L = 2 * s[-1]
    R = np.r_[r, r[-2:0:-1]]
    x = np.concatenate([full + i * L for i in range(q)] + [[q * L]])
    w = np.sin(np.tile(R, q))
    N = len(w)
    h, i, j = np.diff(x), np.arange(N), (np.arange(N) + 1) % N
    wm = (w[i] + w[j]) / 2
    out = {}
    for mu in (0, 1, 2):
        k, pot = wm / h, mu * mu * h / 2
        m = wm * h / 2
        K = coo_matrix((np.r_[k + pot / w[i], k + pot / w[j], -k, -k],
                        (np.r_[i, j, i, j], np.r_[i, j, j, i])), (N, N)).tocsc()
        M = coo_matrix((np.r_[m, m], (np.r_[i, j], np.r_[i, j])), (N, N)).tocsc()
        out[mu] = np.sort(eigsh(K, nev, M, sigma=-0.05, return_eigenvectors=False))
    area = 2 * np.pi * (wm * h).sum()
    return min(out[0][1], out[1][0], out[2][0]), area, embedded, out


def member(H, q):
    """Neck radius r0 of the q-lobed embedded torus with mean curvature H (None if there is none)."""
    re = 0.5 * np.arctan2(1, H)
    g = np.geomspace(1e-5, 0.995 * re, 60)
    f = np.array([rot_profile(H, r)[1] - 2 * np.pi / q for r in g])
    i = np.where(f[:-1] * f[1:] < 0)[0]
    return brentq(lambda r: rot_profile(H, r)[1] - 2 * np.pi / q, g[i[0]], g[i[0] + 1]) if len(i) else None


def main():
    lam0 = spectrum(0.0, np.pi / 4 - 1e-4, 1)
    rows = []
    for q in (2, 3, 4):
        lo, hi = 1 / np.tan(np.pi / q), (q * q - 2) / (2 * np.sqrt(q * q - 1))
        for f in (0.003, 0.01, 0.03, 0.08, 0.16, 0.28, 0.42, 0.58, 0.74, 0.88, 0.97):
            H = lo + f * (hi - lo)
            r0 = member(H, q)
            if r0 is None:
                continue
            lam, area, emb, _ = spectrum(H, r0, q)
            rows.append(dict(q=q, H=H, neck=r0, lambda1=lam, area=area, embedded=emb))
    for r in rows:
        print({a: (round(float(b), 4)) for a, b in r.items()})
    fig = plt.figure(figsize=(15, 8.6))
    R2 = [r for r in rows if r["q"] == 2]
    for i, r in enumerate([R2[-2], R2[6], R2[3]]):
        ax = fig.add_subplot(2, 3, 1 + i, projection="3d")
        X, T = closed_rot(r["H"], r["neck"], 2, 60, 72)
        c = X[:, 2] * 1.0
        p = np.array([0, 0, 1, 0.0]) if i else far_pole(X)     # i > 0: nested sheets, cut open
        Y = stereo(X, p)
        T = T[Y[T][:, :, 1].mean(1) > 0] if i else T
        surf3d(ax, Y, T, c, "coolwarm", cut=30)
        if i:
            ax.view_init(12, -90)
        ax.set_title(f"q = 2{', cut open' if i else ''},  H = {r['H']:.3f}:  λ₁ = {r['lambda1']:.3f}")
    ax = fig.add_subplot(2, 3, 4)
    for q, col in zip((2, 3, 4), (BLUE, ORANGE, GREEN)):
        R = [r for r in rows if r["q"] == q]
        ax.plot([r["H"] for r in R], [r["lambda1"] for r in R], "o-", ms=4, color=col,
                label=f"{q} lobes")
    ax.axhline(2, color=RED, ls="--", lw=1)
    ax.plot(0, 2, "*", ms=15, color=RED, label="Clifford torus (H = 0)")
    ax.set(xlabel="mean curvature H", ylabel="λ₁", title="Embedded CMC tori")
    ax.legend()
    ax = fig.add_subplot(2, 3, 5)
    ax.loglog([r["H"] for r in R2], [r["lambda1"] for r in R2], "o-", color=BLUE)
    ax.axhline(1, color=ORANGE, ls="--", label="n/2 = 1 (needs H = 0)")
    ax.axhline(2, color=RED, ls="--", label="Yau value 2")
    ax.set(xlabel="mean curvature H", ylabel="λ₁", title="Two lobes: λ₁ → 0 as H → 0")
    ax.legend()
    ax = fig.add_subplot(2, 3, 6)
    ax.loglog([r["neck"] for r in R2], [r["H"] for r in R2], "o-", color=GREY, label="H")
    ax.loglog([r["neck"] for r in R2], [r["lambda1"] for r in R2], "s-", color=BLUE, label="λ₁")
    ax.set(xlabel="neck radius", title="Thin necks need only a tiny H")
    ax.legend()
    fig.suptitle("Model 7. Embedded + almost minimal is not enough: sup|H| → 0 but λ₁ → 0",
                 fontsize=13)
    fig.tight_layout()
    save("m07_delaunay_tori", dict(clifford_check=lam0[0], rows=rows, status=(
        "numerical ODE family; shows a proof must use H = 0 exactly or a curvature bound, "
        "because lambda_1 is not lower semicontinuous under H -> 0 alone")), fig)
    print("Clifford", lam0[0])


if __name__ == "__main__":
    main()
