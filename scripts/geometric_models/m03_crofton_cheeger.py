"""Model 3: integral geometry.  A Crofton no-go theorem for Cheeger-type proofs of Yau's bound.

Crofton: averaged over all great hyperspheres v^perp, the cut Sigma n v^perp of any hypersurface
Sigma^n in S^{n+1} has (n-1)-volume  c_n |Sigma|,  c_n = |S^{n-1}| / |S^n|  (test case: the equator).
If Sigma = -Sigma, every such cut halves Sigma.  Some cut is at most the average, so the Cheeger
constant satisfies h <= 2 c_n, and Cheeger's lower bound for lambda_1 satisfies
     h^2 / 4 <= c_n^2 = Gamma((n+1)/2)^2 / (pi Gamma(n/2)^2) < n / (2 pi)     (Wendel's inequality).
So for every centrally symmetric Sigma the Cheeger route is stuck below n/(2 pi): a factor 2 pi from
Yau and pi from Choi-Wang, in every dimension.  Isoperimetry of Sigma alone cannot
prove the conjecture.

The script checks Crofton on Lawson surfaces and maps the cut ratio over all cutting directions.
"""
import numpy as np
from gm_common import BLUE, GREEN, GREY, ORANGE, RED, far_pole, lawson, plt, save, stereo, surf3d
from scipy.special import gammaln


def cut(X, T, V):
    """Lengths of the cuts {x.v = 0} and areas of the positive sides, for rows v of V."""
    P = X[T]
    A = 0.5 * np.sqrt(np.maximum(
        ((P[:, 1] - P[:, 0]) ** 2).sum(1) * ((P[:, 2] - P[:, 0]) ** 2).sum(1)
        - ((P[:, 1] - P[:, 0]) * (P[:, 2] - P[:, 0])).sum(1) ** 2, 0))
    L, pos = [], []
    for v in V:
        f = P @ v
        s = f > 0
        k = s.sum(1)
        mix = (k == 1) | (k == 2)
        g, q, odd = f[mix], P[mix], (s[mix] == (k[mix] == 1)[:, None])
        i = odd.argmax(1)                       # the vertex alone on its side
        r = np.arange(len(i))
        j, m = (i + 1) % 3, (i + 2) % 3
        a, b = g[r, i] / (g[r, i] - g[r, j]), g[r, i] / (g[r, i] - g[r, m])
        d = a[:, None] * (q[r, j] - q[r, i]) - b[:, None] * (q[r, m] - q[r, i])
        L.append(np.linalg.norm(d, axis=1).sum())
        tip = a * b * A[mix]
        pos.append(A[k == 3].sum() + np.where(k[mix] == 1, tip, A[mix] - tip).sum())
    return np.array(L), np.array(pos), A.sum()


def c_n(n):
    return np.exp(gammaln((n + 1) / 2) - gammaln(n / 2)) / np.sqrt(np.pi)


def main():
    rng = np.random.default_rng(0)
    V = rng.normal(size=(1500, 4))
    V /= np.linalg.norm(V, axis=1, keepdims=True)
    rows, keep = [], {}
    for m, k in [(1, 1), (2, 1), (3, 1), (5, 1), (2, 2), (3, 2), (3, 3)]:
        X, T = lawson(m, k, 12)
        L, pos, A = cut(X, T, V)
        ratio = L / np.minimum(pos, A - pos)
        from scipy.spatial import cKDTree
        sym = bool(cKDTree(X).query(-X)[0].max() < 1e-6)
        rows.append(dict(surface=f"xi_{m},{k}", centrally_symmetric=sym,
                         mean_cut_over_area=(L / A).mean(),
                         stderr=(L / A).std() / np.sqrt(len(V)), min_cut_ratio=ratio.min(),
                         cheeger_bound_at_most=ratio.min() ** 2 / 4,
                         worst_imbalance=np.abs(pos / A - 0.5).max()))
        print({a: (round(b, 4) if isinstance(b, float) else b) for a, b in rows[-1].items()})
        keep[m, k] = (X, T, ratio, V)
    fig = plt.figure(figsize=(15, 4.8))
    ax = fig.add_subplot(1, 3, 1, projection="3d")
    X, T, ratio, _ = keep[3, 1]
    v = V[ratio.argmin()]
    Y = stereo(X, far_pole(X))
    surf3d(ax, Y, T, np.tanh(12 * (X @ v)), "coolwarm", cut=9)
    ax.view_init(25, 40)
    ax.set_title(f"ξ_(3,1) split by its shortest hyperplane cut\n(cut / half-area = {ratio.min():.3f})")
    ax = fig.add_subplot(1, 3, 2)
    for (mk, col) in zip([(1, 1), (3, 1), (3, 3)], [BLUE, ORANGE, GREEN]):
        ax.hist(keep[mk][2], bins=45, histtype="step", lw=1.8, density=True, color=col,
                label=f"ξ_({mk[0]},{mk[1]})")
    ax.axvline(1, color=GREY, ls="--", label="Crofton mean (balanced cut)")
    ax.axvline(2 * np.sqrt(2), color=RED, ls="--", label="needed for λ₁ ≥ 2")
    ax.set(xlabel="cut length / smaller side area", ylabel="density over directions",
           xlim=(0.7, 3.0), title="No surface comes near the needed ratio")
    ax.legend()
    ax = fig.add_subplot(1, 3, 3)
    n = np.arange(2, 61)
    ax.plot(n, n, color=RED, lw=2, label="Yau: n")
    ax.plot(n, n / 2, color=ORANGE, lw=2, label="Choi–Wang: n/2")
    ax.plot(n, c_n(n) ** 2, color=BLUE, lw=2, label="best possible Cheeger bound")
    ax.plot(n, n / (2 * np.pi), color=GREY, ls=":", label="n / 2π")
    ax.set(xlabel="dimension n", ylabel="lower bound for λ₁", title="No-go in every dimension")
    ax.legend()
    fig.suptitle("Model 3. Crofton: for Σ = −Σ, Cheeger's inequality cannot beat n/(2π)", fontsize=13)
    fig.tight_layout()
    save("m03_crofton_cheeger", dict(rows=rows, cheeger_ceiling={int(i): c_n(i) ** 2 for i in n[:12]},
         status="the no-go is a complete elementary argument for centrally symmetric Sigma; "
                "the Lawson rows are numerical checks"), fig)


if __name__ == "__main__":
    main()
