"""Model 9: all symmetry blocks of the Carlotto-Schulz minimal hypertori (embedded, not isoparametric).

M = S^{n-1} x S^{n-1} x S^1 in S^{2n}, X = (sin r cos th y, sin r sin th z, cos r), dim N = 2n - 1.
Orbit-space picture: a closed curve on S^2 inside the triangle with orbit radii A = sin r cos th,
B = sin r sin th.  Separating variables, the block of spherical harmonics (i, j) is
     -(w f')'/w + [i(i+n-2)/A^2 + j(j+n-2)/B^2] f = lam f,   w = (A B)^{n-1},  periodic.
scripts/cs_yau_shoot.py tests Perdomo's criterion (the sign of one ODE solution, block (0,0)).  This
script instead computes the low spectrum of every block that could matter, so it does not rely on the
criterion.  Two exact controls: blocks (0,0), (1,0), (0,1) must contain lambda = N (coordinates).
"""
import numpy as np
from gm_common import BLUE, GREEN, GREY, ORANGE, RED, plt, save
from cs_yau_shoot import profile_rhs, quarter
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import eigsh


def profile(n, guess, N=3000):
    """Embedded profile: root r0 nearest to `guess` (continuation in n), sampled over one period."""
    def g(r0):
        a = quarter(n, r0)[1]
        return np.nan if a is None else np.sin(a)
    x = np.linspace(guess - 0.06, min(guess + 0.06, np.pi / 2 - 1e-3), 41)
    v = np.array([g(q) for q in x])
    i = [i for i in range(40) if v[i] * v[i + 1] < 0]
    i = min(i, key=lambda i: abs(x[i] - guess))
    r0 = brentq(g, x[i], x[i + 1], xtol=1e-14)
    T = 4 * quarter(n, r0)[0]
    t = np.linspace(0, T, N + 1)
    y = solve_ivp(profile_rhs(n), (0, T), [r0, np.pi / 4, -np.pi / 2], t_eval=t, method="DOP853",
                  rtol=1e-12, atol=1e-12).y
    return r0, T, t, y[0], y[1], max(abs(y[0, -1] - y[0, 0]), abs(y[1, -1] - y[1, 0]))


def block(n, t, A, B, i, j, nev=4):
    N, h = len(t) - 1, t[1] - t[0]
    lw = (n - 1) * np.log(A[:-1] * B[:-1])
    w = np.exp(lw - lw.max())
    c, d = np.arange(N), (np.arange(N) + 1) % N
    wm = np.exp((np.log(w[c]) + np.log(w[d])) / 2)
    V = i * (i + n - 2) / A[:-1] ** 2 + j * (j + n - 2) / B[:-1] ** 2
    # symmetrised by g = sqrt(w) f so that tiny weights at large n stay harmless
    s = np.sqrt(w)
    diag = (wm + np.roll(wm, 1)) / (h * h * w) + V
    off = -wm / (h * h * s[c] * s[d])
    K = coo_matrix((np.r_[diag, off, off], (np.r_[c, c, d], np.r_[c, d, c])), (N, N)).tocsc()
    return np.sort(eigsh(K, nev, sigma=-1.0, return_eigenvectors=False))


def main():
    rows, prof, guess = [], {}, 1.23207
    for n in [*range(2, 21), 24, 28, 32, 40, 50, 60]:
        if n > 2:                               # pi/2 - r0 scales like n^{-1/2}
            guess = np.pi / 2 - (np.pi / 2 - rows[-1]["r0"]) * np.sqrt(rows[-1]["n"] / n)
        r0, T, t, r, th, clo = profile(n, guess)
        A, B, N = np.sin(r) * np.cos(th), np.sin(r) * np.sin(th), 2 * n - 1
        bl = {(i, j): block(n, t, A, B, i, j) for i in range(4) for j in range(4 - i)}
        pos = [v for k, e in bl.items() for v in e if not (k == (0, 0) and v < 1e-6 * N + 1e-4)]
        b0 = bl[0, 0][1:]
        rows.append(dict(n=n, dim=N, r0=r0, period=T, closure=clo, lambda1=min(pos),
                         ratio=min(pos) / N, blocks={f"{i},{j}": e for (i, j), e in bl.items()},
                         next_00=max(b0[:2]), other_min=min(e[0] for k, e in bl.items() if sum(k) > 1),
                         control=max(np.abs(bl[k] - N).min() / N for k in ((0, 0), (1, 0), (0, 1)))))
        prof[n] = (r, th)
        q = rows[-1]
        print(n, f"r0={r0:.8f} T/4={T / 4:.8f} l1/N={q['ratio']:.7f} next00/N={q['next_00'] / N:.4f}",
              f"other/N={q['other_min'] / N:.4f} ctrl={q['control']:.1e} clo={clo:.0e}", flush=True)
    fig = plt.figure(figsize=(15, 5))
    ax = fig.add_subplot(1, 3, 1, projection="3d")
    u, v = np.meshgrid(np.linspace(0, np.pi / 2, 30), np.linspace(0, np.pi, 40))
    ax.plot_surface(np.sin(v) * np.cos(u), np.sin(v) * np.sin(u), np.cos(v), color="#c9d6e6",
                    alpha=0.35, lw=0)
    for n, col in zip((2, 5, 20, 60), (RED, ORANGE, GREEN, BLUE)):
        r, th = prof[n]
        ax.plot(np.sin(r) * np.cos(th), np.sin(r) * np.sin(th), np.cos(r), color=col, lw=2,
                label=f"n = {n} (dim {2 * n - 1})")
    ax.view_init(12, 45)
    ax.set_box_aspect((1, 1, 2))
    ax.set_axis_off()
    ax.legend(loc="lower center", ncol=2, fontsize=9)
    ax.set_title("Orbit space: profile curves of the hypertori")
    ax = fig.add_subplot(1, 3, 2)
    r = rows[3]
    for x, (k, e) in enumerate(r["blocks"].items()):
        ax.plot([x] * len(e), np.array(e) / r["dim"], "_", ms=16, mew=2.5, color=BLUE)
    ax.axhline(1, color=RED, ls="--", label="λ = N")
    ax.set_xticks(range(len(r["blocks"])), r["blocks"].keys())
    ax.set(xlabel="block (i, j) of spherical harmonics", ylabel="λ / N", ylim=(-0.2, 6),
           title=f"n = {r['n']}: nothing lies in (0, N)")
    ax.legend()
    ax = fig.add_subplot(1, 3, 3)
    ns = [r["n"] for r in rows]
    ax.plot(ns, [r["ratio"] for r in rows], "o-", color=RED, ms=4, label="λ₁ / N")
    ax.plot(ns, [r["next_00"] / r["dim"] for r in rows], "s-", color=BLUE, ms=4,
            label="competitor in block (0,0)")
    ax.plot(ns, [r["other_min"] / r["dim"] for r in rows], "^-", color=GREEN, ms=4,
            label="lowest in blocks i + j ≥ 2")
    ax.axhline(0.5, color=GREY, ls="--", label="Choi–Wang")
    ax.set(xlabel="n", ylim=(0, None), title="The margin above N persists")
    ax.legend(fontsize=9)
    fig.suptitle("Model 9. Carlotto–Schulz hypertori: every symmetry block, λ₁ = N", fontsize=13)
    fig.tight_layout()
    save("m09_hypertori_blocks", dict(rows=rows, status=(
        "floating point, not certified; blocks i + j <= 3 are computed, and larger (i, j) only raise "
        "the potential, so their lowest eigenvalues are larger")), fig)


if __name__ == "__main__":
    main()
