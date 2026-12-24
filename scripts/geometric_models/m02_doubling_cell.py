"""Model 2: neck cells of a doubled minimal surface (Kapouleas-Yang type; no Choe-Soret proof).

Doubling replaces a minimal Sigma by two nearby sheets joined by small catenoidal necks.  The
dangerous function is odd under the sheet swap.  Two facts drive the model:
* the sheet height phi solves the Jacobi equation Delta phi + (|A|^2 + n) phi = 0 off the necks;
* an odd eigenfunction solves Delta u + lambda u = 0 and vanishes on the neck waists, as phi does.
So phi is a positive trial function in Barta's inequality:
     lambda_odd >= inf (-Delta phi / phi) = inf (|A|^2 + n) >= n   (formal, leading order).

Test on the Clifford torus (|A|^2 + 2 = 4) with an m x m square lattice of necks.  The neck radius
tau is fixed by balancing, i.e. a solution phi with catenoid matching phi ~ tau log(2r/tau).  The cell is
the square of side sqrt(2) pi/m minus the disc r < tau/2, with the catenoid's conformal factor
(1 + tau^2/4r^2)^2.  Bloch phases on the cell give the whole spectrum of the glued model.
"""
import numpy as np
from gm_common import BLUE, GREEN, GREY, ORANGE, RED, grid_tris, merge, plt, save, surf3d
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import eigsh


def cell(L, r0, nr=36, nt=64):
    """Mesh of the square cell of side L minus the disc r < r0 (log-graded, square outside)."""
    t = 2 * np.pi * np.arange(nt) / nt
    R = L / 2 / np.maximum(np.abs(np.cos(t)), np.abs(np.sin(t)))
    s = np.linspace(0, 1, nr)[:, None]
    r = r0 * (R[None] / r0) ** s
    P = np.stack([r * np.cos(t), r * np.sin(t)], -1).reshape(-1, 2)
    T = grid_tris(nr, nt + 1)
    i, j = np.divmod(T, nt + 1)
    return P, i * nt + j % nt, nr, nt


def assemble(P, T, w):
    e = P[T[:, [2, 0, 1]]] - P[T[:, [1, 2, 0]]]
    A = 0.5 * np.abs(e[:, 0, 0] * e[:, 1, 1] - e[:, 0, 1] * e[:, 1, 0])
    Ke = np.einsum("fia,fja->fij", e, e) / (4 * A)[:, None, None]
    Me = A[:, None, None] * w[T].mean(1)[:, None, None] * (np.ones((3, 3)) + np.eye(3)) / 12
    r, c = np.repeat(T, 3, 1).ravel(), np.tile(T, (1, 3)).ravel()
    n = len(P)
    return csr_matrix((Ke.ravel(), (r, c)), (n, n)), csr_matrix((Me.ravel(), (r, c)), (n, n))


def bloch(P, L, nr, nt, k):
    """Prolongation from independent nodes to all nodes, with phases e^{i k.x} across the cell."""
    n = len(P)
    rep, ph = np.arange(n), np.ones(n, complex)
    out = np.arange((nr - 1) * nt, n)
    Q = P[out].copy()
    sh = np.zeros_like(Q)
    for a in (0, 1):
        hit = np.abs(Q[:, a] - L / 2) < 1e-9
        Q[hit, a] -= L
        sh[hit, a] = L
    d = np.linalg.norm(Q[:, None] - P[out][None], axis=2)
    assert d.min(1).max() < 1e-9
    rep[out] = out[d.argmin(1)]
    ph[out] = np.exp(1j * sh @ k)
    ind = np.unique(rep)
    lut = -np.ones(n, int)
    lut[ind] = np.arange(len(ind))
    B = csr_matrix((ph, (np.arange(n), lut[rep])), (n, len(ind)))
    return B if np.any(k) else B.real.tocsr()


def height(L, tau, q=4.0):
    """Lowest eigenvalue of the flat cell, zero on r = tau/2, minus q.

    A height phi > 0 with phi = 0 on the waist and Delta phi + q phi = 0 exists iff this is 0."""
    P, T, nr, nt = cell(L, tau / 2)
    K, M = assemble(P, T, np.ones(len(P)))
    B = bloch(P, L, nr, nt, np.zeros(2))
    keep = np.arange(B.shape[1]) >= nt
    K, M = (B.T @ K @ B)[keep][:, keep], (B.T @ M @ B)[keep][:, keep]
    lam = eigsh(K.tocsc(), 1, M.tocsc(), sigma=0, return_eigenvectors=False)[0]
    return lam - q


def solve_tau(m, q=4.0):
    L = np.sqrt(2) * np.pi / m
    lo, hi = np.log(1e-14), np.log(0.9 * L)
    for _ in range(40):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if height(L, np.exp(mid), q) > 0 else (mid, hi)
    return np.exp((lo + hi) / 2), L


def spectrum(m, tau, L):
    P, T, nr, nt = cell(L, tau / 2)
    r2 = (P ** 2).sum(1)
    K, M = assemble(P, T, (1 + tau ** 2 / (4 * r2)) ** 2)
    odd, even = [], []
    for a in range(m // 2 + 1):
        for b in range(a + 1):
            k = np.sqrt(2) * np.array([a, b])       # torus side sqrt(2) pi: wave numbers sqrt(2) Z
            B = bloch(P, L, nr, nt, k)
            Kb, Mb = (B.conj().T @ K @ B).tocsc(), (B.conj().T @ M @ B).tocsc()
            even.append((a, b, eigsh(Kb, 2, Mb, sigma=-0.1, return_eigenvectors=False).min()))
            Kd, Md = Kb[nt:][:, nt:], Mb[nt:][:, nt:]
            odd.append((a, b, eigsh(Kd, 1, Md, sigma=-0.1, return_eigenvectors=False)[0]))
    e1 = min(e[2] for e in even if e[:2] != (0, 0))
    return dict(odd=min(o[2] for o in odd), odd_at=min(odd, key=lambda o: o[2])[:2], even=e1)


def main():
    rows = []
    for m in range(3, 11):
        tau, L = solve_tau(m)
        rows.append(dict(m=m, genus=m * m + 1, tau=tau, tau_over_cell=tau / L, 
                         **spectrum(m, tau, L)))
        print(rows[-1], flush=True)
    fig = plt.figure(figsize=(15, 4.8))
    ax = fig.add_subplot(1, 3, 1, projection="3d")
    m = 4                                       # draw: sheets offset by the actual height profile
    tau, L = solve_tau(m)
    P, T, nr, nt = cell(L, tau / 2, 24, 48)
    h = tau * np.arccosh(np.maximum((np.hypot(*P.T) + tau ** 2 / (4 * np.hypot(*P.T))) / tau, 1))
    parts = []
    for i in range(m):
        for j in range(m):
            for s in (1, -1):
                u, v = (P[:, 0] + i * L) * np.sqrt(2), (P[:, 1] + j * L) * np.sqrt(2)
                a = np.pi / 4 + 1.6 * s * h
                X = np.c_[np.cos(a) * np.cos(u), np.cos(a) * np.sin(u), np.sin(a) * np.cos(v),
                          np.sin(a) * np.sin(v)]
                parts.append((X[:, :3] / (1.25 - X[:, 3:]), T, s * h / h.max()))
    Y, T3, c = merge(parts)
    front = (Y[T3][:, :, 1].mean(1) > -0.1) | (Y[T3][:, :, 0].mean(1) < 0)
    sm = surf3d(ax, Y, T3[front], c, "coolwarm", -1, 1, cut=9)
    ax.view_init(38, -60)
    fig.colorbar(sm, ax=ax, shrink=0.6, label="odd mode (sheet height)")
    ax.set_title("Doubled Clifford torus, 4×4 necks\n(sheet gap exaggerated ×1.6, front cut away)")
    M = [r["m"] for r in rows]
    ax = fig.add_subplot(1, 3, 2)
    ax.plot(M, [r["odd"] for r in rows], "o-", color=ORANGE, label="lowest odd mode")
    ax.plot(M, [r["even"] for r in rows], "s-", color=BLUE,
            label="lowest even = the 4 coordinates\n(exactly 2 on the true surface)")
    ax.axhline(4, color=ORANGE, ls="--", lw=1, label="|A|² + 2 = 4")
    ax.axhline(2, color=RED, ls="--", lw=1, label="Yau value 2")
    ax.set(xlabel="necks per side m  (genus m² + 1)", ylabel="eigenvalue of glued model",
           ylim=(0, 5), title="Odd modes stay near 4, far above 2")
    ax.legend(loc="lower right")
    ax = fig.add_subplot(1, 3, 3)
    m, (tau, L) = 6, solve_tau(6)
    f = np.geomspace(1e-4, 30, 25)
    lam = [height(L, tau * x) + 4 for x in f]
    ax.semilogx(f, lam, color=GREEN, lw=2)
    ax.axhline(2, color=RED, ls="--", lw=1)
    ax.axvline(1, color=GREY, ls=":")
    ax.plot(1, 4, "o", color=ORANGE)
    crit = float(np.exp(np.interp(2, lam, np.log(f))))
    ax.annotate("minimal: balanced neck", (1, 4), (2e-4, 5.2), arrowprops=dict(arrowstyle="->"))
    ax.annotate(f"λ < 2 needs necks {1 / crit:.0f}× thinner", (crit, 2), (3e-3, 0.4),
                arrowprops=dict(arrowstyle="->"))
    ax.set(xlabel="neck radius / balanced radius (m = 6)", ylabel="lowest odd eigenvalue",
           ylim=(0, 9), title="Minimality fixes the necks above the danger zone")
    fig.suptitle("Model 2. Doublings: the odd mode is a twin of the Jacobi field, "
                 "so λ_odd ≈ |A|² + n", fontsize=13)
    fig.tight_layout()
    save("m02_doubling_cell", dict(rows=rows, critical_neck_ratio_m6=crit, status=(
        "glued model, not the true minimal surface; the lowest even star (+-1,0),(0,+-1) is "
        "the 4 coordinates, exactly 2 on the true surface, so 2 - even is the model error (40% at "
        "m = 3, 1% at m = 6, 0.03% at m = 10) and not a violation of Yau; Barta "
        "step is formal at leading order; tau is "
        "set by balancing, so lambda_odd = 4 on the flat cell is an input, and only the catenoid "
        "correction, Bloch minimum and even branch are computed")), fig)


if __name__ == "__main__":
    main()
