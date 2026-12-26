"""Morse index, nullity and symmetry against Yau's first eigenvalue conjecture.

J = -Lap - 2 - |A|^2 is the Jacobi operator of a closed minimal surface in S^3 and lam the eigenvalues of -Lap.
On 1, the coordinates and all eigenfunctions with lam <= 2 the form of J is negative, so
    index = 5 + N + F,    N = number of eigenvalues in (0, 2),
    F = number of s in (0, 1), with multiplicity, for which -Lap u - 2u = s |A|^2 u has a solution u != 0.
This holds in every irreducible representation of the symmetry group separately.  Here both sides are computed for
Lawson's xi_{m,k}, for desingularized Clifford tori (gluing_yau.py) and for the immersed tori tau_{m,k}.

    python3 numerics/index_yau.py        writes results_index/index.json
"""
import json
import multiprocessing as mp
from math import gcd
from math import gcd
from pathlib import Path

import gluing_yau as gy
import lawson_tau as lt
import numpy as np
from scipy.linalg import eigh
from scipy.sparse import coo_matrix, diags
from scipy.sparse.linalg import eigsh, spsolve
from scipy.spatial import cKDTree

OUT = Path(__file__).resolve().parents[1] / "results_index"


# --------------------------------------------------------------------------------- Lawson's surfaces xi_{m,k}
def half_turn(a, b):
    """Rotation by pi about the great circle through the orthonormal vectors a, b."""
    return 2 * (np.outer(a, a) + np.outer(b, b)) - np.eye(4)


def lawson(m, k, n):
    """xi_{m,k}, genus m k: vertices, triangles and one representative per vertex of a geodesic quadrilateral."""
    p = [np.array([np.cos(t), np.sin(t), 0, 0]) for t in (0, np.pi / (k + 1))]
    q = [np.array([0, 0, np.cos(t), np.sin(t)]) for t in (0, np.pi / (m + 1))]
    s, t = np.meshgrid(np.linspace(0, 1, n + 1), np.linspace(0, 1, n + 1), indexing="ij")
    s, t = s.ravel(), t.ravel()
    # corners p0 (0,0), q0 (1,0), p1 (1,1), q1 (0,1); edges are quarter circles
    arc = lambda a, b, u: np.outer(np.cos(np.pi * u / 2), a) + np.outer(np.sin(np.pi * u / 2), b)
    bil = lambda f: ((1 - t)[:, None] * arc(p[0], q[0], s) + t[:, None] * arc(q[1], p[1], s)
                     + (1 - s)[:, None] * arc(p[0], q[1], t) + s[:, None] * arc(q[0], p[1], t)
                     - np.outer((1 - s) * (1 - t), p[0]) - np.outer(s * (1 - t), q[0])
                     - np.outer(s * t, p[1]) - np.outer((1 - s) * t, q[1]))
    X = bil(0)
    X /= np.linalg.norm(X, axis=1)[:, None]
    i = np.arange((n + 1) ** 2).reshape(n + 1, n + 1)
    a, b, c, d = i[:-1, :-1].ravel(), i[1:, :-1].ravel(), i[1:, 1:].ravel(), i[:-1, 1:].ravel()
    T = np.concatenate([np.stack([a, b, c], 1), np.stack([a, c, d], 1)])      # invariant under both reflections
    free = np.flatnonzero((s > 0) & (s < 1) & (t > 0) & (t < 1))
    shift = 1000.0
    for it in range(200):                                    # Newton, damped by a multiple of the mass matrix
        N = gy.normals(X, T)
        g, H = gy.area_derivatives(X, T, N)
        M = diags(np.bincount(T.ravel(), np.repeat(gy.fem(X, T)[2] / 3, 3)))
        u = np.zeros(len(X))
        u[free] = -spsolve((H + shift * M)[free][:, free].tocsc(), g[free])
        X = X + u[:, None] * N
        X /= np.linalg.norm(X, axis=1)[:, None]
        if shift == 0 and np.abs(u).max() < 1e-10:
            break
        shift = 0.75 * shift if shift > 0.1 else 0
    else:
        raise RuntimeError("Newton did not converge")
    G, seen, todo = [np.eye(4)], set(), [np.eye(4)]          # orbit of the quadrilateral under half-turns
    gens = [half_turn(x, y) for x in p for y in q]
    probe = X[free[len(free) // 3]]
    key = lambda g: tuple(np.round(g @ probe, 6) + 0.0)
    seen.add(key(G[0]))
    while todo:
        g = todo.pop()
        for h in (g @ e for e in gens):
            if key(h) not in seen:
                seen.add(key(h)), G.append(h), todo.append(h)
    Y = np.einsum("gij,vj->gvi", np.array(G), X).reshape(-1, 4)
    idx = gy.weld(Y)
    Z = np.zeros((idx.max() + 1, 4))
    Z[idx] = Y
    return Z, idx[(T[None] + len(X) * np.arange(len(G))[:, None, None]).reshape(-1, 3)]


# ------------------------------------------------------------------------------------ symmetry and characters
def symmetries(X, a, b):
    """All isometries of S^3 that preserve the vertex set, among products of rotations by multiples of the angles
    a and b in the two planes, complex conjugations and the exchange of the planes; and their permutations."""
    tree, G, P = cKDTree(X), [], []
    S = np.eye(4)[[2, 3, 0, 1]]
    some = X[np.random.default_rng(0).choice(len(X), 12, replace=False)]
    for i in range(round(2 * np.pi / a)):
        for j in range(round(2 * np.pi / b)):
            for c in range(8):
                g = gy.rot(i * a, j * b) @ np.diag([1, (-1) ** (c & 1), 1, (-1) ** (c >> 1 & 1)])
                g = g @ S if c >> 2 else g
                if tree.query(some @ g.T)[0].max() < 1e-5:
                    d, p = tree.query(X @ g.T)
                    if d.max() < 1e-5:
                        G.append(g), P.append(p)
    return np.array(G), np.array(P)


def characters(G):
    """Conjugacy classes and complex irreducible characters, by Burnside's method."""
    n = len(G)
    key = {tuple(np.round(g, 5).ravel() + 0.0): i for i, g in enumerate(G)}
    mul = np.array([[key[tuple(np.round(g @ h, 5).ravel() + 0.0)] for h in G] for g in G])
    e = key[tuple(np.eye(4).ravel())]
    inv = np.argwhere(mul == e)[:, 1]
    cls = -np.ones(n, int)
    for i in range(n):
        if cls[i] < 0:
            cls[mul[mul[:, i], inv]] = cls.max() + 1
    c = cls.max() + 1
    size = np.bincount(cls)
    rep = np.array([np.flatnonzero(cls == r)[0] for r in range(c)])
    # C_r C_s = sum_t a[r, s, t] C_t
    M = np.zeros((c, c, c))
    for t in range(c):
        x = np.arange(n)
        y = mul[inv[x], rep[t]]
        np.add.at(M, (cls[x], cls[y], t), 1)
    w = np.random.default_rng(3).normal(size=c)
    W = np.linalg.eig(np.einsum("r,rst->st", w, M))[1]           # central characters are common eigenvectors
    W = W / W[cls[e]]
    chi = W / size[:, None]
    d = np.sqrt(n / (np.abs(chi) ** 2 * size[:, None]).sum(0))
    chi = (chi * d).T
    if np.abs((chi * size) @ chi.conj().T / n - np.eye(c)).max() > 1e-6 or np.abs(d - np.round(d)).max() > 1e-6:
        raise ValueError("characters")
    o = np.argsort(np.round(d) * 1000 - (np.abs(chi - 1).max(1) < 1e-6))
    return chi[o], size, rep


def lowest(A, L, n, guess=-60.0):
    """The n lowest eigenvalues and vectors of A u = mu L u, L diagonal."""
    v = np.random.default_rng(0).normal(size=A.shape[0])
    lo = eigsh(A.tocsc(), 1, L.tocsc(), sigma=guess, v0=v, return_eigenvectors=False)[0]
    mu, U = eigsh(A.tocsc(), n, L.tocsc(), sigma=lo - 0.3, v0=v)
    o = np.argsort(mu)
    return mu[o], U[:, o]


def matrices(X, T):
    """-Lap - 2 and the Jacobi operator with their common mass matrix."""
    K, _, A = gy.fem(X, T)
    L = diags(np.bincount(T.ravel(), np.repeat(A / 3, 3)))
    N = gy.normals(X, T)
    return (K - 2 * L).tocsr(), gy.area_derivatives(X, T, N)[1], L, N


# xi_{4,1} and xi_{5,1} need finer meshes than these to resolve the Jacobi spectrum near 0
LAWSON = [(2, 1, 15), (3, 1, 17), (2, 2, 21), (3, 2, 27), (3, 3, 35)]
GLUED = [(2, 1, 1, 34), (2, 1, -1, 35)]
CUT = -0.15                                                    # Jacobi eigenvalues below this count as negative


def surface(job):
    """Low spectra on two or three meshes with extrapolation; symmetry types and the path s |A|^2 on one mesh."""
    if len(job) == 3:
        m, k, n = job
        name, sizes = f"xi_{m},{k}", (24, 48) if m * k > 4 else (32, 64)
        mesh = lambda q: lawson(m, k, q)
        a, b = np.pi / (k + 1) / 2, np.pi / (m + 1) / 2
    else:
        k, l, e, n = job
        name, sizes = f"{k} tori, {'A' if e > 0 else 'B'}", (12, 20)
        mesh = lambda q: gy.build(k, l, e, q).closed()[:2]
        a = b = np.pi / (4 * k * l)
    runs = []
    for q in sizes:
        X, T = mesh(q)
        T = gy.oriented(T)
        D, H, L, N = matrices(X, T)
        runs.append((lowest(D, L, 12, -3.0)[0] + 2, lowest(H, L, n)[0]))
        if q == sizes[0]:
            keep = X, T, D, H, L, N
    r = (sizes[1] / sizes[0]) ** 2
    lam, mu = ((r * y - x) / (r - 1) for x, y in zip(*runs))
    X, T, D, H, L, N = keep
    ind = int((mu < CUT).sum())
    G, P = symmetries(X, a, b)
    chi, size, rep = characters(G)
    w = L.diagonal()

    def types(U):                                               # character of the span of U on each class
        return np.array([np.einsum("vi,vi,v->", U[P[r]], U, w) for r in rep])
    mult = lambda U: np.rint(np.real(chi.conj() @ (types(U) * size)) / size.sum() * 1e3) / 1e3
    muC, V = lowest(H, L, n)
    lamC, U = lowest(D, L, 12, -3.0)
    dims = np.rint(chi[:, int(np.argmax([np.allclose(G[r], np.eye(4)) for r in rep]))].real).astype(int)
    index, low = mult(V[:, :ind]), mult(U[:, :5])
    # clusters of Jacobi eigenvalues of one symmetry type
    sectors = []
    for c in range(len(chi)):
        if index[c] < 0.5 and low[c] < 0.5:
            continue
        sectors.append(dict(dim=int(dims[c]), index=float(index[c]), low=float(low[c]), row=c))
    # projections: sum over the group of conj(chi(g)) u(g x)
    cl = classes(G, rep)
    for s_ in sectors:
        c = s_["row"]
        W = sum((chi[c, cl[g]].conjugate()) * V[P[g]] for g in range(len(G))) * dims[c] / len(G)
        part = np.real(np.einsum("vi,vi,v->i", W, V, w))
        hit = np.flatnonzero(part[:ind] > 0.5)
        s_["mu_first"] = float(mu[hit[0]]) if len(hit) else None
        del s_["row"]
    # the path -Lap - 2 - s |A|^2
    S = np.linspace(0, 1, 17)
    path = [lowest((1 - s) * D + s * H, L, ind + 9)[0].tolist() for s in S]
    out = dict(name=name, genus=int(gy.genus(X, T)), order=len(G), irreps=len(chi), lam=lam.tolist(), mu=mu.tolist(),
               index=ind, null=int((np.abs(mu) <= -CUT).sum()), sectors=sectors, s=S.tolist(), path=path,
               vertices=len(X))
    print(name, "genus", out["genus"], "group", len(G), "irreps", len(chi), "lam", lam[1:6].round(4), "index", ind,
          "nullity", out["null"], "near 0", mu[max(ind - 3, 0):ind + 8].round(3))
    for q in sectors:
        print("    dim", q["dim"], "index", q["index"], "low", q["low"], "first mu", q["mu_first"])
    return out


def classes(G, rep):
    """Class of every element; for these groups found by conjugation."""
    cl = -np.ones(len(G), int)
    F = G.reshape(len(G), 16)
    for r, i in enumerate(rep):
        C = np.einsum("gij,jk,glk->gil", G, G[i], G).reshape(-1, 16)
        cl[np.abs(F[:, None] - C[None]).max(2).min(1) < 1e-6] = r
    return cl


# ---------------------------------------------------------------------------------- the immersed tori tau_{m,k}
def tau(m, k):
    """Exact counts for tau_{m,k}: N eigenvalues in (0, 2), index, nullity, dual count, F; |A|^2 = 2 m^2 k^2 / w^4."""
    nmax = 40 + 20 * m // k
    nq = 16 * nmax
    y = 2 * np.pi * np.arange(nq) / nq
    w = lt.weight(m, k, y)
    A2 = 2 * (m * k) ** 2 / w ** 4
    tot = dict(N=0, dual=0, index=0, null=0, flow=0)
    for j in range(0, 6 * m + 6):
        nc, ns = lt.sector_basis(m, k, j, nmax)
        B = np.vstack([np.cos(np.outer(nc, y)), np.sin(np.outer(ns, y))])
        E = np.vstack([-nc[:, None] * np.sin(np.outer(nc, y)), ns[:, None] * np.cos(np.outer(ns, y))])
        K = (E * w) @ E.T + j * j * (B / w) @ B.T
        M, Q = (B * w) @ B.T, (B * w * A2) @ B.T
        f, e = 1 if j == 0 else 2, 1e-7
        lam, dual = eigh(K, M, eigvals_only=True), eigh(K, Q, eigvals_only=True)
        jac, s = eigh(K - 2 * M - Q, M, eigvals_only=True), eigh(K - 2 * M, Q, eigvals_only=True)
        tot["N"] += f * int(((lam > e) & (lam < 2 - e)).sum())
        tot["dual"] += f * int(((dual > e) & (dual < 1 - e)).sum())
        tot["index"] += f * int((jac < -e).sum())
        tot["null"] += f * int((np.abs(jac) <= e).sum())
        tot["flow"] += f * int(((s > e) & (s < 1 - e)).sum())
        mult2 = f * int((np.abs(lam - 2) <= e).sum())
        tot["mult2"] = tot.get("mult2", 0) + mult2
    return dict(m=m, k=k, **tot)


def tau_path(m, k, S, nmax=60, top=9):
    """The lowest eigenvalues of -Lap - 2 - s |A|^2 on tau_{m,k}."""
    y = 2 * np.pi * np.arange(16 * nmax) / (16 * nmax)
    w = lt.weight(m, k, y)
    out = [[] for _ in S]
    for j in range(0, 4 * m + 4):
        nc, ns = lt.sector_basis(m, k, j, nmax)
        B = np.vstack([np.cos(np.outer(nc, y)), np.sin(np.outer(ns, y))])
        E = np.vstack([-nc[:, None] * np.sin(np.outer(nc, y)), ns[:, None] * np.cos(np.outer(ns, y))])
        K, M = (E * w) @ E.T + j * j * (B / w) @ B.T, (B * w) @ B.T
        Q = (B * w * 2 * (m * k) ** 2 / w ** 4) @ B.T
        for o, s in zip(out, S):
            o += list(eigh(K - 2 * M - s * Q, M, eigvals_only=True)) * (1 if j == 0 else 2)
    return [sorted(o)[:top] for o in out]


def main():
    OUT.mkdir(exist_ok=True)
    pairs = [(m, k) for m in range(1, 12, 2) for k in range(1, m + 1, 2) if gcd(m, k) == 1]
    with mp.Pool(4) as pool:
        T = pool.starmap(tau, pairs)
        R = pool.map(surface, LAWSON + GLUED, chunksize=1)
    for t in T:
        print(t, "ok" if t["index"] == 1 + t["mult2"] + t["N"] + t["flow"] else "MISMATCH")
    (OUT / "index.json").write_text(json.dumps(dict(surfaces=R, tau=T, tau_path=tau_path(3, 1, np.linspace(0, 1, 17), top=24)), indent=1) + "\n")


if __name__ == "__main__":
    main()
