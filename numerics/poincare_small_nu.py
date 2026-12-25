"""Search for embedded minimal surfaces with small nu (results_poincare/GAP_REPORT.md, Section 7).

If -1 is in G, coordinate-type sections are odd, so nu >= nu_odd, the next odd eigenvalue of the
lift after the four coordinates. For G = Q8 the two agree.
1. Lawson surfaces xi_{p-1,q-1}, solved here; for p = q even they are Q8-invariant.
2. Unions of Clifford tori, the limits of desingularizations: nu = 1 + mu^2 on a quantum graph.
3. Doublings with many small necks: heuristic limit operator -Delta + |A|^2 + 2.

    python3 numerics/poincare_small_nu.py       # writes results_poincare/small_nu.json
"""
import json
from concurrent.futures import ProcessPoolExecutor

import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as sla
from scipy.spatial import cKDTree

import poincare_sphere as ps

LAWSON = ((0, 2), (1, 3))
GRIDS = (6, 12)


def vertex_map(X, g):
    """The permutation v -> g v of the vertices, or None if g does not preserve them."""
    d, i = cKDTree(X).query(X @ g.T)
    return i if d.max() < 1e-7 else None


def surface(P, a):
    """Glued lift: vertices, stiffness, mass, and the integral of |A|^2 at each vertex."""
    W, right = ps.group(P.name)[:2]
    x = P.frame(a)[0]
    K, M = P.fem(x)
    nv, lab = ps.glue(P, right)
    Q = sp.csr_matrix((np.ones(lab.size), (np.arange(lab.size), lab.ravel())))
    X = np.zeros((nv, 4))
    X[lab.ravel()] = np.einsum("wij,tj->wti", W, x).reshape(-1, 4)
    big = [Q.T @ sp.block_diag([B] * len(W), "csr") @ Q for B in (K, M)]
    T = P.tri
    E = [x[T[:, (c + 1) % 3]] - x[T[:, c]] for c in range(3)]
    ang = np.stack([np.arccos(-(E[c] * E[c - 1]).sum(1) / np.linalg.norm(E[c], axis=1)
                              / np.linalg.norm(E[c - 1], axis=1)) for c in range(3)], 1)
    total = Q.T @ np.tile(np.bincount(T.ravel(), ang.ravel(), len(x)), len(W))
    area = np.asarray(big[1].sum(1)).ravel()
    return X, *big, 2 * area - 2 * (2 * np.pi - total)       # Gauss: |A|^2 = 2 - 2K


def odd(X, K, M, k=8):
    """Lowest odd eigenvalues of (K, M)."""
    n = vertex_map(X, -np.eye(4))
    assert n is not None and (n[n] == np.arange(len(n))).all()
    r = np.flatnonzero(np.arange(len(n)) < n)
    Q = sp.csr_matrix((np.r_[np.ones(len(r)), -np.ones(len(r))],
                       (np.r_[r, n[r]], np.tile(np.arange(len(r)), 2))), shape=(len(n), len(r)))
    A, B = (Q.T @ C @ Q for C in (K, M))
    lu = sla.splu((A + B).tocsc(), permc_spec="MMD_AT_PLUS_A", diag_pivot_thresh=0.0,
                  options={"SymmetricMode": True})
    op = sla.LinearOperator(A.shape, lu.solve, dtype=float)
    v0 = np.random.default_rng(0).normal(size=A.shape[0])
    return np.sort(sla.eigsh(A, k, B, sigma=-1, OPinv=op, v0=v0, ncv=50,
                             return_eigenvectors=False))


def quaternion_group(P, X):
    """Whether some Q8 of unit quaternions preserves the surface: i turns both circles by 90
    degrees, j exchanges them."""
    A, B = (np.linalg.qr(P.N[list(s)].T)[0].T for s in ((0, 1), (2, 3)))
    J = np.array([[0, -1.0], [1, 0]])
    for sign in (1, -1):
        i = A.T @ J @ A + sign * B.T @ J @ B
        for t in np.arange(4 * 24) * np.pi / 48:
            R = np.cos(t) * np.eye(2) + np.sin(t) * J
            R = R if sign == -1 else R @ np.diag([1, -1.0])
            j = B.T @ R @ A - A.T @ R.T @ B
            if np.abs(i @ j + j @ i).max() < 1e-9 and vertex_map(X, i) is not None \
                    and vertex_map(X, j) is not None:
                return True
    return False


def solve(p, q, a, n):
    """Newton's method from the angles a of a neighbouring surface."""
    name = f"I{p}x{q}"
    ps.DIAGRAMS[name] = {(0, 1): p, (2, 3): q}
    P = ps.Patch(name, LAWSON, n)           # caches the chamber, so the table can be restored
    del ps.DIAGRAMS[name]
    b, h = P.newton(a, steps=200)
    assert h[-1] < 1e-11 and 0 < b.min() and b.max() < np.pi / 2, (p, q, n, h[-1])
    return P, b


def lawson(chain):
    """Solve along a list of pairs (p, q), each surface started from the one before it."""
    start = {n: np.full((n + 1) ** 2, np.pi / 4) for n in GRIDS}
    out = []
    for p, q, use in chain:
        ev = []
        for n in GRIDS:
            P, start[n] = solve(p, q, start[n], n)
            if use:
                X, K, M, _ = surface(P, start[n])
                ev.append(odd(X, K, M))
        if use:
            lim = [ps.richardson([u, v]) for u, v in zip(*ev)]
            out.append({"p": p, "q": q, "genus": (p - 1) * (q - 1), "odd": lim, "nu_odd": lim[4],
                        "correction": float(ev[1][4] - lim[4]), "Q8": quaternion_group(P, X),
                        "area": float(M.sum())})
    return out


def doubling(r):
    ev = []
    for n in (8, 16):
        a = np.reshape(r["angles16"], (17, 17))[:: 16 // n, :: 16 // n].ravel()
        P = ps.Patch(r["group"], tuple(map(tuple, r["split"])), n)
        X, K, M, V = surface(P, a)
        ev.append((odd(X, K, M)[4], odd(X, K + 2 * M + sp.diags(V), M)[0]))
    return {"genus": r["quotient"]["genus"], "nu": ps.richardson([e[0] for e in ev]),
            "doubled": ps.richardson([e[1] for e in ev])}


# ------------------------------------------------- unions of Clifford tori over great circles
def lift(v):
    """A point of S^3 (in C^2) over v in S^2 under the Hopf map."""
    x, y, z = v
    return (np.array([1 + z, x + 1j * y]) if z > -0.5 else np.array([x - 1j * y, 1 - z])) \
        / np.sqrt(2 + 2 * abs(z) if z <= -0.5 else 2 + 2 * z)


def torus_union(normals, h=0.06, k=6):
    """1 + mu^2 for the odd sections of fibre degree 1, continuous along the common circles."""
    N = []
    for v in normals:
        if all(abs(abs(v @ w) - 1) > 1e-9 for w in N):
            N.append(v)
    pts, el = [], []

    def add(v):
        for i, w in enumerate(pts):
            if np.linalg.norm(v - w) < 1e-7:
                return i
        pts.append(v)
        return len(pts) - 1
    for a, n in enumerate(N):
        e = np.linalg.svd(n[None])[2][1:]
        t = [0.0, np.pi]
        for b, m in enumerate(N):
            if a != b:
                c = ps.unit(np.cross(n, m))
                s = np.arctan2(e[1] @ c, e[0] @ c)
                t += [s % (2 * np.pi), (s + np.pi) % (2 * np.pi)]
        t = np.unique(np.round(t, 9) % round(2 * np.pi, 9))
        t = np.append(t, t[0] + 2 * np.pi)
        for u, v in zip(t[:-1], t[1:]):
            g = np.linspace(u, v, int(np.ceil((v - u) / h)) + 1)
            ids = [add(np.cos(s) * e[0] + np.sin(s) * e[1]) for s in g]
            el += [(i, j, (v - u) / (len(g) - 1) / 2) for i, j in zip(ids[:-1], ids[1:])]
    L = np.array([lift(v) for v in pts])
    m = len(pts)
    K, M = np.zeros((m, m), complex), np.zeros((m, m), complex)
    for i, j, d in el:                                      # base S^2 of radius 1/2
        z = np.vdot(L[i], L[j])
        z /= abs(z)
        for B, o, f in ((K, 1 / d, -1 / d), (M, d / 3, d / 6)):
            B[i, i] += o
            B[j, j] += o
            B[i, j] += f * z
            B[j, i] += f * np.conj(z)
    C = np.linalg.inv(np.linalg.cholesky(M))
    return 1 + np.linalg.eigvalsh(C @ K @ C.conj().T)[:k]


def orbit(n):
    return [n * s for s in np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1.0]])]


def scan(row):
    return [(float(torus_union(orbit(n))[2]), n.tolist()) for n in row]


if __name__ == "__main__":
    out = {}
    chains = [[(p, p, p % 2 == 0 and p in (2, 4, 6, 8, 12)) for p in range(2, 13)],
              [(p, p, p in (16, 20)) for p in range(2, 21)],
              [(p, 2, p in (4, 6, 8, 12, 16, 24)) for p in range(2, 25)]]
    res = json.loads((ps.OUT / "surfaces.json").read_text())["surfaces"]
    with ProcessPoolExecutor(4) as ex:
        L = ex.map(lawson, chains)
        d = ex.map(doubling, [r for r in res if r["group"] == "B4"])
        # one representative of every V4-orbit of great circles, up to permutations of the axes
        g = np.arange(0, 25) / 24
        grid = [[ps.unit(np.array([x, y, 1.0])) for x in g if x <= y] for y in g]
        sc = ex.map(scan, grid)
        out["lawson"] = []
        for r in (r for c in L for r in c):
            out["lawson"].append(r)
            print("xi %d,%d genus %d Q8 %s nu_odd %.4f (corr %.4f)" % (
                r["p"] - 1, r["q"] - 1, r["genus"], r["Q8"], r["nu_odd"], r["correction"]),
                np.round(r["odd"], 3), flush=True)
        out["doubling"] = list(d)
        print(out["doubling"], flush=True)
        s = sorted(v for row in sc for v in row)
    out["tori"] = {"count": len(s), "min": s[0], "max": s[-1]}
    print("torus unions:", len(s), "min", s[:4], "max", s[-1])
    print("m tori through two Hopf circles:", [np.round(torus_union(
        [np.array([np.cos(t), np.sin(t), 0]) for t in np.arange(m) * np.pi / m]), 3).tolist()
        for m in (1, 2, 3, 4)])
    (ps.OUT / "small_nu.json").write_text(json.dumps(out))
