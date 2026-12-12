"""FEM check of Yau's first-eigenvalue conjecture on Lawson surfaces xi_{m,k} in S^3.

Construction (Lawson 1970): C1, C2 orthogonal great circles; P_i on C1 spaced pi/(k+1),
Q_j on C2 spaced pi/(m+1). The Plateau solution in the geodesic quadrilateral
P1 Q1 P2 Q2 is computed by discrete area minimisation (points normalised to S^3),
then extended by Schwarz reflection across the boundary great-circle arcs.
On the closed mesh we compute P1-FEM Laplace eigenvalues (cotan stiffness,
consistent mass). Yau predicts lambda_1 = 2 with the coordinate functions in the eigenspace.

Usage: python3 numerics/yau_lawson_lambda1.py --surfaces 1,1 2,1 ... --n 24
"""
import argparse
import json
import math
import sys

import numpy as np
import scipy.sparse as sp
from scipy.optimize import minimize
from scipy.sparse.linalg import eigsh


def quad_mesh(n):
    idx = np.arange((n + 1) ** 2).reshape(n + 1, n + 1)
    tris = []
    for i in range(n):
        for j in range(n):
            a, b, c, d = idx[i, j], idx[i + 1, j], idx[i + 1, j + 1], idx[i, j + 1]
            # alternate diagonals for symmetry
            if (i + j) % 2 == 0:
                tris += [(a, b, c), (a, c, d)]
            else:
                tris += [(a, b, d), (b, c, d)]
    return np.array(tris)


def tri_area_grad(Y, T):
    e1 = Y[T[:, 1]] - Y[T[:, 0]]
    e2 = Y[T[:, 2]] - Y[T[:, 0]]
    a11 = (e1 * e1).sum(1)
    a22 = (e2 * e2).sum(1)
    a12 = (e1 * e2).sum(1)
    G = np.maximum(a11 * a22 - a12 ** 2, 1e-30)
    A = 0.5 * np.sqrt(G)
    f = 1.0 / (4 * A)
    g1 = (f * 2)[:, None] * (a22[:, None] * e1 - a12[:, None] * e2)
    g2 = (f * 2)[:, None] * (a11[:, None] * e2 - a12[:, None] * e1)
    g = np.zeros_like(Y)
    np.add.at(g, T[:, 1], g1)
    np.add.at(g, T[:, 2], g2)
    np.add.at(g, T[:, 0], -g1 - g2)
    return A.sum(), g


def lawson_corners(m, k):
    P1 = np.array([1.0, 0, 0, 0])
    P2 = np.array([math.cos(math.pi / (k + 1)), math.sin(math.pi / (k + 1)), 0, 0])
    Q1 = np.array([0, 0, 1.0, 0])
    Q2 = np.array([0, 0, math.cos(math.pi / (m + 1)), math.sin(math.pi / (m + 1))])
    return P1, Q1, P2, Q2


def corners_from_gram(G):
    """Unit vectors in R^4 with prescribed Gram matrix (Cholesky)."""
    L = np.linalg.cholesky(G)
    return tuple(L[i] for i in range(4))


# KPS genus-6 quadrilateral: all edges pi/4, angles pi/3, pi/2, pi/3, pi/2
# (Schulz-Wiygul arXiv:2507.22531 Prop. 5.16 + umbilic/great-circle count).
C, H = math.cos(math.pi / 4), 0.5
KPS6_GRAM = np.array([[1, C, H, C], [C, 1, C, 0.75], [H, C, 1, C], [C, 0.75, C, 1.0]])
# Alternative (all angles pi/3) kept to show it does not close up.
ALT_GRAM = np.array([[1, C, .75, C], [C, 1, C, .75], [.75, C, 1, C], [C, .75, C, 1.0]])


def plateau_piece(corners, n, iters):
    P1, Q1, P2, Q2 = corners
    u = np.linspace(0, 1, n + 1)
    U, V = np.meshgrid(u, u, indexing="ij")
    U, V = U[..., None], V[..., None]
    X = ((1 - U) * (1 - V) * P1 + U * (1 - V) * Q1 + U * V * P2 + (1 - U) * V * Q2)
    X = X.reshape(-1, 4)
    X /= np.linalg.norm(X, axis=1, keepdims=True)
    T = quad_mesh(n)
    ii, jj = np.meshgrid(np.arange(n + 1), np.arange(n + 1), indexing="ij")
    interior = ((ii > 0) & (ii < n) & (jj > 0) & (jj < n)).ravel()
    free = np.where(interior)[0]

    # Pinkall-Polthier-type fixed point for Delta X = -2X (minimal in S^3):
    # K_ff X_f = 2 (M X_old)_f - K_fb X_b with the current mesh's cotan matrices,
    # then renormalise to S^3. Keeps the mesh regular (no tangential collapse).
    from scipy.sparse.linalg import spsolve
    fixed = np.where(~interior)[0]
    hist = []
    for it in range(iters):
        K, Mm, area = fem(X, T)
        K = K.tocsr()
        Kff = K[free][:, free]
        rhs = 2 * (Mm @ X)[free] - K[free][:, fixed] @ X[fixed]
        Xn = spsolve(Kff.tocsc(), rhs)
        Xn /= np.linalg.norm(Xn, axis=1, keepdims=True)
        step = np.abs(Xn - X[free]).max()
        X[free] = 0.5 * X[free] + 0.5 * Xn
        X[free] /= np.linalg.norm(X[free], axis=1, keepdims=True)
        hist.append(area)
        if step < 1e-10:
            break
    res = type("R", (), {"success": step < 1e-8, "nit": it, "step": step})()
    edges = [(P1, Q1), (Q1, P2), (P2, Q2), (Q2, P1)]
    return X, T, edges, res


def reflection(a, b):
    e1 = a / np.linalg.norm(a)
    e2 = b - (b @ e1) * e1
    e2 /= np.linalg.norm(e2)
    Pi = np.outer(e1, e1) + np.outer(e2, e2)
    return 2 * Pi - np.eye(4)


def assemble(X, T, edges, max_pieces=4000):
    gens = [reflection(a, b) for a, b in edges]
    key = lambda M: tuple(np.round((X.mean(0) @ M.T), 8))
    seen = {key(np.eye(4)): np.eye(4)}
    frontier = [np.eye(4)]
    while frontier:
        new = []
        for M in frontier:
            for R in gens:
                M2 = R @ M
                kk = key(M2)
                if kk not in seen:
                    seen[kk] = M2
                    new.append(M2)
        frontier = new
        if len(seen) > max_pieces:
            raise RuntimeError("group orbit too large")
    mats = list(seen.values())
    allX = np.concatenate([X @ M.T for M in mats])
    allT = np.concatenate([T + i * len(X) for i in range(len(mats))])
    # merge duplicate vertices
    from scipy.sparse.csgraph import connected_components
    from scipy.spatial import cKDTree
    pairs = cKDTree(allX).query_pairs(1e-6, output_type="ndarray")
    nA = len(allX)
    adj = sp.coo_matrix((np.ones(len(pairs)), (pairs[:, 0], pairs[:, 1])), shape=(nA, nA))
    _, lab = connected_components(adj, directed=False)
    _, first, inv = np.unique(lab, return_index=True, return_inverse=True)
    V = allX[first]
    F = inv.ravel()[allT]
    return V, F, len(mats)


def fem(V, F):
    nV = len(V)
    I, J, S, M = [], [], [], []
    area = 0.0
    for c in range(3):
        i, j, k = F[:, c], F[:, (c + 1) % 3], F[:, (c + 2) % 3]
        u = V[i] - V[k]
        w = V[j] - V[k]
        uu, ww, uw = (u * u).sum(1), (w * w).sum(1), (u * w).sum(1)
        cr = np.sqrt(np.maximum(uu * ww - uw ** 2, 1e-30))
        cot = uw / cr
        I += [i, j, i, j]
        J += [j, i, i, j]
        S += [-0.5 * cot, -0.5 * cot, 0.5 * cot, 0.5 * cot]
    e1 = V[F[:, 1]] - V[F[:, 0]]
    e2 = V[F[:, 2]] - V[F[:, 0]]
    A = 0.5 * np.sqrt(np.maximum((e1 * e1).sum(1) * (e2 * e2).sum(1)
                                 - ((e1 * e2).sum(1)) ** 2, 0))
    area = A.sum()
    for a in range(3):
        for b in range(3):
            I.append(F[:, a])
            J.append(F[:, b])
            M.append(A / 6 if a == b else A / 12)
    K = sp.csr_matrix((np.concatenate(S), (np.concatenate(I[:4 * 3]),
                                           np.concatenate(J[:4 * 3]))), shape=(nV, nV))
    Mm = sp.csr_matrix((np.concatenate(M), (np.concatenate(I[12:]),
                                            np.concatenate(J[12:]))), shape=(nV, nV))
    return K, Mm, area


def euler_char(F, nV):
    E = set()
    for a, b in [(0, 1), (1, 2), (2, 0)]:
        for x, y in zip(F[:, a], F[:, b]):
            E.add((min(x, y), max(x, y)))
    return nV - len(E) + len(F)


def run(m, k, n, iters, neig, corners=None, name=None):
    if corners is None:
        corners = lawson_corners(m, k)
    X, T, edges, res = plateau_piece(corners, n, iters)
    V, F, npieces = assemble(X, T, edges)
    chi = euler_char(F, len(V))
    K, M, area = fem(V, F)
    # embeddedness proxy: vertices close in R^4 but far apart along the mesh
    from scipy.spatial import cKDTree
    h = np.median(np.linalg.norm(V[F[:, 0]] - V[F[:, 1]], axis=1))
    near = cKDTree(V).query_pairs(0.3 * h, output_type="ndarray")
    vals, vecs = eigsh(K, k=neig, M=M, sigma=-0.01, which="LM")
    order = np.argsort(vals)
    vals = vals[order]
    vecs = vecs[:, order]
    # Rayleigh quotients of coordinate functions
    rq = [float((V[:, c] @ (K @ V[:, c])) / (V[:, c] @ (M @ V[:, c]))) for c in range(4)]
    # mesh-mean-curvature proxy: |Lap x + 2x| relative
    nonzero = vals[1:]
    lam1 = float(nonzero[0])
    below = int((nonzero < 2 - 0.05).sum())
    cluster = [float(v) for v in nonzero if abs(v - 2) < 0.15]
    above = [float(v) for v in nonzero if v >= 2.15]
    return {
        "surface": name or f"xi_{m},{k}", "m": m, "k": k,
        "genus_expected": m * k if name is None else None, "genus_mesh": (2 - chi) // 2,
        "n_per_piece": n, "pieces": npieces, "vertices": len(V), "area": float(area),
        "plateau_converged": bool(res.success), "close_vertex_pairs": int(len(near)), "lambda": [float(v) for v in vals],
        "lambda1": lam1, "eigs_below_1.95": below, "mult_near_2": len(cluster),
        "next_above_2": above[0] if above else None, "coord_rayleigh": rq,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--surfaces", nargs="+", default=["1,1", "2,1", "3,1", "4,1",
                                                      "2,2", "3,2", "3,3"])
    ap.add_argument("--n", type=int, default=20)
    ap.add_argument("--iters", type=int, default=4000)
    ap.add_argument("--neig", type=int, default=14)
    ap.add_argument("--out", default="benchmarks/yau_lawson_lambda1.jsonl")
    a = ap.parse_args()
    with open(a.out, "a") as fh:
        for s in a.surfaces:
            if s in ("kps6", "alt"):
                G = KPS6_GRAM if s == "kps6" else ALT_GRAM
                r = run(0, 0, a.n, a.iters, a.neig, corners_from_gram(G), s)
                m = k = 0
            else:
                m, k = map(int, s.split(","))
                r = run(m, k, a.n, a.iters, a.neig)
            fh.write(json.dumps(r) + "\n")
            fh.flush()
            print(f"{r['surface']} g={r['genus_mesh']} pieces={r['pieces']} V={r['vertices']} "
                  f"area={r['area']:.4f} lam1={r['lambda1']:.4f} "
                  f"close={r['close_vertex_pairs']} mult~2={r['mult_near_2']} below={r['eigs_below_1.95']} "
                  f"next={r['next_above_2']}", flush=True)
            print("   eigs:", np.round(r["lambda"], 4).tolist(), flush=True)


if __name__ == "__main__":
    sys.exit(main())
