"""Does the two-piece property (Ros) separate surfaces with lam_1 = 2 from surfaces with lam_1 < 2?

Counts the connected pieces of M minus a great sphere, over many great spheres, and of M minus the Clifford torus
|z1| = |z2|, for embedded surfaces, for the immersed three-sheet surfaces (unordered_yau.py) and for Lawson's tori.

    python3 numerics/two_piece.py        writes results_gluing/two_piece.json
"""
import json
import multiprocessing as mp

import doubling_yau as dy
import gluing_yau as gy
import index_yau as iy
import numpy as np
import unordered_yau as uy
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components


def closed_unordered(ka, kb, n=14):
    X, T = uy.piece(ka, kb, n)
    a, b, t, sheet = uy.cell(X, ka)
    Q = np.concatenate([T + X[..., 0].size * i for i in range(8)])
    G = [(i, j) for i in range(ka) for j in range(kb)]
    Y = np.concatenate([np.c_[uy.embed(a + 2 * np.pi * i / ka, b + 2 * np.pi * j / kb, t), sheet] for i, j in G])
    idx = gy.weld(Y)
    Z = np.zeros((idx.max() + 1, 5))
    Z[idx] = Y
    return Z[:, :4], idx[np.concatenate([Q + len(a) * g for g in range(len(G))])]


def closed_doubling(m, n=14):
    X, T = dy.quarter(m, n)
    P = X.reshape(-1, 4)
    F = np.concatenate([P * np.array([1, a, 1, b]) for a in (1, -1) for b in (1, -1)])
    Y = np.concatenate([F @ gy.rot(2 * np.pi * i / m, 2 * np.pi * j / m).T for i in range(m) for j in range(m)])
    idx = gy.weld(Y)
    Z = np.zeros((idx.max() + 1, 4))
    Z[idx] = Y
    return Z, idx[np.concatenate([T + len(P) * g for g in range(4 * m * m)])]


def closed_tau(m, k, n=60):
    """Lawson's torus tau_{m,k}, m and k odd, on R^2 / <(pi, pi), (0, 2 pi)>."""
    nx, ny = 2 * n * m // 2, 4 * n
    x, y = np.meshgrid(np.pi * np.arange(nx) / nx, 2 * np.pi * np.arange(ny) / ny, indexing="ij")
    x, y = x.ravel(), y.ravel()
    X = np.stack([np.cos(m * x) * np.cos(y), np.sin(m * x) * np.cos(y), np.cos(k * x) * np.sin(y), np.sin(k * x) * np.sin(y)], 1)
    at = lambda i, j: (i % nx) * ny + (j + (i // nx) * (ny // 2)) % ny
    i, j = np.meshgrid(np.arange(nx), np.arange(ny), indexing="ij")
    i, j = i.ravel(), j.ravel()
    a, b, c, d = at(i, j), at(i + 1, j), at(i + 1, j + 1), at(i, j + 1)
    return X, np.concatenate([np.stack([a, b, c], 1), np.stack([a, c, d], 1)])


def pieces(E, f, small):
    """Components of {f > 0} and of {f < 0} with more than `small` vertices."""
    s = np.sign(np.where(np.abs(f) < 1e-9, 0, f))
    e = E[s[E[:, 0]] == s[E[:, 1]]]
    _, lab = connected_components(coo_matrix((np.ones(len(e)), e.T), (len(f),) * 2), directed=False)
    return int((np.bincount(lab[s > 0]) > small).sum()), int((np.bincount(lab[s < 0]) > small).sum())


def study(job):
    name, kind, args, lam = job
    X, T = dict(xi=lambda m, k: iy.lawson(m, k, 20), glued=lambda *a: gy.build(*a).closed()[:2], double=closed_doubling,
                unordered=closed_unordered, tau=closed_tau)[kind](*args)
    E = np.unique(np.sort(np.concatenate([T[:, [0, 1]], T[:, [1, 2]], T[:, [2, 0]]]), 1), axis=0)
    rng = np.random.default_rng(0)
    # a new piece has a highest point p, and then v is close to cos(s) p + sin(s) nu(p): sample such v too
    N = gy.normals(X, gy.oriented(T))
    V = rng.normal(size=(250, 4))
    i, s = rng.integers(len(X), size=250), rng.uniform(-np.pi / 2, np.pi / 2, 250)
    V = np.r_[V, np.cos(s)[:, None] * X[i] + np.sin(s)[:, None] * N[i]]
    # symmetric directions: some surfaces fall apart only for these
    t = np.r_[np.arange(240) * np.pi / 120, 0.123, 1.234]
    c, s, o = np.cos(t), np.sin(t), 0 * t
    V = np.r_[V, np.stack([c, s, o, o], 1), np.stack([o, o, c, s], 1)]
    V = V / np.linalg.norm(V, axis=1)[:, None]
    worst = max(max(pieces(E, X @ v, 3)) for v in V)
    F = (X[:, :2] ** 2).sum(1) - (X[:, 2:] ** 2).sum(1)
    out = dict(name=name, embedded=kind not in ("tau", "unordered"), lam=lam, spheres=len(V), side=worst,
               torus=pieces(E, F, 3))
    print(out, flush=True)
    return out


JOBS = [("Lawson xi_2,1", "xi", (2, 1), 2), ("Lawson xi_2,2", "xi", (2, 2), 2), ("glued tori, genus 9", "glued", (2, 1, 1, 16), 2),
        ("doubling, genus 26", "double", (5,), 2), ("doubling, genus 37", "double", (6,), 2),
        ("out of order, genus 31", "unordered", (3, 5), 0.940), ("out of order, genus 49", "unordered", (4, 6), 1.146),
        ("out of order, genus 81", "unordered", (5, 8), 1.228), ("Lawson tau_3,1", "tau", (3, 1), 0.746),
        ("Lawson tau_5,3", "tau", (5, 3), 0.249)]

if __name__ == "__main__":
    with mp.Pool(4) as pool:
        R = pool.map(study, JOBS, chunksize=1)
    (gy.OUT / "two_piece.json").write_text(json.dumps(R, indent=1) + "\n")
