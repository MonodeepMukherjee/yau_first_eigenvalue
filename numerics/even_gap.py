"""The Hessian gap T >= 2 W on densities that are even under the mirrors of an embedded minimal surface.

For an eigenfunction u with lam < 2 of an embedded surface, u is even under every mirror symmetry (NodalBalance.lean).
So T >= 2 W is needed only for even densities.  This script compares
    kappa      = min T / W over all densities orthogonal to 1 and the coordinates,
    kappa_even = the same over those that are even under one mirror, or under all mirrors,
in the span of the first K eigenfunctions (mu = 3; for surfaces with crossings T stands for T + 2 X).

    python3 numerics/even_gap.py        writes results_hessian/even_gap.json (two to three minutes)
"""
import os
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import json
import multiprocessing as mp
import sys
import time

import numpy as np
from scipy.linalg import eigh
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components
from scipy.spatial import cKDTree

import crossing_yau as cy
import doubling_yau as dy
import gluing_yau as gy
import hessian_resonance as hr

L = hr.L
EVEN = 60                                                              # number of even eigenfunctions


def isometries(X, base, G):
    """Permutations of the vertices, enough of them to cover the surface by copies of the base."""
    tree, seen, perms = cKDTree(X), np.zeros(len(X), bool), []
    for g in G:
        d, p = tree.query(X @ g.T)
        assert d.max() < 1e-6
        if not seen[p[base]].all():
            perms.append(p)
            seen[p[base]] = True
    assert seen.all()
    return perms


def mirrors(X, m1, m2):
    """Mirrors v^perp of the vertex set with v in one of the two coordinate planes: {name: permutation}."""
    tree, out = cKDTree(X), {}
    for plane, m in ((0, m1), (1, m2)):
        for i in range(2 * m):
            v = np.zeros(4)
            v[2 * plane:2 * plane + 2] = np.cos(np.pi * i / (2 * m)), np.sin(np.pi * i / (2 * m))
            d, p = tree.query(X - 2 * np.outer(X @ v, v))
            if d.max() < 1e-6:
                out[f"{'ab'[plane]}{90 * i / m:g}"] = p
    return out


def lawson(m, k, n):
    X, T, base, perms = hr.lawson_mesh(m, k, n)
    return X, T, base, perms, mirrors(X, k + 1, m + 1)


def doubled(m, n):
    """The Clifford torus doubled with m x m necks."""
    P, T = dy.quarter(m, n)
    P = P.reshape(-1, 4)
    G = [gy.rot(2 * np.pi * i / m, 2 * np.pi * j / m) @ np.diag([1.0, a, 1, b])
         for i in range(m) for j in range(m) for a in (1, -1) for b in (1, -1)]
    Y = np.concatenate([P @ g.T for g in G])
    idx = gy.weld(Y)
    X = np.zeros((idx.max() + 1, 4))
    X[idx] = Y
    tri = idx[np.concatenate([T + len(P) * i for i in range(len(G))])]
    base = np.unique(idx[:len(P)])
    return X, tri, base, isometries(X, base, G), mirrors(X, m, m)


def crossed(ka, kb, n):
    """The surfaces out of order.  Mirrors act on the abstract surface: 'a swap' exchanges the two crossing sheets."""
    X, lab, T, base, Tb, perms, mirror = cy.closed(ka, kb, n)
    tree = cKDTree(np.c_[X, lab])
    ref = {"b": tree.query(np.c_[X * [1, 1, 1, -1], lab]), "a keep": tree.query(np.c_[X * [1, -1, 1, 1], lab])}
    M = {k: p for k, (d, p) in ref.items() if d.max() < 1e-6}
    M["a swap"] = mirror
    return X, T, np.unique(base), perms, M


def all_mirrors(M, perms):
    """The given mirrors and their conjugates under the isometries."""
    return [g[q[np.argsort(g)]] for q in M.values() for g in perms] + list(M.values())


def study(job):
    kind, *p, K = job
    t0 = time.time()
    X, T, base, perms, M = dict(xi=lawson, doubled=doubled, crossed=crossed)[kind](*p)
    F = L.fem(X, T)
    lam, U = L.lowest(F["K"], F["M"], max(K, 6) + 1)
    K = len(lam) - 1
    # densities even under all mirrors: constant on the orbits, so many of them cost little
    i = np.arange(len(X))
    orb = connected_components(sum(coo_matrix((np.ones(len(X)), (i, q)), (len(X),) * 2) for q in all_mirrors(M, perms)), directed=False)[1]
    B = coo_matrix((np.ones(len(X)), (i, orb))).tocsr()
    lame, Ue = L.lowest((B.T @ F["K"] @ B).tocsc(), (B.T @ F["M"] @ B).tocsc(), min(EVEN, B.shape[1] // 2) + 1)
    lame, Ue = lame[1:], B @ Ue[:, 1:]
    ov = L.coord_overlap(X, F["M"], U)
    coord = np.sort(np.argsort(-ov)[:4])
    rest = np.setdiff1d(np.arange(1, K + 1), coord)
    MU = F["M"] @ U
    SU = hr.single_layer(X, T, F["A"], np.c_[U, Ue], [3.0], base, perms)[0]
    Se = Ue.T @ (F["M"] @ SU[:, K + 1:])
    Se = (Se + Se.T) / 2
    Ae = (lame[:, None] + lame[None]) * Se - 2 * Se
    q = min(EVEN, int(orb.max() + 1) // 8)                             # modes that the mesh of one cell resolves
    even = dict(modes=q, lam=float(lame[0]), kappa=float(eigh(Ae[:q, :q], Se[:q, :q], eigvals_only=True)[0]), top=float(lame[-1]), S_min=float(np.linalg.eigvalsh(Se)[0]),
                conv={q: float(eigh(Ae[:q, :q], Se[:q, :q], eigvals_only=True)[0]) for q in (5, 10, 15, 20, 30, 40, 50, EVEN) if q <= len(lame)}, cell=int(orb.max() + 1),
                high=(np.diag(Se) * 2 * np.sqrt(lame)).tolist(),       # tends to 1 on a smooth surface
                coordinates=float(np.abs(Ue.T @ (F["M"] @ X)).max()))
    S = (MU.T @ SU[:, :K + 1])[np.ix_(rest, rest)]
    S, l = (S + S.T) / 2, lam[rest]
    A = (l[:, None] + l[None]) * S - 2 * S

    def odd(q):
        r = (MU.T @ U[q])[np.ix_(rest, rest)]
        return np.eye(len(rest)) - (r + r.T) / 2                       # 0 on even, 2 on odd densities

    def kappa(D):
        w, V = np.linalg.eigh(D)
        V = V[:, w < 1e-2]
        w, Y = eigh(V.T @ A @ V, V.T @ S @ V)
        return dict(kappa=float(w[0]), lam=float(np.linalg.eigvalsh((V.T * l) @ V)[0]), dim=V.shape[1]), V @ Y[:, 0]
    D = {k: odd(q) for k, q in M.items()}
    al, phi = kappa(np.zeros((len(rest),) * 2))
    one = {k: kappa(d)[0]["kappa"] for k, d in D.items()}
    # which pair of eigenfunctions comes closest to breaking T >= 2 W, and what the worst density is made of
    a, r = l - 2, np.abs(S) / np.sqrt(np.outer(np.diag(S), np.diag(S)))
    lim = 2 * np.sqrt(np.outer(a, a).clip(0)) / (a[:, None] + a[None]).clip(1e-9)
    np.fill_diagonal(r, 0)
    i, j = np.unravel_index((r / lim.clip(1e-9)).argmax(), r.shape)
    pair = dict(lam=[float(l[i]), float(l[j])], rho=float(r[i, j]), limit=float(lim[i, j]))
    share = phi ** 2 / (phi @ phi)
    low = l < l[0] + 0.05
    worst = dict(low=float(l[0]), share_low=float(share[low].sum()), mean_lam_rest=float((share * l)[~low].sum() / share[~low].sum()))
    depth = None
    if (kind, *p) in DEPTH:
        depth = {}
        for name, f in (("first", U[:, rest[0]]), ("worst", U[:, rest] @ phi)):
            d, v = cy.sampled_T(X, T, f, raw=True)
            v[d < 0.03] = v[(d >= 0.03) & (d < 0.06)].mean()
            depth[name] = [[hi, float((d < hi).mean()), float(v[d < hi].sum() / v.sum())] for hi in (0.05, 0.1, 0.2, 0.4)]
    out = dict(pair=pair, worst=worst, depth=depth, kind=kind, p=p, K=K, V=len(X), genus=int(round(1 - (len(X) - len(T) / 2) / 2)), all=al, even=even,
               one=one, first_parity={k: float(1 - d[0, 0]) for k, d in D.items()},
               minimiser_parity={k: float(1 - phi @ d @ phi / (phi @ phi)) for k, d in D.items()},
               S_min=float(np.linalg.eigvalsh(S)[0]), seconds=round(time.time() - t0, 1))
    print(kind, p, "genus", out["genus"], "V", len(X), "mirrors", len(M), "all %.3f (lam %.3f)" % (al["kappa"], al["lam"]),
          "modes", q, "even %.3f (lam %.3f)" % (even["kappa"], even["lam"]), {k: round(v, 3) for k, v in even["conv"].items()}, "cell", even["cell"], "Smin %.1e x %.1e top %.0f" % (even["S_min"], even["coordinates"], even["top"]), "one mirror: %.3f .. %.3f" % (min(one.values()), max(one.values())),
          {k: round(v, 3) for k, v in one.items()} if len(one) < 5 else "", "pair", {k: np.round(v, 3) for k, v in pair.items()}, "worst", {k: round(v, 3) for k, v in worst.items()}, depth or "", "first", {k: round(v, 2) for k, v in out["first_parity"].items()}
          if len(one) < 5 else "", out["seconds"], flush=True)
    return out


DEPTH = {("xi", 2, 2, 12), ("xi", 1, 9, 12), ("xi", 1, 24, 8)}
JOBS = [("doubled", 5, 8, 100), ("xi", 1, 24, 12, 160), ("crossed", 3, 5, 8, 60), ("crossed", 3, 5, 6, 60), ("doubled", 5, 6, 100),
        ("doubled", 4, 8, 100), ("doubled", 4, 6, 100), ("xi", 1, 24, 8, 160), ("xi", 1, 17, 12, 160), ("xi", 1, 9, 12, 160),
        ("xi", 1, 9, 8, 160), ("xi", 1, 2, 12, 160), ("xi", 1, 5, 12, 160), ("xi", 2, 8, 8, 160), ("xi", 3, 3, 8, 160),
        ("xi", 3, 3, 12, 160), ("xi", 2, 2, 12, 160)]

if __name__ == "__main__":
    with mp.Pool(4) as pool:
        S = pool.map(study, JOBS, chunksize=1)
    sides = []
    for j, l in ((1, 0), (1, 1), (2, 1), (2, 0)):                      # Clifford torus, harmonic extension, closed form
        x = hr.clifford_mode(j, l, 0.0)
        sides.append(dict(mode=[j, l], lam=2 * (j * j + l * l), T=[y["T"] for y in x], W=[y["flux"] for y in x]))
        print(sides[-1])
    (hr.OUT / "even_gap.json").write_text(json.dumps(dict(sides=sides, surfaces=S), indent=1) + "\n")
    sys.exit()
