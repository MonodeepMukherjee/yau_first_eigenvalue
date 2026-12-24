"""Nodal balancing for minimal surfaces x: Sigma -> S^3 (n = 2).

If -Lap u = lam u and N is a component of {u > 0}, Green's identity with the coordinates gives
    (2 - lam) int_N u x + int_dN |grad u| ds x = 0.
For lam < 2 this is a positive measure, so 0 is interior to conv x(N).  If moreover Sigma meets
every open hemisphere in a connected set (Ros: embedded surfaces), 0 is interior to conv x(Z),
Z = {u = 0}.  Checked here on the immersed Lawson tori tau_{m,k}, the available surfaces with
lam_1 < 2; eigenfunctions with lam > 2 on embedded surfaces are the control.

depth(S) = min over unit v of max_{p in S} <p, v>  (> 0 iff 0 is interior to conv S).
Usage: python3 numerics/nodal_balance.py   (about half a minute on 4 cores)
"""
import os
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import json
import pathlib
import sys
from multiprocessing import Pool

import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components
from scipy.spatial import ConvexHull, QhullError

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path[:0] = [str(ROOT / "numerics"), str(ROOT / "scripts")]
import hessian_resonance as H  # noqa: E402
import lawson_spectrum as L  # noqa: E402

OUT = ROOT / "results_nodal"
NV = 150  # random hemispheres per surface


def depth(P):
    """min over unit v of max <p, v>, from the facets of the hull; 0 if P is degenerate."""
    if len(P) < 6 or np.linalg.svd(P, compute_uv=False)[-1] < 1e-6 * np.sqrt(len(P)):
        return 0.0
    try:
        return float(-ConvexHull(P).equations[:, -1].max())
    except QhullError:
        return 0.0


def components(T, on):
    """Number and labels of the components of the vertex set `on` in the mesh graph."""
    e = np.vstack([T[:, [0, 1]], T[:, [1, 2]], T[:, [2, 0]]])
    e = e[on[e].all(1)]
    g = coo_matrix((np.ones(len(e)), e.T), (len(on), len(on)))
    lab = connected_components(g, directed=False)[1]
    ids = np.unique(lab[on])
    return [on & (lab == i) for i in ids]


def zero_segments(X, T, u):
    """Segments of {u = 0} in the P1 interpolant: end points, triangle index, one u > 0 vertex."""
    s = u[T] > 0
    f = np.where(s.any(1) & ~s.all(1))[0]
    odd = np.where(s[f].sum(1) == 1, s[f].argmax(1), (~s[f]).argmax(1))  # the lone vertex
    a = T[f, odd]
    ends = []
    for q in (1, 2):
        b = T[f, (odd + q) % 3]
        t = (u[a] / (u[a] - u[b]))[:, None]
        ends.append((1 - t) * X[a] + t * X[b])
    pos = np.where(u[a] > 0, a, T[f, (odd + 1) % 3])
    return ends[0], ends[1], f, pos


def balance(X, T, u, lam, N, seg):
    """(2 - lam) int_N u x, int_dN |grad u| x, on the clipped P1 mesh, and their total masses."""
    p, q, f, pos = seg
    # int over {u > 0} of u x: subdivide each triangle finely enough, clip by max(u, 0)
    g = np.arange(12)
    i, j = (w.ravel() for w in np.meshgrid(g, g))
    B = np.vstack([np.c_[i + 1 / 3, j + 1 / 3][i + j < 12], np.c_[i + 2 / 3, j + 2 / 3][i + j < 11]])
    B = np.c_[B / 12, 1 - B.sum(1) / 12]
    tri = np.where(N[T].any(1))[0]
    A = L.fem_area(X, T)
    U = np.maximum(u[T[tri]] @ B.T, 0) * (A[tri] / len(B))[:, None]
    bulk = np.einsum("tq,qa,tad->d", U, B, X[T[tri]])
    # gradient of u on the crossed triangles of dN
    k = N[pos]
    p, q, f = p[k], q[k], f[k]
    e1, e2 = X[T[f, 1]] - X[T[f, 0]], X[T[f, 2]] - X[T[f, 0]]
    d1, d2 = u[T[f, 1]] - u[T[f, 0]], u[T[f, 2]] - u[T[f, 0]]
    a, b, c = (e1 * e1).sum(1), (e1 * e2).sum(1), (e2 * e2).sum(1)
    grad = np.sqrt((c * d1 ** 2 - 2 * b * d1 * d2 + a * d2 ** 2) / (a * c - b * b))
    w = grad * np.linalg.norm(p - q, axis=1)
    return (2 - lam) * bulk, w @ ((p + q) / 2), abs(2 - lam) * U.sum(), w.sum()


def study(job):
    name, kind, p = job
    X, T, *_ = H.lawson_mesh(*p) if kind == "xi" else H.tau_mesh(*p)
    F = L.fem(X, T)
    lam, U = L.lowest(F["K"], F["M"], 26)
    keep = L.coord_overlap(X, F["M"], U) < 0.5
    keep[0] = False
    rng = np.random.default_rng(0)
    v = rng.normal(size=(NV, 4))
    v = np.vstack([v / np.linalg.norm(v, axis=1, keepdims=True), np.eye(4), -np.eye(4)])
    pieces = [len(components(T, X @ w > 1e-9)) for w in v]
    # random elements of each eigenspace, so that symmetry does not balance them for free
    rows, below, witness = [], [], []
    for c in L.clusters(lam[keep], 1e-2):
        c = np.where(keep)[0][c]
        for rep in range(3 if len(c) > 1 else 1):
            u = U[:, c] @ (rng.normal(size=len(c)) if len(c) > 1 else np.ones(1))
            mu = float(lam[c].mean())
            seg = zero_segments(X, T, u)
            Z = np.vstack(seg[:2])
            for sgn in (1, -1):
                w, sg = sgn * u, zero_segments(X, T, sgn * u)
                doms = components(T, w > 0)
                for N in doms:
                    b, s, mb, ms = balance(X, T, w, mu, N, sg)
                    rows.append(dict(lam=mu, sign=sgn, n_domains=len(doms), depth=depth(X[N]),
                                     residual=float(np.linalg.norm(b + s) / (mb + ms)),
                                     each_term=float(np.linalg.norm(s) / (mb + ms)),
                                     nodal_set_depth=depth(Z)))
            if mu < 1.9:
                below.append(rows[-1]["nodal_set_depth"])
                # least singular direction of Z: a hemisphere that (almost) misses Z
                w = np.linalg.svd(Z, full_matrices=False)[2][-1]
                witness.append(max(len(components(T, X @ w > 0.02)),
                                   len(components(T, X @ w < -0.02))))
    lo = [r for r in rows if r["lam"] < 1.9]
    hi = [r for r in rows if r["lam"] > 2.1]
    return dict(name=name, embedded=kind == "xi", V=len(X), lam_next=float(lam[keep].min()),
                max_pieces=max(pieces), frac_two_piece=float(np.mean(np.array(pieces) == 1)),
                below=dict(count=len(lo), min_depth=min((r["depth"] for r in lo), default=None),
                           min_nodal_set_depth=min(below, default=None),
                           pieces_of_hemisphere_missing_Z=witness,
                           max_residual=max((r["residual"] for r in lo), default=None),
                           max_term=max((r["each_term"] for r in lo), default=None)),
                above=dict(count=len(hi), in_hemisphere=sum(r["depth"] <= 0 for r in hi),
                           max_residual=max((r["residual"] for r in hi), default=None),
                           max_term=max((r["each_term"] for r in hi), default=None)),
                domains=rows)


JOBS = ([("tau_%d_%d" % (m, k), "tau", (m, k, a, b)) for m, k, a, b in
         ((3, 1, 180, 60), (5, 1, 240, 48), (5, 3, 240, 48), (7, 3, 300, 44))]
        + [("xi_%d_%d" % (m, k), "xi", (m, k, n)) for m, k, n in
           ((1, 1, 24), (1, 2, 16), (2, 2, 12), (1, 5, 12), (3, 3, 8), (2, 5, 8))])

if __name__ == "__main__":
    OUT.mkdir(exist_ok=True)
    with Pool(4) as pool:
        recs = pool.map(study, JOBS, chunksize=1)
    for r in recs:
        print({k: v for k, v in r.items() if k != "domains"})
    (OUT / "nodal_balance.json").write_text(json.dumps(recs, indent=1))
