"""Münzner-style focal geometry of Lawson surfaces xi_{m,k} in S^3 (Yau lambda_1 attack).

For an isoparametric minimal hypersurface with g principal curvatures, Münzner gives:
the focal submanifolds M+- lie at spherical distance pi/(2g) on each side, the normal
geodesics realise it, and the focal radius arccot(kappa_max) equals that distance.
Tang-Yan's proof of lambda_1 = n uses exactly this tube structure.

For a general embedded minimal Sigma we measure the analogues:
  rho   = arccot(kappa_max)          (first focal distance along normals)
  W+-   = max dist(p, Sigma) over each complementary domain (cut-locus depth)
  ratio = rho / W  (= 1 for isoparametric; Heintze-Karcher type tube arguments need it)
and compare with the spectral gap delta = lambda_5 - 2 from yau_lawson_lambda1.py.

Usage: python3 numerics/yau_focal_width.py --surfaces 1,1 2,1 --n 24 --samples 300000
"""
import argparse
import json
import math
import sys

import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components
from scipy.spatial import cKDTree

sys.path.insert(0, "scripts")
from yau_lawson_lambda1 import assemble, lawson_corners, plateau_piece  # noqa: E402


def geo(chord):
    return 2 * np.arcsin(np.clip(chord / 2, 0, 1))


def tri_normals(V, F):
    """Unit normal in T S^3, orthogonal to x, e1, e2 (generalised cross product)."""
    x = V[F].mean(1)
    e1 = V[F[:, 1]] - V[F[:, 0]]
    e2 = V[F[:, 2]] - V[F[:, 0]]
    M = np.stack([x, e1, e2], 1)  # (T,3,4)
    N = np.empty((len(F), 4))
    for c in range(4):
        cols = [d for d in range(4) if d != c]
        N[:, c] = (-1) ** c * np.linalg.det(M[:, :, cols])
    return N / np.linalg.norm(N, axis=1, keepdims=True)


def kappa_max(V, F, r_fit):
    """Max principal curvature from local quadratic fits in log coordinates.

    The discrete Plateau grid degenerates (interior points coalesce), so grid
    differences are useless; instead fit h = <log_p q, N> ~ (1/2) II(a, b) on
    the dense surface cloud within geodesic radius r_fit of sampled points p.
    """
    S = surface_cloud(V, F, 3)[0]
    tree = cKDTree(S)
    rng = np.random.default_rng(0)
    vals = []
    for p in S[rng.choice(len(S), min(len(S), 4000), replace=False)]:
        idx = tree.query_ball_point(p, r_fit)
        if len(idx) < 30:
            continue
        Q = S[idx]
        c = np.clip(Q @ p, -1, 1)
        th = np.arccos(c)
        L = Q - c[:, None] * p
        nr = np.linalg.norm(L, axis=1)
        L = L * np.where(nr > 1e-12, th / np.maximum(nr, 1e-12), 0)[:, None]
        Bt = np.linalg.svd(np.vstack([L, p[None]]) - 0, full_matrices=False)
        # tangent PCA: orthonormal basis of p-perp, then PCA there
        P = np.linalg.svd(np.eye(4) - np.outer(p, p))[0][:, :3]
        Y = L @ P
        U = np.linalg.svd(Y - Y.mean(0), full_matrices=False)[2]
        t1, t2, nv = U[0], U[1], U[2]
        a1, b1, h = Y @ t1, Y @ t2, Y @ nv
        A = np.stack([0.5 * a1 ** 2, a1 * b1, 0.5 * b1 ** 2, a1, b1, np.ones_like(a1)], 1)
        co = np.linalg.lstsq(A, h, rcond=None)[0]
        H = np.array([[co[0], co[1]], [co[1], co[2]]])
        vals.append(float(np.abs(np.linalg.eigvalsh(H)).max()))
        del Bt
    v = np.array(vals)
    return float(v.max()), float(np.percentile(v, 99)), float(np.median(v))


def surface_cloud(V, F, s):
    """Barycentric samples (s per edge) of every triangle, projected to S^3."""
    pts = []
    for i in range(s + 1):
        for j in range(s + 1 - i):
            w = np.array([i, j, s - i - j]) / s
            pts.append(w[0] * V[F[:, 0]] + w[1] * V[F[:, 1]] + w[2] * V[F[:, 2]])
    S = np.concatenate(pts)
    S /= np.linalg.norm(S, axis=1, keepdims=True)
    S = np.unique(np.round(S, 9), axis=0)
    e = max(float(np.linalg.norm(V[F[:, a]] - V[F[:, b]], axis=1).max())
            for a, b in [(0, 1), (1, 2), (2, 0)])
    return S, e / s


def widths(V, F, samples, seed, eps_frac=1.5):
    rng = np.random.default_rng(seed)
    S, h = surface_cloud(V, F, 4)
    tree = cKDTree(S)
    P = rng.standard_normal((samples, 4))
    P /= np.linalg.norm(P, axis=1, keepdims=True)
    d = np.empty(samples)
    for s in range(0, samples, 50000):
        d[s:s + 50000] = geo(tree.query(P[s:s + 50000])[0])
    keep = d > eps_frac * max(h, 2 * samples ** (-1 / 3))
    Q, dq = P[keep], d[keep]
    qt = cKDTree(Q)
    r = 2.2 * len(Q) ** (-1 / 3) * (2 * math.pi ** 2) ** (1 / 3)
    pairs = qt.query_pairs(r, output_type="ndarray")
    # only join points if the segment stays off Sigma: both depths exceed half the gap
    gap = geo(np.linalg.norm(Q[pairs[:, 0]] - Q[pairs[:, 1]], axis=1))
    mid = Q[pairs[:, 0]] + Q[pairs[:, 1]]
    mid /= np.linalg.norm(mid, axis=1, keepdims=True)
    dm = geo(tree.query(mid)[0])
    # a segment of length gap crossing Sigma has an interior point within gap/2 of it;
    # endpoints and midpoint all deeper than gap/2 + h keeps it on one side
    ok = (np.minimum(np.minimum(dq[pairs[:, 0]], dq[pairs[:, 1]]), dm) > 0.5 * gap + geo(h))
    pairs = pairs[ok]
    G = coo_matrix((np.ones(len(pairs)), (pairs[:, 0], pairs[:, 1])), shape=(len(Q),) * 2)
    nc, lab = connected_components(G, directed=False)
    sizes = np.bincount(lab)
    big = np.argsort(sizes)[::-1][:2]
    out = []
    for b in big:
        idx = np.where(lab == b)[0]
        j = idx[np.argmax(dq[idx])]
        p, best = Q[j].copy(), dq[j]
        step = 0.05
        for _ in range(400):  # random hill climb on the depth function
            c = p + step * rng.standard_normal(4)
            c /= np.linalg.norm(c)
            dc = geo(tree.query(c)[0])
            if dc > best:
                p, best = c, dc
            else:
                step *= 0.985
        out.append({"frac": float(sizes[b] / len(Q)), "W": float(best),
                    "deep_point": p.round(5).tolist()})
    return out, int(nc), float(geo(h))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--surfaces", nargs="+", default=["1,1", "2,1", "3,1"])
    ap.add_argument("--n", type=int, default=32)
    ap.add_argument("--rfit", type=float, default=0.2)
    ap.add_argument("--iters", type=int, default=4000)
    ap.add_argument("--samples", type=int, default=300000)
    ap.add_argument("--out", default="benchmarks/yau_focal_width.jsonl")
    a = ap.parse_args()
    with open(a.out, "a") as fh:
        for s in a.surfaces:
            m, k = map(int, s.split(","))
            X, T, edges, res = plateau_piece(lawson_corners(m, k), a.n, a.iters)
            V, F, npieces = assemble(X, T, edges)
            km, k99, kmed = kappa_max(V, F, a.rfit)
            rho = math.atan(1 / km)
            sides, nc, h = widths(V, F, a.samples, 1000 * m + k)
            r = {"m": m, "k": k, "n": a.n, "kappa_max": km, "kappa_p99": k99, "kappa_median": kmed, "rho_focal": rho,
                 "sides": sides, "components": nc, "mesh_h": h,
                 "W_min": min(x["W"] for x in sides),
                 "rho_over_Wmin": rho / min(x["W"] for x in sides),
                 "pi_over_2g_iso": math.pi / 4 if m * k == 1 else None,
                 "pi_over_2(m+1)": math.pi / (2 * (m + 1)),
                 "pi_over_2(k+1)": math.pi / (2 * (k + 1))}
            fh.write(json.dumps(r) + "\n")
            fh.flush()
            print(f"xi_{m},{k} kmax={km:.3f} k99={k99:.3f} rho={rho:.4f} "
                  f"W={[round(x['W'], 4) for x in sides]} "
                  f"frac={[round(x['frac'], 3) for x in sides]} comps={nc} h={h:.4f}",
                  flush=True)


if __name__ == "__main__":
    sys.exit(main())
