"""Identify the 2 + 2/m mode on xi_{m,1}: sector, neck concentration, angular Fourier content.

Usage: python3 numerics/yau_gap_mode.py --m 2 3 4 5 --n 16
"""
import argparse, itertools, json, sys
import numpy as np
import scipy.sparse as sp
from scipy.sparse.linalg import eigsh
from yau_jacobi_index import angle_defect, shape_A2
from yau_lawson_lambda1 import assemble, fem, lawson_corners, plateau_piece
from yau_sector_gap import symmetries, sector_basis


def run(m, n, iters):
    X, T, edges, _ = plateau_piece(lawson_corners(m, 1), n, iters)
    V, F, _ = assemble(X, T, edges)
    K, M, _ = fem(V, F)
    _, area = angle_defect(V, F)
    A2 = shape_A2(V, F)
    h = np.median(np.linalg.norm(V[F[:, 0]] - V[F[:, 1]], axis=1))
    gens, _ = symmetries(V, m, 1, 0.05 * h)
    perms = [p for _, p in gens]
    best = None
    for chi in itertools.product([1, -1], repeat=len(perms)):
        B = sector_basis(len(V), perms, chi)
        lam, vec = eigsh(B.T @ K @ B, k=6, M=B.T @ M @ B, sigma=-0.01, which="LM")
        o = np.argsort(lam); lam, vec = lam[o], vec[:, o]
        for l, v in zip(lam, vec.T):
            if l > 0.05 and abs(l - 2) > 0.1 and (best is None or l < best[0]):
                best = (l, B @ v, list(chi))
    lam, u, chi = best
    w = area * u ** 2; w /= w.sum()
    neck = A2 > np.quantile(A2, 0.9)  # top 10% |A|^2 = neck region
    r1 = np.hypot(V[:, 0], V[:, 1]); r2 = np.hypot(V[:, 2], V[:, 3])
    t1 = np.arctan2(V[:, 1], V[:, 0]); t2 = np.arctan2(V[:, 3], V[:, 2])
    def four(t, K=12):
        c = np.array([abs((w * 0 + area * u * np.exp(-1j * j * t)).sum()) for j in range(K)])
        return (c ** 2 / (c ** 2).sum()).round(3).tolist()
    # correlation with simple candidates
    cands = {"r1^2-r2^2": r1 ** 2 - r2 ** 2, f"cos({m+1}t2)": np.cos((m + 1) * t2),
             f"sin({m+1}t2)": np.sin((m + 1) * t2), "|A|^2-mean": A2 - (area * A2).sum() / area.sum()}
    corr = {}
    for kk, f in cands.items():
        corr[kk] = float(abs((area * u * f).sum()) / np.sqrt((area * u * u).sum() * (area * f * f).sum()))
    return {"m": m, "n": n, "lam": float(lam), "m_gap": float(m * (lam - 2)), "chi": chi,
            "mass_in_neck_top10pct": float(w[neck].sum()), "mass_r1_gt_r2": float(w[r1 > r2].sum()),
            "fourier_t1": four(t1), "fourier_t2": four(t2), "corr": corr}


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--m", nargs="+", type=int, default=[2, 3, 4, 5])
    ap.add_argument("--n", type=int, default=16)
    ap.add_argument("--iters", type=int, default=3000)
    a = ap.parse_args()
    with open("benchmarks/yau_gap_mode.jsonl", "a") as fh:
        for m in a.m:
            r = run(m, a.n, a.iters)
            fh.write(json.dumps(r) + "\n"); fh.flush()
            print(json.dumps(r), flush=True)
