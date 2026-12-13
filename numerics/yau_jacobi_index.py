"""Discrete Jacobi-operator index on Lawson meshes (plan: route 4, index vs N_{<2}).

Q(u) = int |grad u|^2 - (|A|^2 + 2) u^2. For minimal Sigma in S^3, Gauss gives |A|^2 = 2(1 - K);
K is estimated per vertex by angle defect / lumped area. Index = #negative eigenvalues of
(Stiff - diag(area_i (|A|^2_i + 2))) u = mu M u. Compare with Kapouleas-Wiygul index(xi_{g,1}) = 2g+3
and report slack = index - 5 against N_{<2} = 0.

Usage: python3 numerics/yau_jacobi_index.py --surfaces 1,1 2,1 3,1 --n 12
"""
import argparse
import json
import sys

import numpy as np
import scipy.sparse as sp
from scipy.sparse.linalg import eigsh

from yau_lawson_lambda1 import assemble, fem, lawson_corners, plateau_piece


def angle_defect(V, F):
    nV = len(V)
    ang = np.zeros(nV)
    area = np.zeros(nV)
    for c in range(3):
        i, j, k = F[:, c], F[:, (c + 1) % 3], F[:, (c + 2) % 3]
        u, w = V[j] - V[i], V[k] - V[i]
        cs = (u * w).sum(1) / np.sqrt((u * u).sum(1) * (w * w).sum(1))
        np.add.at(ang, i, np.arccos(np.clip(cs, -1, 1)))
    e1, e2 = V[F[:, 1]] - V[F[:, 0]], V[F[:, 2]] - V[F[:, 0]]
    A = 0.5 * np.sqrt(np.maximum((e1 * e1).sum(1) * (e2 * e2).sum(1) - ((e1 * e2).sum(1)) ** 2, 0))
    for c in range(3):
        np.add.at(area, F[:, c], A / 3)
    return (2 * np.pi - ang) / area, area


def run(m, k, n, iters, neig):
    X, T, edges, _ = plateau_piece(lawson_corners(m, k), n, iters)
    V, F, _ = assemble(X, T, edges)
    Kst, M, _ = fem(V, F)
    Kg, area = angle_defect(V, F)
    A2 = np.maximum(2 * (1 - Kg), 0)
    L = Kst - sp.diags(area * (A2 + 2))
    mu = np.sort(eigsh(L, k=neig, M=M, sigma=-60.0, which="LM")[0])
    idx = int((mu < -1e-3).sum())
    nul = int((np.abs(mu) <= 1e-1).sum())
    return {"surface": f"xi_{m},{k}", "n": n, "vertices": len(V), "index": idx,
            "near_null": nul, "index_KW_2g+3": 2 * m + 3 if k == 1 else None,
            "slack_index_minus_5": idx - 5, "mu": [float(x) for x in mu],
            "intA2": float((area * A2).sum()), "gauss_bonnet_chi": float((Kg * area).sum() / (2 * np.pi))}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--surfaces", nargs="+", default=["1,1", "2,1", "3,1", "4,1", "2,2"])
    ap.add_argument("--n", type=int, default=12)
    ap.add_argument("--iters", type=int, default=3000)
    ap.add_argument("--neig", type=int, default=30)
    ap.add_argument("--out", default="benchmarks/yau_jacobi_index.jsonl")
    a = ap.parse_args()
    with open(a.out, "a") as fh:
        for s in a.surfaces:
            m, k = map(int, s.split(","))
            r = run(m, k, a.n, a.iters, a.neig)
            fh.write(json.dumps(r) + "\n")
            fh.flush()
            print(f"{r['surface']} V={r['vertices']} index={r['index']} KW={r['index_KW_2g+3']} "
                  f"null~{r['near_null']} chi={r['gauss_bonnet_chi']:.3f}", flush=True)


if __name__ == "__main__":
    sys.exit(main())
