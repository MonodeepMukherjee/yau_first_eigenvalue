"""Numerical cross-checks for the four sheaf pillars on minimal surfaces in S^3 (n = 2).

Surfaces: the Clifford torus (exact flat mesh) and Lawson surfaces xi_{m,1} (Plateau
pieces from numerics/yau_lawson_lambda1.py, coarse mesh). For each surface:

(a) microlocal symbol energy: Rayleigh quotients int |grad u|^2 / int u^2 of the low modes,
    i.e. the phase-space average of |xi|^2 = -sigma_2(Delta + lambda);
(b) perverse nodal stratification of the first eigenfunction: number of nodal domains
    (graph components of {u > 0} and {u < 0}), regular nodal points (sign-changing edges)
    and near-singular nodal points (|u| and |grad u| both small);
(c) Cech hemisphere restriction rank: rank of the coordinate restriction iota^* on Sigma and
    on Sigma cap H_a^+- for each of the 2(n+2) = 8 hemispheres;
(d) Verdier boundary flux pairing P_ij = int x_i nu_j dA (d_nu of the linear extension of
    x_j is nu_j; its singular values measure nondegeneracy) and the Reilly trace-free Hessian defect int nu_a^2 |A|^2 of each x_a.

Writes numerics/output/sheaf_four_pillars.json. Run with OMP_NUM_THREADS=1.
"""
from __future__ import annotations

import json
import os
import sys
from pathlib import Path

os.environ.setdefault("OMP_NUM_THREADS", "1")

import numpy as np
import scipy.sparse as sp
from scipy.sparse.csgraph import connected_components
from scipy.sparse.linalg import eigsh

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from yau_lawson_lambda1 import assemble, fem, lawson_corners, plateau_piece  # noqa: E402

OUT = HERE / "output" / "sheaf_four_pillars.json"
N_DIM = 2


def clifford_mesh(N: int = 48):
    s = 1 / np.sqrt(2)
    t = 2 * np.pi * np.arange(N) / N
    P1, P2 = np.meshgrid(t, t, indexing="ij")
    V = s * np.stack([np.cos(P1), np.sin(P1), np.cos(P2), np.sin(P2)], -1).reshape(-1, 4)
    idx = np.arange(N * N).reshape(N, N)
    a, b = idx, np.roll(idx, -1, 0)
    c, d = np.roll(idx, -1, 1), np.roll(np.roll(idx, -1, 0), -1, 1)
    F = np.concatenate([np.stack([a, b, d], -1).reshape(-1, 3),
                        np.stack([a, d, c], -1).reshape(-1, 3)])
    return V, F


def lawson_mesh(m: int, k: int, n: int = 8, iters: int = 1500):
    X, T, edges, _ = plateau_piece(lawson_corners(m, k), n, iters)
    V, F, _ = assemble(X, T, edges)
    V = V / np.linalg.norm(V, axis=1, keepdims=True)
    return V, F


def face_normals(V, F):
    """Unit normal of Sigma inside S^3 at each face (orthogonal to the face and to x)."""
    e1, e2 = V[F[:, 1]] - V[F[:, 0]], V[F[:, 2]] - V[F[:, 0]]
    x = V[F].mean(1)
    x /= np.linalg.norm(x, axis=1, keepdims=True)
    nus = []
    for i in range(len(F)):
        Q, _ = np.linalg.qr(np.stack([x[i], e1[i], e2[i]], 1), mode="complete")
        nus.append(Q[:, 3])
    nu = np.array(nus)
    # consistent orientation by sign propagation along shared edges
    adj = {}
    for f, tri in enumerate(F):
        for a, b in [(0, 1), (1, 2), (2, 0)]:
            adj.setdefault((min(tri[a], tri[b]), max(tri[a], tri[b])), []).append(f)
    nbr = [[] for _ in F]
    for fs in adj.values():
        if len(fs) == 2:
            nbr[fs[0]].append(fs[1]); nbr[fs[1]].append(fs[0])
    seen = np.zeros(len(F), bool)
    for root in range(len(F)):
        if seen[root]:
            continue
        seen[root] = True
        stack = [root]
        while stack:
            f = stack.pop()
            for g in nbr[f]:
                if not seen[g]:
                    if nu[g] @ nu[f] < 0:
                        nu[g] = -nu[g]
                    seen[g] = True
                    stack.append(g)
    return nu


def face_areas(V, F):
    e1, e2 = V[F[:, 1]] - V[F[:, 0]], V[F[:, 2]] - V[F[:, 0]]
    return 0.5 * np.sqrt(np.maximum((e1 * e1).sum(1) * (e2 * e2).sum(1)
                                    - ((e1 * e2).sum(1)) ** 2, 0))


def face_grad(V, F, u):
    """Per-face gradient of a P1 function (in R^4)."""
    p0, p1, p2 = V[F[:, 0]], V[F[:, 1]], V[F[:, 2]]
    e1, e2 = p1 - p0, p2 - p0
    G = np.stack([np.stack([(e1 * e1).sum(1), (e1 * e2).sum(1)], -1),
                  np.stack([(e1 * e2).sum(1), (e2 * e2).sum(1)], -1)], 1)
    rhs = np.stack([u[F[:, 1]] - u[F[:, 0]], u[F[:, 2]] - u[F[:, 0]]], -1)
    c = np.linalg.solve(G, rhs[..., None])[..., 0]
    return c[:, :1] * e1 + c[:, 1:] * e2


def analyse(name, V, F, neig=10):
    K, M, area = fem(V, F)
    vals, vecs = eigsh(K, k=neig, M=M, sigma=-0.01, which="LM")
    o = np.argsort(vals)
    vals, vecs = vals[o], vecs[:, o]
    # (a) symbol energy of low modes
    energy = [float(vecs[:, i] @ (K @ vecs[:, i]) / (vecs[:, i] @ (M @ vecs[:, i])))
              for i in range(neig)]
    # (b) nodal stratification of the first eigenfunction
    u = vecs[:, 1]
    u = u / np.abs(u).max()
    E = np.unique(np.sort(np.concatenate([F[:, [0, 1]], F[:, [1, 2]], F[:, [2, 0]]]), 1), axis=0)
    domains = 0
    for sgn in (1, -1):
        keep = sgn * u > 0
        ee = E[keep[E[:, 0]] & keep[E[:, 1]]]
        A = sp.coo_matrix((np.ones(len(ee)), (ee[:, 0], ee[:, 1])), shape=(len(V),) * 2)
        nc, lab = connected_components(A, directed=False)
        domains += len(np.unique(lab[keep]))
    crossing = E[u[E[:, 0]] * u[E[:, 1]] < 0]
    g = np.linalg.norm(face_grad(V, F, u), axis=1)
    gv = np.zeros(len(V)); cnt = np.zeros(len(V))
    for c in range(3):
        np.add.at(gv, F[:, c], g); np.add.at(cnt, F[:, c], 1)
    gv /= np.maximum(cnt, 1)
    h = np.median(np.linalg.norm(V[E[:, 0]] - V[E[:, 1]], axis=1))
    sing = int(((np.abs(u) < 2 * h) & (gv < 0.05 * gv.max())).sum())
    # (c) Cech restriction ranks
    rank_total = int(np.linalg.matrix_rank(V, tol=1e-8))
    hemi = []
    for a in range(4):
        for s in (1, -1):
            sel = s * V[:, a] > 0
            hemi.append({"a": a, "sign": s, "fraction": float(sel.mean()),
                         "rank": int(np.linalg.matrix_rank(V[sel], tol=1e-8))})
    covered = float((np.abs(V) > 0).any(1).mean())
    # (d) Verdier flux pairing and Reilly Hessian defect
    nu = face_normals(V, F)
    Af = face_areas(V, F)
    xf = V[F].mean(1)
    P = np.einsum("f,fi,fj->ij", Af, xf, nu)
    # |A|^2 = sum_a |grad nu_a|^2 via vertex-averaged normals
    nv = np.zeros_like(V)
    for c in range(3):
        np.add.at(nv, F[:, c], Af[:, None] * nu)
    nv -= (nv * V).sum(1, keepdims=True) * V
    nv /= np.linalg.norm(nv, axis=1, keepdims=True)
    A2 = sum((face_grad(V, F, nv[:, a]) ** 2).sum(1) for a in range(4))
    defect = [float((Af * nu[:, a] ** 2 * A2).sum()) for a in range(4)]
    grad_x = [float((Af * (face_grad(V, F, V[:, a]) ** 2).sum(1)).sum()) for a in range(4)]
    return {
        "surface": name, "vertices": int(len(V)), "area": float(area),
        "lambda": [float(v) for v in vals], "symbol_energy": energy,
        "nodal_domains": int(domains), "gamma_reg_edges": int(len(crossing)),
        "gamma_sing_vertices": sing,
        "cech_rank": rank_total, "cech_target": N_DIM + 2, "cover_fraction": covered,
        "hemispheres": hemi,
        "flux_pairing": P.tolist(),
        "flux_singular_values": np.linalg.svd(P, compute_uv=False).tolist(),
        "hessian_defect": defect, "coord_energy": grad_x,
        "mean_A2": float((Af * A2).sum() / Af.sum()),
    }


def main():
    rows = [analyse("Clifford", *clifford_mesh())]
    for m in (2, 3):
        rows.append(analyse(f"xi_{m},1", *lawson_mesh(m, 1)))
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(rows, indent=1))
    for r in rows:
        print(f"{r['surface']:9s} V={r['vertices']:5d} lam1={r['lambda'][1]:.4f} "
              f"domains={r['nodal_domains']} reg={r['gamma_reg_edges']} "
              f"sing={r['gamma_sing_vertices']} cech={r['cech_rank']} "
              f"flux_sv={np.round(r['flux_singular_values'], 3)} <|A|^2>={r['mean_A2']:.3f}")


if __name__ == "__main__":
    main()
