"""Heat-equation checks on the Lawson surfaces xi_{m,k} (same mesh as yau_lawson_lambda1.py).

Two independent-of-eigsh diagnostics:
 1. Heat flow  M u' = -K u  (Crank-Nicolson time stepping). For u0 M-orthogonal to constants,
    ||u(t)||_M ~ e^{-lambda_1 t}; projecting off the 4 coordinates too gives e^{-lambda_5 t}.
    Fitted decay rates give lambda_1 and the gap lambda_5 - 2 from the PDE directly.
 2. Heat trace Z(t) = sum e^{-lambda t} vs Minakshisundaram-Pleijel  A/(4 pi t) + chi/6 + O(t)
    (Gaussian curvature integrates to 2 pi chi). Checks mesh area and topology (genus) independently
    of the vertex-merging Euler count.
"""
import argparse, json, sys
import numpy as np
import scipy.sparse.linalg as spla
from scipy.linalg import eigh
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from yau_lawson_lambda1 import lawson_corners, plateau_piece, assemble, fem, euler_char


def m_project(U, B, M):
    """Remove M-orthogonal projection of columns of U onto span(B)."""
    G = B.T @ (M @ B)
    return U - B @ np.linalg.solve(G, B.T @ (M @ U))


def heat_decay(K, M, B, T=6.0, dt=0.01, seed=0):
    rng = np.random.default_rng(seed)
    u = m_project(rng.standard_normal(K.shape[0]), B, M)
    A = (M + 0.5 * dt * K).tocsc(); R = (M - 0.5 * dt * K).tocsr()
    lu = spla.splu(A)
    ts, logn = [], []
    for i in range(int(T / dt) + 1):
        if i % 10 == 0:
            ts.append(i * dt); logn.append(0.5 * np.log(u @ (M @ u)))
        u = lu.solve(R @ u)
        u = m_project(u, B, M)  # suppress round-off drift into removed modes
    ts, logn = np.array(ts), np.array(logn)
    sel = ts > T / 2  # late-time, dominated by the lowest remaining mode
    rate = -np.polyfit(ts[sel], logn[sel], 1)[0]
    # CN amplification -> exact rate correction: r_cn = -log((1-lam dt/2)/(1+lam dt/2))/dt
    lam = 2 / dt * np.tanh(rate * dt / 2)
    return float(lam)


def heat_trace(K, M, area, chi):
    lam = eigh(K.toarray(), M.toarray(), eigvals_only=True)
    ts = np.array([0.002, 0.005, 0.01, 0.02, 0.05])
    Z = np.array([np.exp(-lam * t).sum() for t in ts])
    pred = area / (4 * np.pi * ts) + chi / 6
    # fit Z ~ a/t + b + c t on small t
    X = np.vstack([1 / ts, np.ones_like(ts), ts]).T
    a, b, c = np.linalg.lstsq(X, Z, rcond=None)[0]
    return {"t": ts.tolist(), "Z": Z.tolist(), "MP_pred": pred.tolist(),
            "fit_area": float(4 * np.pi * a), "fit_chi": float(6 * b), "lam_dense_1_6": lam[1:7].tolist()}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--surfaces", nargs="+", default=["1,1", "2,1", "3,1", "4,1", "2,2"])
    ap.add_argument("--n", type=int, default=16)
    ap.add_argument("--iters", type=int, default=4000)
    ap.add_argument("--out", default="../benchmarks/yau_heat_kernel.jsonl")
    a = ap.parse_args()
    for s in a.surfaces:
        m, k = map(int, s.split(","))
        X, T, edges, _ = plateau_piece(lawson_corners(m, k), a.n, a.iters)
        V, F, _ = assemble(X, T, edges)
        K, M, area = fem(V, F)
        K, M = K.tocsr(), M.tocsr()
        one = np.ones((len(V), 1))
        lam1 = heat_decay(K, M, one)
        lam5 = heat_decay(K, M, np.hstack([one, V]))
        rec = {"surface": f"xi_{m},{k}", "n": a.n, "vertices": len(V), "area": float(area),
               "chi_mesh": int(euler_char(F, len(V))), "chi_expected": 2 - 2 * m * k,
               "heat_lambda1": lam1, "heat_lambda5": lam5, "heat_gap": lam5 - 2}
        if len(V) <= 6000:
            rec.update(heat_trace(K, M, area, 2 - 2 * m * k))
        print(json.dumps({k_: (round(v, 4) if isinstance(v, float) else v) for k_, v in rec.items()
                          if k_ not in ("t", "Z", "MP_pred")}), flush=True)
        with open(a.out, "a") as f:
            f.write(json.dumps(rec) + "\n")


if __name__ == "__main__":
    main()
