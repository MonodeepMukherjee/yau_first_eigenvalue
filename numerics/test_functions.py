"""Test-function experiments on minimal isoparametric hypersurfaces Σⁿ ⊂ Sⁿ⁺¹.

These are numerical checks, not proofs. They test the identities formalized in
`YauFirstEigenvalue/Submanifold/JacobiOperator.lean` and `SimonsTensor.lean`, and measure how
tight various test functions are. Ambient polynomials and normal components are used.

Surfaces: the minimal level of a Cartan–Münzner polynomial F of degree g.
* g = 2: F = |x|² - |y|² on R^{k+1} × R^{n-k+1} (Clifford Sᵏ × Sⁿ⁻ᵏ).
* g = 3: Cartan's cubic over R, C (n = 3, 6).
Samples are uniform on Σ, using `sample_minimal` from `isoparametric_spectrum.py`.

For each surface, with an orthonormal tangent frame from x, ν = ∇_S f/|∇_S f| and QR:

1. Second fundamental form A = Hess_S f / |∇_S f|, Hess_S f = D²F - g F · I on T_pΣ.
   We report mean |H| (should be ≈ 0) and |A|² (should be (g-1) n).
2. Rayleigh quotients ∫|∇φ|²/∫φ² of
   * coordinates xₐ (should be n: Δxₐ = -n xₐ),
   * normal components νₐ = ⟨ν, a⟩ (should be (g-1)n = |A|²: Δνₐ = -|A|² νₐ).
3. Jacobi operator L = Δ + |A|² + n, with Δ_Σ G = tr_T D²G - n ⟨∇G, x⟩ (minimal Σ):
   relative residual of L νₐ = n νₐ, a pointwise check of `jacobi_normal`. L xₐ = |A|² xₐ follows
   from Δxₐ = -n xₐ.
4. Quadratic test functions xₐx_b, L²-orthogonalised against 1 and the coordinates. We report the
   least Ritz value, an upper bound for the first eigenvalue above the coordinate cluster. On
   Clifford hypersurfaces it should equal 2n (exact: xₐ y_b has eigenvalue n + n).
5. Morse-index lower bound: the number of Ritz values of Q(φ) = ∫|∇φ|² - (|A|² + n) φ² below
   -0.1 n (a Monte Carlo noise floor) on span{1, xₐ, νₐ, xₐx_b}, and the number within ±0.1 n
   (Killing Jacobi fields). For Clifford the index is n + 3.

Monte Carlo error is O(N^{-1/2}).
"""

from __future__ import annotations

import argparse
import json
import math
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from isoparametric_spectrum import cartan_F, num_grad, sample_minimal  # noqa: E402


def clifford_F(k: int, n: int):
    def F(x: np.ndarray) -> np.ndarray:
        return (x[..., : k + 1] ** 2).sum(-1) - (x[..., k + 1:] ** 2).sum(-1)
    return F


def frames(F, g: int, y: np.ndarray):
    """Unit normal ν (in the sphere) and orthonormal tangent frames E (B, n, N)."""
    fy = F(y)
    gs = num_grad(F, y) - (g * fy)[:, None] * y
    ng = np.linalg.norm(gs, axis=1)
    nu = gs / ng[:, None]
    B, N = y.shape
    rng = np.random.default_rng(1)
    E = np.empty((B, N - 2, N))
    for b in range(B):
        M = np.column_stack([y[b], nu[b], rng.normal(size=(N, N - 2))])
        Q, _ = np.linalg.qr(M)
        E[b] = Q[:, 2:].T
    return nu, ng, E


def tangential_hessian(G, y: np.ndarray, E: np.ndarray, h: float = 1e-3) -> np.ndarray:
    """D²G(eᵢ, eⱼ) by central differences; G maps (B, N) -> (B,) or (B, K)."""
    n = E.shape[1]
    g0 = G(y)
    out = np.empty((y.shape[0], n, n) + g0.shape[1:])
    for i in range(n):
        ei = E[:, i, :]
        out[:, i, i] = (G(y + h * ei) - 2 * g0 + G(y - h * ei)) / h**2
        for j in range(i + 1, n):
            ej = E[:, j, :]
            v = (G(y + h * (ei + ej)) - G(y + h * (ei - ej))
                 - G(y - h * (ei - ej)) + G(y - h * (ei + ej))) / (4 * h**2)
            out[:, i, j] = v
            out[:, j, i] = v
    return out


def normal_field(F, g: int):
    def nuF(x: np.ndarray) -> np.ndarray:
        r = np.linalg.norm(x, axis=1, keepdims=True)
        xs = x / r
        f = F(xs)
        gs = num_grad(F, xs, h=1e-6) - (g * f)[:, None] * xs
        return gs / np.linalg.norm(gs, axis=1, keepdims=True)
    return nuF


def chunk_stats(F, g: int, n: int, N: int, y: np.ndarray) -> dict:
    """Sums over one chunk of samples (all quantities are accumulated, then normalised)."""
    nu, ng, E = frames(F, g, y)
    f = F(y)
    # 1. second fundamental form
    D2F = tangential_hessian(F, y, E)
    A = (D2F - (g * f)[:, None, None] * np.eye(n)) / ng[:, None, None]
    H = np.trace(A, axis1=1, axis2=2)
    A2 = (A**2).sum((1, 2))
    # 2. normal components: tangential derivatives of the 0-homogeneous extension of ν
    nuF = normal_field(F, g)
    h = 1e-4
    dnu = np.stack([(nuF(y + h * E[:, k]) - nuF(y - h * E[:, k])) / (2 * h)
                    for k in range(n)], axis=1)  # (B, n, N)
    # 3. Jacobi residual for νₐ (⟨∇G, x⟩ = 0 for a 0-homogeneous extension)
    D2nu = tangential_hessian(nuF, y, E, h=2e-3)  # (B, n, n, N)
    lap_nu = np.trace(D2nu, axis1=1, axis2=2)
    Lnu = lap_nu + (A2 + n)[:, None] * nu
    # 4./5. Gram matrices of {1, xₐ, νₐ, xₐx_b}
    iu = np.triu_indices(N)
    quad = y[:, iu[0]] * y[:, iu[1]]
    dquad = (np.einsum("bka,bc->bkac", E, y)
             + np.einsum("bkc,ba->bkac", E, y))[:, :, iu[0], iu[1]]
    vals = np.hstack([np.ones((len(y), 1)), y, nu, quad])
    grads = np.concatenate([np.zeros((len(y), n, 1)), E, dnu, dquad], axis=2)
    return {
        "count": len(y),
        "absH": np.abs(H).sum(), "A2": A2.sum(),
        "gx": (E**2).sum((0, 1)), "x2": (y**2).sum(0),
        "gnu": (dnu**2).sum((0, 1)), "nu2": (nu**2).sum(0),
        "jac_num": np.abs(Lnu - n * nu).max(), "jac_den": np.abs(nu).max(),
        "M": vals.T @ vals,
        "K": np.einsum("bki,bkj->ij", grads, grads),
        "W": (vals * (A2 + n)[:, None]).T @ vals,
    }


def analyse(name: str, F, g: int, n: int, N: int, t_star: float, samples: int, rng,
            chunk: int = 4000) -> dict:
    y_all = sample_minimal(F, g, N, t_star, samples, rng)
    acc: dict = {}
    for i in range(0, len(y_all), chunk):
        st = chunk_stats(F, g, n, N, y_all[i:i + chunk])
        for key, v in st.items():
            if key == "jac_num" or key == "jac_den":
                acc[key] = max(acc.get(key, 0.0), float(v))
            else:
                acc[key] = acc.get(key, 0) + v
    B = acc["count"]
    Mfull, Kfull, Wfull = acc["M"] / B, acc["K"] / B, acc["W"] / B
    dim = Mfull.shape[0]

    def reduce(idx_keep, idx_orth):
        """L²-orthonormal basis of span(idx_keep) ⊖ span(idx_orth), via Gram matrices."""
        T = np.eye(dim)[:, idx_keep]
        if idx_orth:
            Mpp = Mfull[np.ix_(idx_orth, idx_orth)]
            Mpv = Mfull[np.ix_(idx_orth, idx_keep)]
            coef = np.linalg.lstsq(Mpp, Mpv, rcond=None)[0]
            T[idx_orth, :] -= coef
        M = T.T @ Mfull @ T
        w, U = np.linalg.eigh((M + M.T) / 2)
        keep = w > 1e-9 * w.max()
        return T @ (U[:, keep] / np.sqrt(w[keep]))

    nq = dim - 1 - 2 * N
    idx_quad = list(range(1 + 2 * N, 1 + 2 * N + nq))
    S = reduce(idx_quad, list(range(0, 1 + N)))
    ritz_quad = np.sort(np.linalg.eigvalsh(S.T @ Kfull @ S))
    S_all = reduce(list(range(dim)), [])
    Q = S_all.T @ (Kfull - Wfull) @ S_all
    qev = np.linalg.eigvalsh((Q + Q.T) / 2)
    tol = 0.1 * n  # Monte Carlo noise floor for Rayleigh-type values
    index_lb = int((qev < -tol).sum())
    nullity_est = int((np.abs(qev) <= tol).sum())
    return {
        "surface": name, "g": g, "n": n, "samples": int(B),
        "mean_abs_H": float(acc["absH"] / B),
        "A2_mean": float(acc["A2"] / B), "A2_expected": float((g - 1) * n),
        "rayleigh_coord_mean": float((acc["gx"] / acc["x2"]).mean()),
        "rayleigh_coord_expected": float(n),
        "rayleigh_normal_mean": float((acc["gnu"] / acc["nu2"]).mean()),
        "rayleigh_normal_expected": float((g - 1) * n),
        "jacobi_normal_rel_residual": acc["jac_num"] / acc["jac_den"],
        "quad_ritz_min": float(ritz_quad[0]),
        "index_lower_bound": index_lb,
        "near_null_count": nullity_est,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--samples", type=int, default=3000)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--out", type=Path,
                    default=Path(__file__).resolve().parents[1] / "benchmarks" /
                    "yau_test_functions.jsonl")
    args = ap.parse_args()
    rng = np.random.default_rng(args.seed)
    cases = []
    for n, k in [(2, 1), (3, 1), (4, 2), (5, 2)]:
        cases.append((f"Clifford S^{k}xS^{n - k}", clifford_F(k, n), 2, n, n + 2,
                      (2 * k - n) / n))
    cases.append(("Cartan m=1 (n=3)", cartan_F(1), 3, 3, 5, 0.0))
    cases.append(("Cartan m=2 (n=6)", cartan_F(2), 3, 6, 8, 0.0))
    rows = []
    for name, F, g, n, N, t in cases:
        r = analyse(name, F, g, n, N, t, args.samples, rng)
        rows.append(r)
        print(f"{name:22s} |H|={r['mean_abs_H']:.1e} |A|²={r['A2_mean']:.3f}"
              f"({r['A2_expected']:.0f}) R(x)={r['rayleigh_coord_mean']:.3f}"
              f" R(ν)={r['rayleigh_normal_mean']:.3f}({r['rayleigh_normal_expected']:.0f})"
              f" Lν-nν={r['jacobi_normal_rel_residual']:.1e}"
              f" quadRitz={r['quad_ritz_min']:.3f} index≥{r['index_lower_bound']}"
              f" (+{r['near_null_count']} near 0)")
    with args.out.open("w") as fh:
        for r in rows:
            fh.write(json.dumps(r) + "\n")
    print(f"wrote {args.out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
