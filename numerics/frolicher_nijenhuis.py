"""Frölicher–Nijenhuis torsion of the shape operator on minimal surfaces in S^3 (n = 2).

Companion to YauFirstEigenvalue/Submanifold/FrolicherNijenhuis.lean.

Usage (from the repo root):
    OMP_NUM_THREADS=1 python3 numerics/frolicher_nijenhuis.py

Writes numerics/output/frolicher_nijenhuis.json, read by numerics/make_figures.py.

(a) Lawson tau_{m,k} (explicit minimal tori / Klein bottles in S^3,
    x -> (cos mx cos y, sin mx cos y, cos kx sin y, sin kx sin y); tau_{1,1} is the Clifford
    torus). Spectral (FFT) differentiation, Christoffel symbols from the embedding, the full
    six-term FN bracket [A, A] with discrete nabla A. Checks: H = 0, Codazzi, and the n = 2 identity
    |1/2 [A, A]|^2 = |A|^2 |nabla A|^2 = 1/2 |nabla |A|^2|^2 (traceless Codazzi A in dimension 2).
    Lawson xi_{m,k} have no closed form. An estimate on the meshes of yau_lawson_lambda1.py via
    |A|^2 = 2(1 - K) with angle-defect K (raw or heat-smoothed) did not converge under refinement
    (nonzero on the Clifford mesh, changing by 3x from n = 10 to 16), so it is not reported.
    tau_{m,k} with (m, k) != (1, 1) are only immersed (Brendle: Clifford is the only embedded
    minimal torus), so Choi-Wang's lambda_1 >= 1 does not apply to them.
(b) ||[A, H_f]||^2 / ||f||^2 for low Laplace eigenfunctions f (separable spectral solve), with the
    identity [A, H_f] = ... - A(R(X, Y) grad f) checked pointwise.
(c) The conditional bound lambda_1 >= n - c T of fn_gap_closure_conditional, T = ||[A, H_f]||^2
    for a first eigenfunction. c and the improved Reilly inequality are hypotheses, not results.
"""
from __future__ import annotations

import json
import os
import sys
import time
from pathlib import Path

os.environ.setdefault("OMP_NUM_THREADS", "1")
import numpy as np  # noqa: E402
import scipy.linalg as sla  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(Path(__file__).resolve().parent))
OUTFILE = ROOT / "numerics" / "output" / "frolicher_nijenhuis.json"


# ---------------------------------------------------------------- spectral surface geometry
def dspec(f: np.ndarray, axis: int, order: int = 1) -> np.ndarray:
    N = f.shape[axis]
    k = np.fft.fftfreq(N, 1.0 / N)
    if order % 2 == 1:
        k[N // 2] = 0.0
    shape = [1] * f.ndim
    shape[axis] = N
    mult = ((1j * k) ** order).reshape(shape)
    return np.real(np.fft.ifft(np.fft.fft(f, axis=axis) * mult, axis=axis))


def grad2(f: np.ndarray) -> np.ndarray:
    """Coordinate derivatives of a field on the (N, N) grid; new axis 2 is the derivative index."""
    return np.stack([dspec(f, 0), dspec(f, 1)], axis=2)


class Tau:
    def __init__(self, m: int, k: int, N: int = 96):
        self.m, self.k, self.N = m, k, N
        x = 2 * np.pi * np.arange(N) / N
        X, Y = np.meshgrid(x, x, indexing="ij")
        cm, sm, ck, sk, cy, sy = (np.cos(m * X), np.sin(m * X), np.cos(k * X), np.sin(k * X),
                                  np.cos(Y), np.sin(Y))
        F = np.stack([cm * cy, sm * cy, ck * sy, sk * sy], -1)
        Fx = np.stack([-m * sm * cy, m * cm * cy, -k * sk * sy, k * ck * sy], -1)
        Fy = np.stack([-cm * sy, -sm * sy, ck * cy, sk * cy], -1)
        Fxx = np.stack([-m * m * cm * cy, -m * m * sm * cy, -k * k * ck * sy, -k * k * sk * sy], -1)
        Fxy = np.stack([m * sm * sy, -m * cm * sy, -k * sk * cy, k * ck * cy], -1)
        T = np.stack([Fx, Fy], 2)                                    # (N,N,2,4)
        D2 = np.stack([np.stack([Fxx, Fxy], 2), np.stack([Fxy, -F], 2)], 2)  # (N,N,2,2,4)
        M = np.stack([F, Fx, Fy], 2)
        nu = np.stack([(-1) ** c * np.linalg.det(np.delete(M, c, axis=3)) for c in range(4)], -1)
        nu /= np.linalg.norm(nu, axis=-1, keepdims=True)
        self.g = np.einsum("...ai,...bi->...ab", T, T)
        self.gi = np.linalg.inv(self.g)
        self.h = np.einsum("...abi,...i->...ab", D2, nu)
        self.A = np.einsum("...ik,...kj->...ij", self.gi, self.h)
        self.Gam = np.einsum("...im,...kln,...mn->...ikl", self.gi, D2, T)
        self.dA = np.sqrt(np.linalg.det(self.g)) * (2 * np.pi / N) ** 2
        self.DA = self.cov(self.A)
        self.deck = self._deck()

    def _deck(self):
        """Deck transformation of the double cover [0, 2pi)^2 -> tau_{m,k} (m, k coprime)."""
        h = self.N // 2
        if self.m % 2 == 1 and self.k % 2 == 1:
            return lambda f: np.roll(np.roll(f, -h, 0), -h, 1)
        if self.m % 2 == 0:  # (x, y) -> (x + pi, -y)
            return lambda f: np.roll(f, -h, 0)[:, (-np.arange(self.N)) % self.N]
        return lambda f: np.roll(f, -h, 0)[:, (h - np.arange(self.N)) % self.N]  # (x+pi, pi-y)

    def cov(self, K: np.ndarray) -> np.ndarray:
        """(nabla_k K)^i_j as array [..., k, i, j]."""
        dK = np.moveaxis(grad2(K), 2, -3)
        return (dK + np.einsum("...ikl,...lj->...kij", self.Gam, K)
                - np.einsum("...lkj,...il->...kij", self.Gam, K))

    def integrate(self, f: np.ndarray) -> float:
        return float((f * self.dA).sum())

    def norm2_form(self, B: np.ndarray) -> np.ndarray:
        """|B|^2 for a TΣ-valued 2-form B[..., a, b, i] (sum over ordered pairs)."""
        return np.einsum("...ij,...abi,...cdj,...ac,...bd->...", self.g, B, B, self.gi, self.gi)

    def hessian(self, f: np.ndarray):
        df = grad2(f)
        ddf = np.stack([grad2(df[..., 0]), grad2(df[..., 1])], 2)    # [..., j, k] = d_k d_j f
        hess = ddf - np.einsum("...lkj,...l->...kj", self.Gam, df)
        H = np.einsum("...ik,...kj->...ij", self.gi, hess)
        return df, H, self.cov(H)


def fn_bracket(K, DK, L, DL):
    """[K, L](e_a, e_b)^i, same index conventions as fnBracket in the Lean module."""
    t = (np.einsum("...ka,...kib->...abi", K, DL) - np.einsum("...kb,...kia->...abi", K, DL)
         + np.einsum("...ka,...kib->...abi", L, DK) - np.einsum("...kb,...kia->...abi", L, DK))
    sDL = np.einsum("...akb->...abk", DL) - np.einsum("...bka->...abk", DL)
    sDK = np.einsum("...akb->...abk", DK) - np.einsum("...bka->...abk", DK)
    return t - np.einsum("...ik,...abk->...abi", K, sDL) - np.einsum("...ik,...abk->...abi", L, sDK)


def tau_torsion(S: Tau) -> dict:
    B = fn_bracket(S.A, S.DA, S.A, S.DA)
    nAA = 0.25 * S.norm2_form(B)                                     # |1/2 [A, A]|^2
    A2 = np.einsum("...ij,...ji->...", S.A, S.A)
    nabA2 = np.einsum("...kij,...lmn,...kl,...im,...jn->...", S.DA, S.DA, S.gi, S.g, S.gi)
    dA2 = grad2(A2)
    grad_sq = np.einsum("...k,...l,...kl->...", dA2, dA2, S.gi)
    cod = S.DA - np.einsum("...kij->...jik", S.DA)
    area = S.integrate(np.ones(S.g.shape[:2]))
    return {
        "surface": f"tau_{S.m},{S.k}", "m": S.m, "k": S.k, "N": S.N, "area_cover": area,
        "max_abs_H": float(np.abs(np.einsum("...ii->...", S.A)).max()),
        "max_codazzi_residual": float(np.abs(cod).max()),
        "fn_torsion_L2sq": S.integrate(nAA),
        "fn_torsion_L2sq_over_area": S.integrate(nAA) / area,
        "identity_residual_A2_nablaA2": float(np.abs(nAA - A2 * nabA2).max()),
        "identity_residual_half_grad": float(np.abs(nAA - 0.5 * grad_sq).max()),
        "kato_bound_ratio": S.integrate(nAA) / max(S.integrate(4 * A2 * nabA2), 1e-300),
        "mean_A2": S.integrate(A2) / area,
    }


def tau_modes(S: Tau, pmax: int = 6, nmodes: int = 10):
    """Low eigenpairs of the Laplacian of tau_{m,k}: f = cos(px) phi(y) or sin(px) phi(y)."""
    N = S.N
    E = S.g[0, :, 0, 0]                                              # E(y), x-independent
    sq = np.sqrt(E)
    ky = np.fft.fftfreq(N, 1.0 / N)
    kyd = ky.copy()
    kyd[N // 2] = 0.0
    I = np.eye(N)
    D = np.real(np.fft.ifft(1j * kyd[:, None] * np.fft.fft(I, axis=0), axis=0))
    out = []
    xs = 2 * np.pi * np.arange(N) / N
    for p in range(pmax + 1):
        Kmat = D.T @ np.diag(sq) @ D + np.diag(p * p / sq)
        Kmat = 0.5 * (Kmat + Kmat.T)
        lam, phi = sla.eigh(Kmat, np.diag(sq))
        for j in range(min(nmodes, N)):
            for trig in ((np.cos,) if p == 0 else (np.cos, np.sin)):
                f = trig(p * xs)[:, None] * phi[:, j][None, :]
                fs = 0.5 * (f + S.deck(f))
                if np.abs(fs).max() > 1e-6 * np.abs(f).max():
                    out.append((float(lam[j]), p, fs))
                    break
    out.sort(key=lambda t: t[0])
    return out


def mixed_brackets(S: Tau, lam_max: float = 12.5) -> list[dict]:
    rows = []
    for lam, p, f in tau_modes(S):
        if lam < 1e-8 or lam > lam_max:
            continue
        df, H, DH = S.hessian(f)
        if np.abs(np.einsum("...ii->...", H) + lam * f).max() > 1e-5 * np.abs(f).max():
            continue  # under-resolved mode
        B = fn_bracket(S.A, S.DA, H, DH)
        # identity check: [A, H_f] = (nabla_{AX} H)Y - (nabla_{AY} H)X + (nabla_{HX} A)Y
        #                           - (nabla_{HY} A)X - A(R(X, Y) grad f)
        v = np.einsum("...mk,...k->...m", S.gi, df)
        hv = np.einsum("...bm,...m->...b", S.h, v)
        I2 = np.eye(2)
        R = (np.einsum("ia,...b->...abi", I2, df) - np.einsum("ib,...a->...abi", I2, df)
             + np.einsum("...b,...ia->...abi", hv, S.A) - np.einsum("...a,...ib->...abi", hv, S.A))
        rhs = (np.einsum("...ka,...kib->...abi", S.A, DH) - np.einsum("...kb,...kia->...abi", S.A, DH)
               + np.einsum("...ka,...kib->...abi", H, S.DA)
               - np.einsum("...kb,...kia->...abi", H, S.DA)
               - np.einsum("...ik,...abk->...abi", S.A, R))
        nf = S.integrate(f * f)
        rows.append({"lambda": lam, "p": p,
                     "bracket_L2sq_over_f_L2sq": S.integrate(S.norm2_form(B)) / nf,
                     "identity_residual": float(np.abs(B - rhs).max() / max(np.abs(B).max(), 1e-12)),
                     "lap_residual": float(np.abs(np.einsum("...ii->...", H) + lam * f).max()
                                           / np.abs(f).max())})
    return rows


def main() -> None:
    t0 = time.time()
    out: dict = {"tau": [], "modes": {}}
    for m, k in [(1, 1), (2, 1), (3, 1), (4, 1), (5, 1)]:
        S = Tau(m, k, N=96 * m)
        r = tau_torsion(S)
        out["tau"].append(r)
        print(f"{r['surface']}: H={r['max_abs_H']:.1e} codazzi={r['max_codazzi_residual']:.1e} "
              f"||[A,A]/2||^2/area={r['fn_torsion_L2sq_over_area']:.4f} "
              f"id={r['identity_residual_A2_nablaA2']:.1e},{r['identity_residual_half_grad']:.1e}",
              flush=True)
        if m <= 3:
            rows = mixed_brackets(S)
            out["modes"][r["surface"]] = rows
            for q in rows[:8]:
                print(f"   lam={q['lambda']:.4f} ||[A,H_f]||^2/||f||^2="
                      f"{q['bracket_L2sq_over_f_L2sq']:.4e} id={q['identity_residual']:.1e} "
                      f"lap={q['lap_residual']:.1e}", flush=True)
    out["seconds"] = time.time() - t0
    OUTFILE.parent.mkdir(parents=True, exist_ok=True)
    OUTFILE.write_text(json.dumps(out, indent=1))
    print(f"wrote {OUTFILE.relative_to(ROOT)} in {out['seconds']:.1f}s")


if __name__ == "__main__":
    main()
