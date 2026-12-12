"""Sp(1)-isotypic low spectrum of quaternionic minimal hypersurfaces in S^7 (n = 6).

R^8 = H^2 with the hyperkähler structure I, J, K given by *left* quaternion multiplication
on both factors.  The diagonal Sp(1) = {unit quaternions p} acts by (q1, q2) -> (p q1, p q2);
its orbits are the fibres of the quaternionic Hopf map S^3 -> S^7 -> S^4.

Surfaces
--------
* ``clifford33``  S^3(1/sqrt2) x S^3(1/sqrt2) (isoparametric g = 2, m1 = m2 = 3).
  Exact tensor-product quadrature, so the Galerkin eigenvalues are exact up to round-off.
* ``fkm21``  the minimal member of the g = 4, (m1, m2) = (2, 1) FKM family
  F = |x|^4 - 2 sum_i <P_i x, x>^2 built from a Clifford system P0, P1, P2 with
  P2 using *right* multiplication by i, so F is invariant under the left Sp(1).
  Surface integrals use the coarea formula on a thin shell of S^7 (Monte Carlo).
* ``fkm21_tilted``  the same surface with P2 built from *left* multiplication by i
  (congruent, but not invariant under our Sp(1)); used only for the structure angles.

Method: Galerkin on ambient polynomials of degree <= 3 restricted to the surface.  The
stiffness form only needs tangential gradients, grad_S f = grad f - <grad f, x> x -
<grad f, nu> nu.  The Sp(1) Casimir C = sum_T int (V_T f)^2 with V_T f = <grad f, T x>
has eigenvalue 4 s (s + 1) on spin-s modes.

Usage:  python3 numerics/hyperkahler_spectrum.py      (writes benchmarks/hyperkahler_checks.jsonl
        and benchmarks/hyperkahler_spectrum.npz, used by make_figures.py)
"""
from __future__ import annotations

import itertools
import json
from pathlib import Path

import numpy as np
from scipy.linalg import eigh

ROOT = Path(__file__).resolve().parent.parent
BENCH = ROOT / "benchmarks"
N_DIM = 6


# ----------------------------------------------------------------- quaternions
def qmul(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    a0, a1, a2, a3 = a[..., 0], a[..., 1], a[..., 2], a[..., 3]
    b0, b1, b2, b3 = b[..., 0], b[..., 1], b[..., 2], b[..., 3]
    return np.stack([a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
                     a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
                     a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
                     a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0], axis=-1)


def left_mat(u: np.ndarray) -> np.ndarray:
    return np.stack([qmul(u, e) for e in np.eye(4)], axis=1)


def right_mat(u: np.ndarray) -> np.ndarray:
    return np.stack([qmul(e, u) for e in np.eye(4)], axis=1)


UNITS = np.eye(4)[1:]                       # i, j, k
L4 = [left_mat(u) for u in UNITS]
R4 = [right_mat(u) for u in UNITS]
Z4 = np.zeros((4, 4))
HK = [np.block([[L, Z4], [Z4, L]]) for L in L4]  # I, J, K on R^8


def check_quaternion_relations() -> float:
    I, J, K = HK
    Id = np.eye(8)
    errs = [I @ I + Id, J @ J + Id, K @ K + Id, I @ J - K, J @ K - I, K @ I - J,
            I + I.T, J + J.T, K + K.T]
    return float(max(np.abs(e).max() for e in errs))


def clifford_system(E: np.ndarray) -> list[np.ndarray]:
    Id = np.eye(4)
    return [np.block([[Id, Z4], [Z4, -Id]]), np.block([[Z4, Id], [Id, Z4]]),
            np.block([[Z4, -E], [E, Z4]])]


# ----------------------------------------------------------------- polynomials
# monomials of degree <= 3 as index triples into (x_1, ..., x_8, 1)
TRIPLES = np.array(list(itertools.combinations_with_replacement(range(9), 3)))
EXPS = TRIPLES                                   # 165 basis functions
_ONEHOT = [np.eye(9)[TRIPLES[:, t]][:, :8] for t in range(3)]


def poly_and_grad(X: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """Values (N, B) and gradients (N, B, 8) of all monomials of degree <= 3."""
    Xa = np.concatenate([X, np.ones((len(X), 1))], 1)
    f = [Xa[:, TRIPLES[:, t]] for t in range(3)]
    val = f[0] * f[1] * f[2]
    grad = ((f[1] * f[2])[..., None] * _ONEHOT[0] + (f[0] * f[2])[..., None] * _ONEHOT[1]
            + (f[0] * f[1])[..., None] * _ONEHOT[2])
    return val, grad


def assemble(X: np.ndarray, nu: np.ndarray, w: np.ndarray, chunk: int = 4000):
    B = len(EXPS)
    M = np.zeros((B, B)); S = np.zeros((B, B)); C = np.zeros((B, B))
    for s in range(0, len(X), chunk):
        x, n_, ww = X[s:s + chunk], nu[s:s + chunk], w[s:s + chunk]
        v, g = poly_and_grad(x)
        gt = (g - np.einsum("pbk,pk->pb", g, x)[..., None] * x[:, None, :]
              - np.einsum("pbk,pk->pb", g, n_)[..., None] * n_[:, None, :])
        M += (v * ww[:, None]).T @ v
        S += np.einsum("pbk,pck,p->bc", gt, gt, ww)
        for T in HK:
            Vf = np.einsum("pbk,pk->pb", g, x @ T.T)
            C += (Vf * ww[:, None]).T @ Vf
    return M, S, C


def galerkin(M, S, C, rel_cut=1e-9):
    m_ev, m_vec = eigh(M)
    keep = m_ev > rel_cut * m_ev.max()
    Q = m_vec[:, keep] / np.sqrt(m_ev[keep])
    lam, U = eigh(Q.T @ S @ Q)
    Cr = Q.T @ C @ Q
    return lam, U, Cr, Q


def cluster_spins(lam, U, Cr, tol):
    """Group eigenvalues into clusters, then diagonalise the Casimir in each."""
    out, i = [], 0
    while i < len(lam):
        j = i
        while j + 1 < len(lam) and lam[j + 1] - lam[i] < tol:
            j += 1
        Uc = U[:, i:j + 1]
        cas = np.linalg.eigvalsh(Uc.T @ Cr @ Uc)
        # 4 s (s + 1) = c  ->  2 s = -1 + sqrt(1 + c)
        two_s = np.round(-1 + np.sqrt(1 + np.maximum(cas, 0))).astype(int)
        counts = {f"{t}/2": int((two_s == t).sum()) for t in sorted(set(two_s.tolist()))}
        out.append({"lambda": float(lam[i:j + 1].mean()), "mult": j - i + 1,
                    "spin_counts": counts, "casimir": cas.tolist()})
        i = j + 1
    return out


# ----------------------------------------------------------------- surfaces
def s3_quadrature(n_u=4, n_phi=8):
    """Exact quadrature on S^3 for polynomials of degree <= 7.

    z1 = sqrt(u) e^{i phi1}, z2 = sqrt(1-u) e^{i phi2}; the measure is du dphi1 dphi2 / 2 and,
    after the phi-integrals, every monomial becomes a polynomial in u of degree <= 3.
    """
    t, wt = np.polynomial.legendre.leggauss(n_u)
    u, wu = (t + 1) / 2, wt / 2
    phi = 2 * np.pi * np.arange(n_phi) / n_phi
    U, P1, P2 = np.meshgrid(u, phi, phi, indexing="ij")
    W = np.broadcast_to(wu[:, None, None], U.shape) * (2 * np.pi / n_phi) ** 2 / 2
    q = np.stack([np.sqrt(U) * np.cos(P1), np.sqrt(U) * np.sin(P1),
                  np.sqrt(1 - U) * np.cos(P2), np.sqrt(1 - U) * np.sin(P2)], -1)
    return q.reshape(-1, 4), W.reshape(-1)


def clifford33():
    q, w = s3_quadrature()
    r = 1 / np.sqrt(2)
    A, Bq = np.meshgrid(np.arange(len(q)), np.arange(len(q)), indexing="ij")
    X = np.concatenate([r * q[A.ravel()], r * q[Bq.ravel()]], 1)
    nu = np.concatenate([X[:, :4], -X[:, 4:]], 1)
    W = (w[A.ravel()] * w[Bq.ravel()]) * r ** 6
    return X, nu, W


def fkm_F_grad(X, P):
    s = [np.einsum("pi,ij,pj->p", X, Pi, X) for Pi in P]
    r2 = (X ** 2).sum(1)
    F = r2 ** 2 - 2 * sum(si ** 2 for si in s)
    G = 4 * r2[:, None] * X - 8 * sum(si[:, None] * (X @ Pi.T) for si, Pi in zip(s, P))
    return F, G


def fkm_surface(E, level, n_target=30000, eps=0.02, seed=7):
    rng = np.random.default_rng(seed)
    P = clifford_system(E)
    pts = []
    total = 0
    while sum(len(p) for p in pts) < n_target:
        Y = rng.standard_normal((400000, 8))
        Y /= np.linalg.norm(Y, axis=1, keepdims=True)
        total += len(Y)
        F, _ = fkm_F_grad(Y, P)
        pts.append(Y[np.abs(F - level) < eps])
    X = np.concatenate(pts)
    for _ in range(3):                                       # Newton-project onto F = level
        F, G = fkm_F_grad(X, P)
        Gs = G - (G * X).sum(1, keepdims=True) * X
        X = X - ((F - level) / (Gs ** 2).sum(1))[:, None] * Gs
        X /= np.linalg.norm(X, axis=1, keepdims=True)
    F, G = fkm_F_grad(X, P)
    Gs = G - (G * X).sum(1, keepdims=True) * X
    gnorm = np.linalg.norm(Gs, axis=1)
    nu = Gs / gnorm[:, None]
    vol_s7 = np.pi ** 4 / 3
    W = gnorm * vol_s7 / total / (2 * eps)                   # coarea weights
    return X, nu, W, float(np.abs(F - level).max())


def structure_angles(X, nu):
    return sum(((X @ T.T) * nu).sum(1) ** 2 for T in HK)


# ----------------------------------------------------------------- driver
def analyse(name, X, nu, W, tol, extra=None):
    M, S, C = assemble(X, nu, W)
    lam, U, Cr, _ = galerkin(M, S, C)
    clusters = cluster_spins(lam, U, Cr, tol)
    pos = [c for c in clusters if c["lambda"] > 0.5]
    inv = [c["lambda"] for c in clusters if c["lambda"] > 0.5 and "0/2" in c["spin_counts"]]
    th = structure_angles(X, nu)
    area = float(W.sum())
    row = {
        "surface": name, "n": N_DIM, "points": int(len(X)), "basis": int(len(EXPS)),
        "area": area, "lambda1": pos[0]["lambda"], "lambda1_mult": pos[0]["mult"],
        "lambda1_spins": pos[0]["spin_counts"],
        "first_invariant_positive": inv[0] if inv else None,
        "angle_energy": float((th * W).sum()), "angle_max": float(th.max()),
        "low_spectrum": [{k: c[k] for k in ("lambda", "mult", "spin_counts")}
                         for c in clusters[:8]],
    }
    row.update(extra or {})
    row["lambda1_eq_n"] = bool(abs(row["lambda1"] - N_DIM) < (1e-6 if tol < 0.1 else 0.25))
    return row, lam


def main() -> None:
    rows = []
    qerr = check_quaternion_relations()
    rows.append({"check": "quaternion_relations", "max_error": qerr, "ok": qerr < 1e-12})

    X, nu, W = clifford33()
    r, lam_c = analyse("clifford_S3xS3", X, nu, W, tol=1e-6,
                       extra={"area_exact": float((2 * np.pi ** 2 * 0.5 ** 1.5) ** 2)})
    rows.append(r)

    lam_f = None
    for level in (-1 / 3, 1 / 3):
        Xf, nuf, Wf, ferr = fkm_surface(R4[0], level)
        r, lam = analyse("fkm_g4_21", Xf, nuf, Wf, tol=0.6,
                         extra={"level": level, "level_residual": ferr})
        rows.append(r)
        if r["lambda1_eq_n"] and lam_f is None:
            lam_f, Xs, nus, ws = lam, Xf, nuf, Wf
            Xt, nut, Wt, _ = fkm_surface(L4[0], level, n_target=15000)
            tilt = structure_angles(Xt, nut)
            rows.append({"surface": "fkm_g4_21_tilted", "level": level,
                         "angle_energy": float((tilt * Wt).sum()),
                         "angle_mean": float((tilt * Wt).sum() / Wt.sum()),
                         "angle_max": float(tilt.max()), "bessel_ok": bool(tilt.max() <= 1)})

    BENCH.mkdir(exist_ok=True)
    with open(BENCH / "hyperkahler_checks.jsonl", "w") as fh:
        for r in rows:
            fh.write(json.dumps(r) + "\n")
    np.savez_compressed(BENCH / "hyperkahler_spectrum.npz", clifford=lam_c,
                        fkm=lam_f if lam_f is not None else np.array([]))
    for r in rows:
        print(json.dumps({k: v for k, v in r.items() if k != "low_spectrum"}))


if __name__ == "__main__":
    main()
