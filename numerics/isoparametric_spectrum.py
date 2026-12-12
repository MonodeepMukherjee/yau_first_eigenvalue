"""Numerical checks of λ₁ = n for minimal isoparametric hypersurfaces in Sⁿ⁺¹.

These are checks, not proofs. Three independent methods are used:

1. **Analytic spectra.**
   * Clifford hypersurfaces Sᵏ(√(k/n)) × Sⁿ⁻ᵏ(√((n-k)/n)): enumerate the product spectrum
     E(j, l) = j(j+k-1) n/k + l(l+n-k-1) n/(n-k). The least nonzero value should be n, with
     multiplicity n + 2 (the coordinate functions).
   * Cartan hypersurface, m = 1: M³ = SO(3)/(Z₂×Z₂) ⊂ S⁴ with the induced, left-invariant metric.
     Its exact spectrum comes from the spin-ℓ representations, restricted to the K-invariant
     vectors. This is a (2ℓ+1)-dimensional eigenproblem for each ℓ.
2. **Small sparse discrete check.** A finite-difference Laplacian on the flat Clifford torus
   S¹(1/√2) × S¹(1/√2) ⊂ S³, solved with a sparse eigensolver. No dense matrices.
3. **Ritz–Galerkin on restricted polynomials (all examples).**
   * Cartan–Münzner polynomial F. For g = 3 it is the Cartan cubic over R, C, H, O (m = 1, 2, 4, 8).
     For g = 4 it is an FKM polynomial F = |x|⁴ - 2 Σ ⟨Pᵢx, x⟩² from a Clifford system.
   * The script checks |∇F|² = g² r^{2g-2} and ΔF = c r^{g-2} numerically, and reads off c.
   * The minimal level is f = c/(g n), as proved in `Isoparametric.lean`. Uniform samples of
     Sⁿ⁺¹ are moved to it along normal geodesics. The isoparametric foliation has a constant
     Jacobian on each level, so the samples are uniform on M.
   * The Laplacian is projected onto restrictions of polynomials of degree ≤ d. For a minimal M,
     coordinate functions are exact eigenfunctions with eigenvalue n (Takahashi). We report:
     - the smallest nonzero Ritz value, which should be ≈ n;
     - its multiplicity, which should be n + 2;
     - the principal angles between that Ritz eigenspace and span{x₁, …, x_{n+2}};
     - the next Ritz value, which should be > n.
     Ritz values are upper bounds for the true eigenvalues. Monte Carlo quadrature adds an
     O(N^{-1/2}) error.

Memory: matrices are at most (basis dim)² ≤ ~400², and the gradient tensors are built in chunks.
The peak RSS is printed at the end. It stays well under 3 GB.

Usage: python3 numerics/isoparametric_spectrum.py [--samples 20000] [--quick]
"""

from __future__ import annotations

import argparse
import itertools
import math
import resource
import sys

import numpy as np
import scipy.linalg as sla
import scipy.sparse as sp
import scipy.sparse.linalg as spla

# ---------------------------------------------------------------------------------------------
# 1a. Clifford hypersurfaces: analytic product spectrum
# ---------------------------------------------------------------------------------------------


def clifford_spectrum(n: int, k: int, jmax: int = 6) -> tuple[float, int]:
    """Least nonzero eigenvalue of Sᵏ(√(k/n)) × Sⁿ⁻ᵏ(√((n-k)/n)) and its multiplicity."""

    def sphere_mult(m: int, j: int) -> int:
        # dimension of degree-j spherical harmonics on Sᵐ
        if j == 0:
            return 1
        return math.comb(m + j, m) - math.comb(m + j - 2, m)

    vals: dict[float, int] = {}
    for j in range(jmax + 1):
        for l in range(jmax + 1):
            e = j * (j + k - 1) * n / k + l * (l + n - k - 1) * n / (n - k)
            key = round(e, 9)
            vals[key] = vals.get(key, 0) + sphere_mult(k, j) * sphere_mult(n - k, l)
    nonzero = sorted(v for v in vals if v > 1e-12)
    return nonzero[0], vals[nonzero[0]]


# ---------------------------------------------------------------------------------------------
# 1b. Cartan m = 1: exact spectrum on SO(3)/(Z₂×Z₂) via spin-ℓ representations
# ---------------------------------------------------------------------------------------------


def spin_matrices(l: int) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Hermitian spin-ℓ matrices Jx, Jy, Jz of size 2ℓ+1."""
    ms = np.arange(l, -l - 1, -1, dtype=float)
    jp = np.zeros((2 * l + 1, 2 * l + 1), dtype=complex)
    for i in range(1, 2 * l + 1):
        m = ms[i]
        jp[i - 1, i] = math.sqrt(l * (l + 1) - m * (m + 1))
    jx = (jp + jp.conj().T) / 2
    jy = (jp - jp.conj().T) / (2j)
    jz = np.diag(ms).astype(complex)
    return jx, jy, jz


def cartan_m1_exact(lmax: int = 8) -> list[tuple[float, int]]:
    """Spectrum of the minimal Cartan hypersurface M³ ⊂ S⁴ (orbit of P = diag(-1,0,1)/√2).

    The induced metric on so(3) is ⟨X, X⟩ = |[X, P]|². In the basis Eᵢ it is diagonal, with
    aᵢ = 2(pⱼ - p_k)². The Laplacian on G/K acts on (V_ℓ)^K as Σ aᵢ⁻¹ Jᵢ². Here
    K = {diag(±1, ±1, ±1), det = 1} = {exp(iπJᵢ)}.
    """
    p = np.array([-1.0, 0.0, 1.0]) / math.sqrt(2.0)
    a = np.array([2 * (p[1] - p[2]) ** 2, 2 * (p[0] - p[2]) ** 2, 2 * (p[0] - p[1]) ** 2])
    out: dict[float, int] = {}
    for l in range(lmax + 1):
        js = spin_matrices(l)
        ks = [np.eye(2 * l + 1, dtype=complex)] + [sla.expm(1j * math.pi * j) for j in js]
        proj = sum(ks) / 4
        w, v = np.linalg.eigh((proj + proj.conj().T) / 2)
        basis = v[:, w > 0.5]
        if basis.shape[1] == 0:
            continue
        lap = sum(js[i] @ js[i] / a[i] for i in range(3))
        red = basis.conj().T @ lap @ basis
        for ev in np.linalg.eigvalsh((red + red.conj().T) / 2):
            key = round(float(ev), 8)
            # each K-invariant vector gives a (2ℓ+1)-dimensional eigenspace (left factor)
            out[key] = out.get(key, 0) + (2 * l + 1)
    return sorted(out.items())


# ---------------------------------------------------------------------------------------------
# 2. Sparse finite-difference check on the flat Clifford torus in S³
# ---------------------------------------------------------------------------------------------


def clifford_torus_fd(grid: int = 96, k: int = 6) -> np.ndarray:
    """First eigenvalues of the flat torus S¹(1/√2)×S¹(1/√2) by periodic finite differences."""
    r = 1 / math.sqrt(2)
    h = 2 * math.pi * r / grid
    d1 = sp.diags([np.full(grid, -2.0), np.ones(grid - 1), np.ones(grid - 1)], [0, -1, 1],
                  format="lil")
    d1[0, grid - 1] = 1.0
    d1[grid - 1, 0] = 1.0
    d1 = d1.tocsr() / h**2
    eye = sp.identity(grid, format="csr")
    lap = -(sp.kron(d1, eye) + sp.kron(eye, d1))
    vals = spla.eigsh(lap.tocsc(), k=k, sigma=-0.1, which="LM", return_eigenvectors=False)
    return np.sort(vals)


# ---------------------------------------------------------------------------------------------
# 3. Cartan–Münzner polynomials
# ---------------------------------------------------------------------------------------------


def cd_mult(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    """Cayley–Dickson product on batches of R^{2^k} (R, C, H, O)."""
    d = a.shape[-1]
    if d == 1:
        return a * b
    h = d // 2
    a1, a2, b1, b2 = a[..., :h], a[..., h:], b[..., :h], b[..., h:]

    def conj(x: np.ndarray) -> np.ndarray:
        y = -x.copy()
        y[..., 0] = x[..., 0]
        return y

    return np.concatenate(
        [cd_mult(a1, b1) - cd_mult(conj(b2), a2), cd_mult(b2, a1) + cd_mult(a2, conj(b1))], axis=-1
    )


def cartan_F(m: int):
    """Cartan's isoparametric cubic on R^{3m+2}, x = (u, v, X₁, X₂, X₃), Xᵢ ∈ R, C, H or O."""
    s3 = math.sqrt(3.0)

    def F(x: np.ndarray) -> np.ndarray:
        u, v = x[..., 0], x[..., 1]
        X1, X2, X3 = x[..., 2:2 + m], x[..., 2 + m:2 + 2 * m], x[..., 2 + 2 * m:2 + 3 * m]
        n1, n2, n3 = (X1**2).sum(-1), (X2**2).sum(-1), (X3**2).sum(-1)
        re = cd_mult(cd_mult(X1, X2), X3)[..., 0]
        return (u**3 - 3 * u * v**2 + 1.5 * u * (n1 + n2 - 2 * n3)
                + 1.5 * s3 * v * (n1 - n2) + 3 * s3 * re)

    return F


def fkm_F(m: int, l: int):
    """FKM quartic F = |x|⁴ - 2 Σᵢ ⟨Pᵢx, x⟩² for a Clifford system P₀..P_m on R^{2l} (m ≤ 2)."""
    eye = np.eye(l)
    z = np.zeros((l, l))
    ps = [np.block([[eye, z], [z, -eye]]), np.block([[z, eye], [eye, z]])]
    if m >= 2:
        assert l % 2 == 0
        e = np.kron(np.eye(l // 2), np.array([[0.0, -1.0], [1.0, 0.0]]))  # E² = -I
        ps.append(np.block([[z, e], [-e, z]]))
    ps = ps[: m + 1]
    for i, a in enumerate(ps):
        assert np.allclose(a, a.T) and np.allclose(a @ a, np.eye(2 * l))
        for b in ps[i + 1:]:
            assert np.allclose(a @ b + b @ a, 0)

    def F(x: np.ndarray) -> np.ndarray:
        r2 = (x**2).sum(-1)
        return r2**2 - 2 * sum(np.einsum("...i,ij,...j->...", x, p, x) ** 2 for p in ps)

    return F


def num_grad(F, x: np.ndarray, h: float = 1e-5) -> np.ndarray:
    """Central-difference gradient of F at a batch of points."""
    g = np.empty_like(x)
    for i in range(x.shape[-1]):
        e = np.zeros(x.shape[-1])
        e[i] = h
        g[..., i] = (F(x + e) - F(x - e)) / (2 * h)
    return g


def num_lap(F, x: np.ndarray, h: float = 1e-3) -> np.ndarray:
    lap = np.zeros(x.shape[:-1])
    f0 = F(x)
    for i in range(x.shape[-1]):
        e = np.zeros(x.shape[-1])
        e[i] = h
        lap += (F(x + e) - 2 * f0 + F(x - e)) / h**2
    return lap


def check_cartan_munzner(F, g: int, dim_ambient: int, rng) -> tuple[float, float, float]:
    """Return (max rel. error of |∇F|² = g² r^{2g-2}, spread of ΔF/r^{g-2}, c)."""
    x = rng.normal(size=(200, dim_ambient))
    r = np.linalg.norm(x, axis=1)
    gr = num_grad(F, x)
    err1 = np.max(np.abs((gr**2).sum(1) / (g**2 * r ** (2 * g - 2)) - 1))
    lap = num_lap(F, x) / r ** (g - 2)
    return float(err1), float(lap.std()), float(lap.mean())


# ---------------------------------------------------------------------------------------------
# Sampling the minimal hypersurface and Ritz–Galerkin
# ---------------------------------------------------------------------------------------------


def sample_minimal(F, g: int, N: int, t_star: float, n_samples: int, rng) -> np.ndarray:
    """Uniform samples of M = {f = t*} via normal-geodesic projection of uniform sphere points."""
    x = rng.normal(size=(int(n_samples * 1.05), N))
    x /= np.linalg.norm(x, axis=1, keepdims=True)
    f = np.clip(F(x), -1, 1)
    gr = num_grad(F, x)
    gs = gr - (g * f)[:, None] * x  # ∇_S f, using Euler's identity ⟨∇F, x⟩ = g F
    ng = np.linalg.norm(gs, axis=1)
    keep = ng > 1e-6
    x, f, gs, ng = x[keep], f[keep], gs[keep], ng[keep]
    nu = gs / ng[:, None]
    phi = np.arccos(f) / g
    phi_star = math.acos(t_star) / g
    s = phi - phi_star  # moving along +ν increases f, i.e. decreases φ
    y = np.cos(s)[:, None] * x + np.sin(s)[:, None] * nu
    # one Newton polish along the sphere normal of the level set
    for _ in range(2):
        fy = F(y)
        gy = num_grad(F, y)
        gsy = gy - (g * fy)[:, None] * y
        y = y - ((fy - t_star) / (gsy**2).sum(1))[:, None] * gsy
        y /= np.linalg.norm(y, axis=1, keepdims=True)
    return y[:n_samples]


def monomial_exponents(N: int, deg: int) -> list[tuple[int, ...]]:
    exps = []
    for d in range(deg + 1):
        for combo in itertools.combinations_with_replacement(range(N), d):
            e = [0] * N
            for c in combo:
                e[c] += 1
            exps.append(tuple(e))
    return exps


def eval_basis(y: np.ndarray, exps: list[tuple[int, ...]]) -> tuple[np.ndarray, np.ndarray]:
    """Values (B, K) and Euclidean gradients (B, K, N) of monomials at points y."""
    B, N = y.shape
    K = len(exps)
    val = np.ones((B, K))
    grad = np.zeros((B, K, N))
    for k, e in enumerate(exps):
        idx = [i for i in range(N) if e[i] > 0]
        v = np.ones(B)
        for i in idx:
            v = v * y[:, i] ** e[i]
        val[:, k] = v
        for i in idx:
            gi = e[i] * y[:, i] ** (e[i] - 1)
            for j in idx:
                if j != i:
                    gi = gi * y[:, j] ** e[j]
            grad[:, k, i] = gi
    return val, grad


def ritz_spectrum(F, g: int, N: int, n: int, t_star: float, deg: int, samples: int, rng,
                  chunk: int = 1500):
    y = sample_minimal(F, g, N, t_star, samples, rng)
    exps = monomial_exponents(N, deg)
    K = len(exps)
    M = np.zeros((K, K))
    S = np.zeros((K, K))
    for start in range(0, y.shape[0], chunk):
        yc = y[start:start + chunk]
        fc = F(yc)
        gr = num_grad(F, yc)
        gs = gr - (g * fc)[:, None] * yc
        nu = gs / np.linalg.norm(gs, axis=1, keepdims=True)
        val, grad = eval_basis(yc, exps)
        # tangential projection onto T M: remove the y and ν components
        grad -= np.einsum("bkn,bn->bk", grad, yc)[:, :, None] * yc[:, None, :]
        grad -= np.einsum("bkn,bn->bk", grad, nu)[:, :, None] * nu[:, None, :]
        M += val.T @ val
        S += np.einsum("bkn,bln->kl", grad, grad)
        del grad, val
    M /= y.shape[0]
    S /= y.shape[0]
    # Restricted monomials are linearly dependent on M (|x|² = 1, F = t*), so orthonormalize
    w, v = np.linalg.eigh(M)
    keep = w > 1e-9 * w.max()
    T = v[:, keep] / np.sqrt(w[keep])
    Sr = T.T @ S @ T
    lam, vec = np.linalg.eigh((Sr + Sr.T) / 2)
    coeffs = T @ vec  # columns: Ritz eigenfunctions in the monomial basis

    # Monte Carlo quadrature biases individual Ritz values (the n+2 coordinate eigenvalues split
    # by O(N^{-1/2})), so we use estimators that are robust to this:
    #  (i)  coordinate block: mean Rayleigh quotient of x₁..x_{n+2}, i.e. tr(S_c)/tr(M_c) ≈ n;
    #  (ii) Ritz spectrum on the L²(M)-orthogonal complement of {1, x₁..x_{n+2}}: min > n;
    #  (iii) the n+2 lowest nonzero Ritz vectors span the coordinate functions (principal angles).
    coord_idx = [exps.index(tuple(1 if j == i else 0 for j in range(N))) for i in range(N)]
    const_idx = exps.index(tuple([0] * N))
    Sc = S[np.ix_(coord_idx, coord_idx)]
    Mc = M[np.ix_(coord_idx, coord_idx)]
    lam_coord = float(np.trace(Sc) / np.trace(Mc))

    def orth(A: np.ndarray) -> np.ndarray:
        G = A.T @ M @ A
        ww, vv = np.linalg.eigh((G + G.T) / 2)
        kk = ww > 1e-9 * ww.max()
        return A @ vv[:, kk] / np.sqrt(ww[kk])

    C = np.zeros((K, N + 1))
    for i, ci in enumerate(coord_idx + [const_idx]):
        C[ci, i] = 1.0
    Qc = orth(C)
    Q = orth(T)  # orthonormal basis of the whole restricted space
    Qperp = orth(Q - Qc @ (Qc.T @ M @ Q))
    Sp = Qperp.T @ S @ Qperp
    lam_perp = float(np.linalg.eigvalsh((Sp + Sp.T) / 2).min())

    nz = lam > 1e-6 * max(1.0, n)
    lam1 = float(lam[nz][0])
    E = coeffs[:, np.where(nz)[0][: N]]
    sv = np.linalg.svd(orth(E).T @ M @ orth(C[:, :N]), compute_uv=False)
    max_angle = float(np.degrees(np.arccos(np.clip(sv.min(), -1, 1)))) if sv.size else 90.0
    return lam_coord, lam1, lam_perp, max_angle, K


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--samples", type=int, default=20000)
    ap.add_argument("--quick", action="store_true", help="fewer samples, skip m = 8")
    ap.add_argument("--seed", type=int, default=0)
    args = ap.parse_args()
    rng = np.random.default_rng(args.seed)
    samples = 6000 if args.quick else args.samples
    ok = True

    print("== 1a. Clifford hypersurfaces: analytic product spectrum ==")
    for n in range(2, 9):
        for k in range(1, n):
            lam1, mult = clifford_spectrum(n, k)
            good = abs(lam1 - n) < 1e-9 and mult == n + 2
            ok &= good
            if k <= n // 2:
                print(f"  n={n} k={k}: λ₁={lam1:.6g} mult={mult} (expect {n}, {n + 2}) "
                      f"{'OK' if good else 'FAIL'}")

    print("== 1b. Cartan m=1, SO(3)/(Z2xZ2) ⊂ S⁴: exact representation-theoretic spectrum ==")
    spec = cartan_m1_exact()
    print("  lowest eigenvalues (value, multiplicity):", spec[:4])
    nonzero = [s for s in spec if s[0] > 1e-9]
    good = abs(nonzero[0][0] - 3) < 1e-8 and nonzero[0][1] == 5
    ok &= good
    print(f"  λ₁ = {nonzero[0][0]:.8g}, mult {nonzero[0][1]} (expect 3, 5) {'OK' if good else 'FAIL'}")

    print("== 2. Sparse finite differences: flat Clifford torus in S³ ==")
    vals = clifford_torus_fd()
    good = abs(vals[1] - 2) < 0.01 and abs(vals[4] - 2) < 0.01
    ok &= good
    print(f"  first eigenvalues: {np.round(vals, 4)} (expect 0, 2×4) {'OK' if good else 'FAIL'}")

    print("== 3. Cartan–Münzner identities and Ritz–Galerkin on restricted polynomials ==")
    examples = [
        ("Clifford g=2 (1,1) ⊂ S³", None, 2, 1, 1, 3),
        ("Clifford g=2 (2,2) ⊂ S⁵", None, 2, 2, 2, 3),
        ("Cartan g=3 m=1 ⊂ S⁴", cartan_F(1), 3, 1, 1, 3),
        ("Cartan g=3 m=2 ⊂ S⁷", cartan_F(2), 3, 2, 2, 2),
        ("Cartan g=3 m=4 ⊂ S¹³", cartan_F(4), 3, 4, 4, 2),
        ("Cartan g=3 m=8 ⊂ S²⁵", cartan_F(8), 3, 8, 8, 2),
        ("FKM g=4 (1,1) ⊂ S⁵", fkm_F(1, 3), 4, 1, 1, 2),
        ("FKM g=4 (2,1) ⊂ S⁷", fkm_F(2, 4), 4, 2, 1, 2),
    ]
    for name, F, g, m1, m2, deg in examples:
        if args.quick and "m=8" in name:
            continue
        n = g * (m1 + m2) // 2
        N = n + 2
        if F is None:  # g = 2: F = |x|² - |y|², x ∈ R^{m₂+1}, y ∈ R^{m₁+1}
            a = m2 + 1

            def F(x, a=a):  # noqa: E731
                return (x[..., :a] ** 2).sum(-1) - (x[..., a:] ** 2).sum(-1)
        err, spread, c = check_cartan_munzner(F, g, N, rng)
        c_pred = g**2 * (m2 - m1) / 2
        t_star = c / (g * n)
        cm_ok = err < 1e-6 and spread < 1e-2 * max(1, abs(c)) + 1e-3
        lam_c, lam1, lam_perp, angle, K = ritz_spectrum(F, g, N, n, t_star, deg, samples, rng)
        good = cm_ok and abs(lam_c - n) < 0.03 * n and lam_perp > n and angle < 12
        ok &= good
        print(f"  {name}: n={n} |∇F|² err={err:.1e} c={c:+.3f} (g²(m₂-m₁)/2={c_pred:+.3f}) "
              f"t*={t_star:+.3f}")
        print(f"      deg≤{deg} (dim {K}): coord Rayleigh≈{lam_c:.4f} (expect {n}); "
              f"min Ritz ⊥ coords≈{lam_perp:.3f} (expect > {n}); lowest Ritz≈{lam1:.3f}; "
              f"max angle(first {N} Ritz vecs, coords)={angle:.1f}° {'OK' if good else 'FAIL'}")

    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    rss_mb = rss / 1e6 if sys.platform == "darwin" else rss / 1e3
    print(f"peak RSS ≈ {rss_mb:.0f} MB")
    print("ALL CHECKS PASSED" if ok else "SOME CHECKS FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
