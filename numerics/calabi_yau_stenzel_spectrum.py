"""Stenzel Ricci-flat metrics on T*S^{m+1} and the spectrum of the quadric link in S^{2m+3}.

Part 1 (Stenzel ODE).  On X_eps = {sum_{j=1}^{m+2} z_j^2 = eps^2}, cosh(tau) = |z|^2/eps^2, the
SO(m+2)-invariant potential F(tau) is Ricci-flat iff d/dtau (F')^{m+1} = c sinh^m(tau), i.e.
    F'' = c sinh^m(tau) / ((m+1) F'^m).
We integrate this with DOP853 (rtol 1e-13, atol 1e-15) from a small tau0 (exact initial value)
on 50,000 grid points and check
  * the integrated invariant (F')^{m+1} = c I_m(tau) against closed forms of I_m;
  * the genuine complex Monge-Ampere ratio  det(g_{j kbar}|_T) * |z|^2  (proportional to
    omega^{m+1} / (Omega ^ Omega-bar) for the residue form Omega), assembled from the Hessian
    of K(z) = F(tau(z)) at random points of X_eps: it must be constant;
  * convergence to the cone: (F')^{m+1} / (c e^{m tau} / (m 2^m)) -> 1.
Note: the requested normalization det(g)/sinh^{2m} is *not* the Ricci-flat invariant; the
residue-form ratio above is.

Part 2 (quadric link).  Sigma = {sum z_j^2 = 0} cap S^{2m+3} = V_2(R^{m+2}), z = (x + i y)/sqrt2
with (x, y) orthonormal, dim n = 2m+1, codimension 2 in S^{2m+3}.  Galerkin on the complex
monomials z^a zbar^b (|a|+|b| <= D), block-diagonal in the Reeb U(1) charge q = |a| - |b|.
Tangential gradients remove the normal frame {z, zbar, i zbar} of Sigma in R^{2m+4}.
Quadrature:
  * "stratified": exact product Gauss rule for Haar measure on V_2 (Gauss-Jacobi x trapezoid in
    hyperspherical coordinates for x in S^{m+1}, then y = H_x u, u from the S^m rule, H_x a
    Householder map e_N -> x); ~250k nodes, exact for the degree <= 8 integrands.
  * plain Monte Carlo (QR of Gaussian matrices) for comparison.
SO(m+2) content of each eigenspace via the so(m+2) Casimir.  Shape operators:
A_zbar(X,Y) = Re(X.Y), A_{i zbar}(X,Y) = Im(X.Y) (complex bilinear), so |A|^2 = sum |E_a.E_b|^2.

Usage:  OMP_NUM_THREADS=4 VECLIB_MAXIMUM_THREADS=4 python3 numerics/calabi_yau_stenzel_spectrum.py
Writes benchmarks/calabi_yau_stenzel_checks.jsonl and benchmarks/calabi_yau_stenzel.npz.
"""
from __future__ import annotations

import os

for _v in ("OMP_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "OPENBLAS_NUM_THREADS"):
    os.environ.setdefault(_v, "4")

import itertools  # noqa: E402
import json  # noqa: E402
import time  # noqa: E402
from pathlib import Path  # noqa: E402

import numpy as np  # noqa: E402
from scipy.integrate import quad, solve_ivp  # noqa: E402
from scipy.linalg import eigh  # noqa: E402
from scipy.special import roots_jacobi  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
BENCH = ROOT / "benchmarks"
RECORDS: list[dict] = []


def record(d: dict) -> None:
    RECORDS.append(d)
    print(json.dumps(d)[:240])


# ============================================================ Part 1: Stenzel ODE
def I_closed(m: int, t: np.ndarray) -> np.ndarray:
    """Closed forms of I_m(t) = int_0^t sinh^m."""
    c, s = np.cosh(t), np.sinh(t)
    if m == 1:
        return c - 1
    if m == 2:
        return (np.sinh(2 * t) - 2 * t) / 4
    if m == 3:
        return c ** 3 / 3 - c + 2 / 3
    if m == 4:
        return (np.sinh(4 * t) - 8 * np.sinh(2 * t) + 12 * t) / 32
    raise ValueError(m)


def kahler_metric(z: np.ndarray, tau: float, eps: float, F1: float, F2: float) -> np.ndarray:
    """g_{j kbar} = d_j d_kbar F(tau(z)), cosh tau = |z|^2/eps^2 (tau passed exactly)."""
    sh, ch = np.sinh(tau), np.cosh(tau)
    zz = np.outer(z.conj(), z) / eps ** 4  # d_j rho d_kbar rho
    d1 = 1 / sh  # dtau/drho
    d2 = -ch / sh ** 3
    return F1 * (np.eye(len(z)) / eps ** 2 * d1 + d2 * zz) + F2 * d1 ** 2 * zz


def point_on_Xeps(tau: float, eps: float, N: int, rng) -> np.ndarray:
    """Random z with sum z^2 = eps^2 and |z|^2 = eps^2 cosh tau."""
    Q, _ = np.linalg.qr(rng.standard_normal((N, 2)))
    a = eps * np.cosh(tau / 2)  # sqrt((cosh tau + 1)/2)
    b = eps * np.sinh(tau / 2)  # sqrt((cosh tau - 1)/2), no cancellation
    return a * Q[:, 0] + 1j * b * Q[:, 1]


def stenzel_ode(m: int, c: float = 1.0, eps: float = 1.0, tmax: float = 12.0,
                npts: int = 50_000, rng=None) -> dict:
    t0 = 1e-3
    y0 = (c * quad(lambda s: np.sinh(s) ** m, 0, t0, epsabs=0, epsrel=2e-14)[0]) ** (1 / (m + 1))

    def rhs(t, y):
        return [c * np.sinh(t) ** m / ((m + 1) * y[0] ** m)]

    t = np.linspace(t0, tmax, npts)
    tic = time.time()
    sol = solve_ivp(rhs, (t0, tmax), [y0], method="DOP853", rtol=1e-13, atol=1e-15,
                    t_eval=t, dense_output=False)
    F1 = sol.y[0]
    F2 = c * np.sinh(t) ** m / ((m + 1) * F1 ** m)
    ref = I_closed(m, t)
    small = t < 0.5  # closed forms cancel catastrophically near 0: use adaptive quadrature
    ref[small] = [quad(lambda s: np.sinh(s) ** m, 0, ti, epsabs=0, epsrel=2e-14)[0]
                  for ti in t[small]]
    integ = np.abs(F1 ** (m + 1) / (c * ref) - 1)
    # genuine Monge-Ampere ratio on X_eps at a subgrid
    N = m + 2
    # tau >= 0.05: near the bolt the Hessian terms F''/sinh^2 and F' cosh/sinh^3 ~ 1/tau^2 cancel
    idx = np.unique(np.linspace(np.searchsorted(t, 0.05), npts - 1, 400).astype(int))
    ratios = []
    for i in idx:
        z = point_on_Xeps(t[i], eps, N, rng)
        g = kahler_metric(z, t[i], eps, F1[i], F2[i])
        nrm = z.conj() / np.linalg.norm(z)  # T = {v : <v, zbar>_herm = 0}
        P = np.eye(N) - np.outer(nrm, nrm.conj())
        B = np.linalg.svd(P)[0][:, : N - 1]
        det = np.linalg.det(B.conj().T @ g.T @ B).real  # g(v, v) = v^T g vbar
        ratios.append(det * np.vdot(z, z).real)
    ratios = np.array(ratios)
    ma_spread = float(np.max(np.abs(ratios / np.median(ratios) - 1)))
    cone = F1 ** (m + 1) / (c * np.exp(m * t) / (m * 2 ** m))
    cone_exact = I_closed(m, t[-1]) / (np.exp(m * t[-1]) / (m * 2 ** m))
    rec = dict(part="stenzel_ode", m=m, n=2 * m + 1, ambient=f"C^{m + 2}", c=c, eps=eps,
               grid_points=npts, tau_max=tmax, method="DOP853", rtol=1e-13, atol=1e-15,
               nfev=int(sol.nfev), seconds=round(time.time() - tic, 3),
               integrated_rel_err_max=float(integ.max()),
               monge_ampere_ratio=float(np.median(ratios)),
               monge_ampere_rel_spread=ma_spread, monge_ampere_tau_min=float(t[idx[0]]),
               cone_ratio_at_tmax=float(cone[-1]),
               cone_ratio_minus_one=float(cone[-1] - 1),
               cone_ratio_vs_closed_form=float(abs(cone[-1] - cone_exact)),
               ok=bool(integ.max() < 1e-11 and ma_spread < 1e-11
                       and abs(cone[-1] - cone_exact) < 1e-11))
    record(rec)
    return dict(t=t[::50], F1=F1[::50], integ=integ[::50], cone=cone[::50],
                ma_t=t[idx], ma=ratios / np.median(ratios) - 1)


# ============================================================ Part 2: quadrature
def sphere_rule(d: int, k: int, L: int):
    """Product rule on S^d subset R^{d+1}, normalized weights; exact to degree
    min(2k-1, L-1)."""
    if d == 1:
        th = 2 * np.pi * np.arange(L) / L
        return np.stack([np.cos(th), np.sin(th)], 1), np.full(L, 1 / L)
    a = (d - 2) / 2
    tn, tw = roots_jacobi(k, a, a)
    tw = tw / tw.sum()
    P, W = sphere_rule(d - 1, k, L)
    X = np.concatenate([np.repeat(tn, len(W))[:, None],
                        np.sqrt(1 - np.repeat(tn, len(W)) ** 2)[:, None] * np.tile(P, (k, 1))], 1)
    return X, np.outer(tw, W).ravel()


def stiefel_rule(N: int, k: int, L: int):
    """Exact product rule for Haar measure on V_2(R^N), returned as z = (x + i y)/sqrt2."""
    X, wx = sphere_rule(N - 1, k, L)
    U, wu = sphere_rule(N - 2, k, L)
    U = np.concatenate([U, np.zeros((len(U), 1))], 1)  # in e_N^perp
    e = np.zeros(N)
    e[-1] = 1
    v = X - e
    nv = np.einsum("ij,ij->i", v, v)
    nv[nv < 1e-30] = 1.0
    Z, W = [], []
    for i in range(len(X)):  # Householder H = I - 2 v v^T/|v|^2 maps e_N -> x
        Y = U - 2 * np.outer(U @ v[i], v[i]) / nv[i]
        Z.append((X[i][None, :] + 1j * Y) / np.sqrt(2))
        W.append(wx[i] * wu)
    return np.concatenate(Z), np.concatenate(W)


def stiefel_mc(N: int, S: int, rng):
    G = rng.standard_normal((S, N, 2))
    Q, R = np.linalg.qr(G)
    Q = Q * np.sign(np.diagonal(R, axis1=1, axis2=2))[:, None, :]
    return (Q[:, :, 0] + 1j * Q[:, :, 1]) / np.sqrt(2), np.full(S, 1 / S)


# ============================================================ Part 2: Galerkin
def monomials(N: int, D: int):
    """Exponent pairs (a, b) with |a| + |b| <= D, grouped by charge q = |a| - |b|."""
    exps = [e for d in range(D + 1) for e in itertools.product(range(d + 1), repeat=N)
            if sum(e) == d]
    out: dict[int, list] = {}
    for a in exps:
        for b in exps:
            if sum(a) + sum(b) <= D:
                out.setdefault(sum(a) - sum(b), []).append((np.array(a), np.array(b)))
    return out


def eval_block(z: np.ndarray, basis, D: int):
    """Values f (S,K), ambient Wirtinger derivatives dz, dzb (S,K,N)."""
    S, N = z.shape
    zp = np.ones((D + 1, S, N), complex)
    zbp = np.ones((D + 1, S, N), complex)
    for p in range(1, D + 1):
        zp[p] = zp[p - 1] * z
        zbp[p] = zbp[p - 1] * z.conj()
    K = len(basis)
    f = np.empty((S, K), complex)
    dz = np.zeros((S, K, N), complex)
    dzb = np.zeros((S, K, N), complex)
    for k, (a, b) in enumerate(basis):
        fac = [zp[a[j], :, j] * zbp[b[j], :, j] for j in range(N)]
        f[:, k] = np.prod(fac, 0)
        for j in range(N):
            rest = np.prod([fac[i] for i in range(N) if i != j], 0) if N > 1 else 1
            if a[j]:
                dz[:, k, j] = a[j] * zp[a[j] - 1, :, j] * zbp[b[j], :, j] * rest
            if b[j]:
                dzb[:, k, j] = b[j] * zp[a[j], :, j] * zbp[b[j] - 1, :, j] * rest
    return f, dz, dzb


def assemble(z, w, basis, D, chunk=4000):
    S, N = z.shape
    K = len(basis)
    Mm = np.zeros((K, K), complex)
    Am = np.zeros((K, K), complex)
    Cm = np.zeros((K, K), complex)
    pairs = [(a, b) for a in range(N) for b in range(a + 1, N)]
    for s0 in range(0, S, chunk):
        zc, wc = z[s0:s0 + chunk], w[s0:s0 + chunk]
        f, dz, dzb = eval_block(zc, basis, D)
        G = np.concatenate([dz + dzb, 1j * (dz - dzb)], 2)  # real-coordinate gradient (x, y)
        nrm = [np.concatenate([zc.real, zc.imag], 1),          # z      (sphere normal)
               np.concatenate([zc.real, -zc.imag], 1),         # zbar
               np.concatenate([zc.imag, zc.real], 1)]          # i zbar
        for nv in nrm:
            G = G - np.einsum("skd,sd->sk", G, nv)[:, :, None] * nv[:, None, :]
        sw = np.sqrt(wc)
        fw = f * sw[:, None]
        Mm += fw.conj().T @ fw
        Gw = (G * sw[:, None, None]).transpose(0, 2, 1).reshape(-1, K)
        Am += Gw.conj().T @ Gw
        # so(N) Killing fields K_ab(z) = e_a z_b - e_b z_a, derivative df(K) = dz.K + dzb.conj(K)
        Lf = np.stack([dz[:, :, a] * zc[:, b, None] - dz[:, :, b] * zc[:, a, None]
                       + dzb[:, :, a] * zc[:, b, None].conj() - dzb[:, :, b] * zc[:, a, None].conj()
                       for a, b in pairs], 1) * sw[:, None, None]
        Lf = Lf.reshape(-1, K)
        Cm += Lf.conj().T @ Lf
    return Mm, Am, Cm


def solve_block(Mm, Am, Cm, tol=1e-10):
    s, V = eigh(Mm)
    keep = s > tol * s.max()
    W = V[:, keep] / np.sqrt(s[keep])
    lam, U = eigh(W.conj().T @ Am @ W)
    C = W.conj().T @ Cm @ W
    cas = np.real(np.einsum("ki,kl,li->i", U.conj(), C, U))
    return lam, cas, int(keep.sum())


def cluster(lams, cas, qs, tol):
    order = np.argsort(lams)
    lams, cas, qs = lams[order], cas[order], qs[order]
    out, i = [], 0
    while i < len(lams):
        j = i
        while j + 1 < len(lams) and lams[j + 1] - lams[i] < tol:
            j += 1
        sl = slice(i, j + 1)
        qc: dict[str, int] = {}
        for q in qs[sl]:
            qc[str(int(q))] = qc.get(str(int(q)), 0) + 1
        out.append(dict(**{"lambda": float(lams[sl].mean())}, mult=j - i + 1, charges=qc,
                        casimir=sorted({round(float(c), 3) for c in cas[sl]})))
        i = j + 1
    return out


def link_spectrum(m: int, z, w, D: int, label: str, tol: float):
    N = m + 2
    n = 2 * m + 1
    lams, cass, qs = [], [], []
    tic = time.time()
    dims = {}
    for q, basis in sorted(monomials(N, D).items()):
        Mm, Am, Cm = assemble(z, w, basis, D)
        lam, cas, r = solve_block(Mm, Am, Cm)
        dims[str(q)] = r
        lams.append(lam)
        cass.append(cas)
        qs.append(np.full(len(lam), q))
    lams, cass, qs = map(np.concatenate, (lams, cass, qs))
    spec = cluster(lams, cass, qs, tol)
    nonconst = [c for c in spec if c["lambda"] > 1e-6]
    first = nonconst[0]
    basic = [c for c in nonconst if "0" in c["charges"]][0]
    rec = dict(part="link_spectrum", quadrature=label, m=m, n=n, ambient=f"S^{2 * m + 3}",
               points=int(len(w)), degree=D, block_dims=dims, seconds=round(time.time() - tic, 2),
               lambda1=first["lambda"], lambda1_mult=first["mult"],
               lambda1_charges=first["charges"], lambda1_casimir=first["casimir"],
               lambda1_rel_err=abs(first["lambda"] - n) / n,
               expected_mult=2 * (m + 2),
               basic_gap=basic["lambda"], basic_gap_expected=4 * m,
               basic_gap_mult=basic["mult"], basic_gap_rel_err=abs(basic["lambda"] - 4 * m) / (4 * m),
               low_spectrum=[c for c in spec if c["lambda"] < 6 * n],
               ok=bool(abs(first["lambda"] - n) / n < 5e-4 and first["mult"] == 2 * (m + 2)
                       and abs(basic["lambda"] - 4 * m) / (4 * m) < 5e-4 and basic["lambda"] > n))
    record(rec)
    return rec


# ============================================================ Part 2: curvature
def link_curvature(m: int, S: int, rng) -> dict:
    N, n = m + 2, 2 * m + 1
    z, _ = stiefel_mc(N, S, rng)
    A2, H, kmin, kmax = [], [], np.inf, -np.inf
    for zi in z:
        nr = [np.concatenate([zi.real, zi.imag]), np.concatenate([zi.real, -zi.imag]),
              np.concatenate([zi.imag, zi.real])]
        P = np.eye(2 * N) - sum(np.outer(v, v) for v in nr)
        E = np.linalg.svd(P)[0][:, :n]
        Ec = E[:N] + 1j * E[N:]  # columns: tangent frame as complex vectors
        B = Ec.T @ Ec            # complex bilinear X.Y: A_zbar = Re B, A_izbar = Im B
        A2.append(np.sum(np.abs(B) ** 2))
        H.append(abs(np.trace(B)))
        # sectional curvatures of frame planes: K = 1 + Re(B_aa B_bb) + Im.. - |B_ab|^2
        Ar, Ai = B.real, B.imag
        Kab = 1 + np.outer(np.diag(Ar), np.diag(Ar)) + np.outer(np.diag(Ai), np.diag(Ai)) \
            - Ar ** 2 - Ai ** 2
        off = ~np.eye(n, dtype=bool)
        kmin, kmax = min(kmin, Kab[off].min()), max(kmax, Kab[off].max())
    A2, H = np.array(A2), np.array(H)
    R = n * (n - 1) - A2
    rec = dict(part="link_curvature", m=m, n=n, codim_in_sphere=2, samples=S,
               normA_sq_mean=float(A2.mean()), normA_sq_expected=4 * m,
               normA_sq_max_dev=float(np.max(np.abs(A2 - 4 * m))),
               claimed_3n=3 * n, normA_sq_equals_3n=bool(np.allclose(A2, 3 * n)),
               mean_curvature_max=float(H.max()),
               scalar=float(R.mean()), scalar_expected=2 * m * (2 * m - 1),
               scalar_sasaki_einstein=2 * m * (2 * m + 1),
               frame_sectional_min=float(kmin), frame_sectional_max=float(kmax),
               isoparametric_hypersurface_dim=2 * m + 2,
               isoparametric_hypersurface_normA_sq=3 * (2 * m + 2),
               ok=bool(np.max(np.abs(A2 - 4 * m)) < 1e-12 and H.max() < 1e-12))
    record(rec)
    return rec


# ============================================================ main
def main() -> None:
    rng = np.random.default_rng(20261213)
    BENCH.mkdir(exist_ok=True)
    npz: dict[str, np.ndarray] = {}
    for m in (1, 2, 3, 4):
        d = stenzel_ode(m, rng=rng)
        for k, v in d.items():
            npz[f"ode_m{m}_{k}"] = v
    for m in (1, 2, 3, 4):
        link_curvature(m, 2000, rng)
    orders = {1: (63, 63), 2: (12, 12), 3: (5, 9)}
    for m in (1, 2, 3):
        N = m + 2
        z, w = stiefel_rule(N, *orders[m])
        sigma = np.abs((z ** 2).sum(1)).max()
        record(dict(part="quadrature", m=m, nodes=int(len(w)), weight_sum=float(w.sum()),
                    max_abs_sum_z2=float(sigma),
                    max_norm_dev=float(np.abs(np.einsum("ij,ij->i", z, z.conj()).real - 1).max()),
                    ok=bool(sigma < 1e-13)))
        rec = link_spectrum(m, z, w, 4, "stratified_exact", 1e-6)
        for c in rec["low_spectrum"]:
            npz.setdefault(f"spec_m{m}", [])
        npz[f"spec_m{m}"] = np.array([[c["lambda"], c["mult"],
                                       sum(v for k, v in c["charges"].items() if k == "0"),
                                       sum(v for k, v in c["charges"].items() if abs(int(k)) == 1),
                                       sum(v for k, v in c["charges"].items() if abs(int(k)) >= 2)]
                                      for c in rec["low_spectrum"]])
        conv = []
        for D in (1, 2, 3, 4):
            r = link_spectrum(m, z, w, D, "stratified_exact", 1e-6)
            conv.append([D, len(w), r["lambda1"], r["basic_gap"]])
        zm, wm = stiefel_mc(N, 250_000, rng)
        for S in (1000, 4000, 16000, 64000, 250_000):
            r = link_spectrum(m, zm[:S], np.full(S, 1 / S), 2 if S < 250_000 else 4,
                              "monte_carlo", 0.05 * m)
            conv.append([-r["degree"], S, r["lambda1"], r["basic_gap"]])
        npz[f"conv_m{m}"] = np.array(conv)
    with open(BENCH / "calabi_yau_stenzel_checks.jsonl", "w") as fh:
        for r in RECORDS:
            fh.write(json.dumps(r) + "\n")
    np.savez_compressed(BENCH / "calabi_yau_stenzel.npz", **npz)
    print("all ok:", all(r.get("ok", True) for r in RECORDS if r.get("quadrature") != "monte_carlo"))


if __name__ == "__main__":
    main()
