"""A lower bound for T / W from the thickness of the region, without eigenvalues (surfaces in S^3).

Let f be harmonic in Omega in S^3, h = |grad f|, t = |Hess f|, T = int t^2, W = int h^2, d = distance to the boundary.  Bochner's
formula  Lap h^2 / 2 = t^2 + 2 h^2,  multiplied by psi with psi = 0 on the boundary, and Kato's inequality t^2 >= 3/2 |grad h|^2 give
    T >= int 3/2 (1 + psi) |grad h|^2 + h <grad h, grad psi> + 2 psi h^2           for psi >= 0.
For psi = psi(d) the right side is bounded below on each normal segment, with volume factor J = 1 - M sin^2 s, M = 1 + k^2, k the
principal curvature.  If Sigma is embedded and minimal with k <= Lam, every segment has length at least arccot Lam.  So
T >= B(Lam) W on each side, and lam_1 >= 1 + B(Lam) / 2.  ThicknessBound.lean has the core of a proof of B >= 1 / (3 (1 + Lam^2)).  This script
  1. tests T >= 3/2 int d^2 h^2 on the Clifford torus in closed form,
  2. computes B(Lam) for a good choice of psi (any psi gives a valid bound),
  3. computes the true minimum of T / W on one side of Lawson's surfaces, the most that such a bound can give.

    python3 numerics/thickness_bound.py        writes results_hessian/thickness.json
"""
import os
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import json
import multiprocessing as mp
import time

import numpy as np
from scipy.integrate import quad, solve_ivp
from scipy.linalg import eigh
from scipy.optimize import minimize_scalar
from scipy.sparse import diags
from scipy.sparse.linalg import eigsh

import gluing_yau as gy
import hessian_resonance as hr

L = hr.L


# ------------------------------------------------------------------------------ 1. closed form on the Clifford torus
def clifford(a, b):
    """T, W and D = int d^2 |grad f|^2 for the harmonic f = g(r) e^{i(a x + b y)} in the solid torus r < pi/4."""
    r0, R = 1e-3, np.pi / 4

    def rhs(r, y):
        return [y[1], -(1 / np.tan(r) - np.tan(r)) * y[1] + (a * a / np.cos(r) ** 2 + b * b / np.sin(r) ** 2) * y[0]]
    c2 = (a * a + b * (2 * b + 1) * 0 + b) / (4 * b + 4)
    sol = solve_ivp(rhs, (r0, R), [r0 ** b * (1 + c2 * r0 ** 2), (b * r0 ** (b - 1) if b else 0) + (b + 2) * c2 * r0 ** (b + 1)],
                    rtol=1e-11, atol=1e-16, dense_output=True, method="DOP853")

    def dens(r):
        g, h = sol.sol(r) / sol.y[0, -1]
        c, s, t = np.cos(r), np.sin(r), np.tan(r)
        H = (rhs(r, (g, h))[1], -a * a * g / c ** 2 - t * h, -b * b * g / s ** 2 + h / t)
        off = (a * (h + t * g) / c, b * (h - g / t) / s, a * b * g / (c * s))
        e = h * h + (a * a / c ** 2 + b * b / s ** 2) * g * g
        return np.array([sum(x * x for x in H) + 2 * sum(x * x for x in off), e, (R - r) ** 2 * e]) * 2 * c * s
    return [quad(lambda r: dens(r)[i], r0, R, limit=200)[0] for i in range(3)]


# ------------------------------------------------------------------------------ 2. the best bound from the thickness
def shape(M, rho, n=4000):
    """psi with psi' = (int_s^rho J) / J, constant beyond rho: the exact optimum, up to a factor, in the limit Lam -> infinity."""
    s = np.linspace(0, rho, n + 1)
    J = lambda s: 1 - M * np.sin(s) ** 2
    m = (s[1:] + s[:-1]) / 2
    tail = np.r_[np.cumsum((J(m) * rho / n)[::-1])[::-1], 0]
    d = np.r_[(tail / np.maximum(J(s), 1e-300))[:-1], 0]
    return s, np.r_[0, np.cumsum((d[1:] + d[:-1]) / 2 * rho / n)], d


def lowest(M, c, psi, n=600):
    """Lowest eigenvalue on [0, c] of  int J (3/2 (1 + psi) h'^2 + psi' h h' + 2 psi h^2)  against  int J h^2."""
    s, e = np.linspace(0, c, n + 1), c / n
    A, D, B, C = (np.zeros(n + 1), np.zeros(n), np.zeros(n + 1), np.zeros(n))
    for g in (0.5 - 0.5 / np.sqrt(3), 0.5 + 0.5 / np.sqrt(3)):
        x = s[:-1] + e * g
        J = np.maximum(1 - M * np.sin(x) ** 2, 0) * e / 2
        v, d = np.interp(x, psi[0], psi[1]), np.interp(x, psi[0], psi[2], right=0)
        a, m = 1.5 * J * (1 + v) / e ** 2, 2 * J * v
        A[:-1] += a - J * d * (1 - g) / e + m * (1 - g) ** 2
        A[1:] += a + J * d * g / e + m * g ** 2
        D += -a + J * d * (1 - 2 * g) / (2 * e) + m * g * (1 - g)
        B[:-1] += J * (1 - g) ** 2
        B[1:] += J * g ** 2
        C += J * g * (1 - g)
    K = diags([D, A, D], [-1, 0, 1]).tocsc()
    return float(eigsh(K, 1, diags([C, B, C], [-1, 0, 1]).tocsc(), sigma=-1e-3, v0=np.ones(n + 1), return_eigenvectors=False)[0])


def optimum(cases, M, rho):
    """Best factor in front of the shape; every factor gives a valid bound."""
    s, v, d = shape(M, rho)
    f = lambda a: -min(lowest(m, c, (s, a * v, a * d)) for m, c in cases)
    r = minimize_scalar(f, bounds=(0, 12), method="bounded", options=dict(xatol=1e-3))
    return -r.fun, float(r.x)


def proved(Lam):
    """The psi of ThicknessBound.lean: (6/5) (x - x^2/2) / L^2 with x = L s; the theorem says that the value is at least 1 / (3 L^2)."""
    L2 = 1 + Lam ** 2
    s = np.linspace(0, 1 / np.sqrt(L2), 2001)
    x = s * np.sqrt(L2)
    psi = s, 1.2 / L2 * (x - x * x / 2), 1.2 / np.sqrt(L2) * (1 - x)
    return min(lowest(1 + (q * Lam) ** 2, c, psi) for q in (0, 0.5, 0.8, 1)
               for c in np.linspace(np.arctan2(1, Lam), np.arctan2(1, q * Lam), 5)) * L2


def universal(Lam):
    """B(Lam): normal segments of any principal curvature k <= Lam and any length from arccot Lam to arccot k."""
    rho = np.arctan2(1, Lam)
    cases = [(1 + (q * Lam) ** 2, c) for q in (0, 0.25, 0.5, 0.7, 0.8, 0.9, 0.95, 1)
             for c in np.unique(np.linspace(rho, np.arctan2(1, q * Lam), 6))]
    low, a = optimum(cases, 1 + Lam ** 2, rho)
    return dict(Lam=Lam, B=low, factor=a, proved=proved(Lam) / (1 + Lam ** 2))


# ------------------------------------------------------------------------------ 3. the true value on one side
CHUNK = 8  # base vertices per block: the memory of flux and single_layer scales with this


def flux(X, T, area, N, U, base, perms):
    """K' U: normal derivative of the harmonic single layer, principal value, at all vertices."""
    Q = hr._unit(np.einsum("qa,fad->fqd", hr._B, X[T]))
    wU = (area[:, None] * hr._W)[..., None]
    out = np.empty_like(U)
    x, nu = X[base], N[base]
    R = np.zeros((len(base), len(X)))
    for a in range(0, len(base), CHUNK):
        c = np.clip(np.einsum("bd,fqd->bfq", x[a:a + CHUNK], Q), -1, 1)
        rho, s = hr.polar(np.maximum(2 - 2 * c, 1e-14))
        g1 = (-np.cos(rho) * np.sin(rho) - (np.pi - rho)) / (4 * np.pi ** 2 * s ** 2)       # G'(rho), G = (pi - rho) cot(rho) / 4 pi^2
        k = -g1 * np.einsum("bd,fqd->bfq", nu[a:a + CHUNK], Q) / s * wU[None, ..., 0]          # d rho / d nu = -<nu, y> / sin(rho)
        for v in range(3):
            np.add.at(R[a:a + CHUNK].T, T[:, v], np.einsum("bfq,q->bf", k, hr._B[:, v]).T)
    for pm in perms:
        sign = 1.0
        # an isometry that exchanges the sides reverses the normal
        A, *_ = np.linalg.lstsq(X, X[pm], rcond=None)
        if (N[pm[base]] * (nu @ A)).sum() < 0:
            sign = -1.0
        out[pm[base]] = sign * (R @ U[pm])
    return out


def side(job):
    m, k, n, K = job
    t0 = time.time()
    res = dict(m=m, k=k, n=n, K=K, **sides(*hr.lawson_mesh(m, k, n), K), genus=m * k, seconds=round(time.time() - t0, 1))
    print(m, k, n, "V", res["V"], "max curvature %.3f" % res["curvature"], "one side", [round(o["kappa"], 3) for o in res["sides"]],
          {q: round(v, 3) for q, v in res["sides"][0]["conv"].items()}, "both %.3f" % res["both"], res["seconds"], flush=True)
    return res


def geneig(A, B, tol=1e-10, **kw):
    """Smallest generalized eigenvalue of (A, B), dropping the directions where B is numerically singular."""
    b, Q = np.linalg.eigh(B)
    keep = b > tol * b.max()
    Q = Q[:, keep] / np.sqrt(b[keep])
    return eigh(Q.T @ A @ Q, **kw)


def sides(X, T, base, perms, K):
    """Smallest T/W on each side and on both together, in the span of K eigenfunctions, for a mesh with its isometries."""
    T = gy.oriented(T)
    F = L.fem(X, T)
    N = gy.normals(X, T)
    lam, U = L.lowest(F["K"], F["M"], K + 1)
    lam, U = lam[1:], U[:, 1:]
    V = hr.single_layer(X, T, F["A"], U, [0.0], base, perms)[0]
    P = flux(X, T, F["A"], N, U, base, perms)
    M = F["M"]
    # gradients of V on the triangles and the shape operator dN
    e = np.stack([X[T[:, 2]] - X[T[:, 1]], X[T[:, 0]] - X[T[:, 2]], X[T[:, 1]] - X[T[:, 0]]], 1)
    nrm = hr._unit(np.stack([(-1) ** i * np.linalg.det(np.delete(np.stack([hr._unit(X[T].sum(1)), e[:, 2], -e[:, 1]], 1), i, 2)) for i in range(4)], 1))
    x = hr._unit(X[T].sum(1))
    lev = np.zeros((len(T), 3, 4))
    for i in range(3):                                                  # gradient of the hat function: rotate the edge by 90 degrees
        q = e[:, i]
        perp = e[:, (i + 1) % 3] - (e[:, (i + 1) % 3] * q).sum(1, keepdims=True) / (q * q).sum(1, keepdims=True) * q
        lev[:, i] = -perp / (perp * perp).sum(1, keepdims=True)
        lev[:, i] *= np.sign((lev[:, i] * (X[T[:, i]] - X[T[:, (i + 1) % 3]])).sum(1, keepdims=True))
    gV = np.einsum("fvd,fvk->fdk", lev, V[T])
    dN = np.einsum("fvd,fve->fde", lev, N[T])                           # dN[d, e]: derivative of N_e in direction d
    a = np.zeros((gV.shape[2], gV.shape[2]))
    for c in range(0, len(T), 20000):                                   # blocks of triangles keep the memory small
        g, d, A = gV[c:c + 20000], dN[c:c + 20000], F["A"][c:c + 20000]
        a += np.einsum("f,fdk,fde,fel->kl", A, g, d, g, optimize=True)
    a = (a + a.T) / 2
    curv = np.sqrt(np.maximum((dN ** 2).sum((1, 2)) / 2, 0)).max()
    out = []
    for sgn in (1, -1):                                                 # the side with outward normal sgn N
        g = U / 2 + sgn * P
        W = V.T @ (M @ g)
        H = 2 * V.T @ (F["K"] @ g)
        W, H = (W + W.T) / 2, (H + H.T) / 2
        w, Y = geneig(H - 2 * W - sgn * a, W)
        out.append(dict(kappa=float(w[0]), conv={int(q): float(geneig((H - 2 * W - sgn * a)[:q, :q], W[:q, :q], eigvals_only=True)[0])
                                                 for q in (10, 20, 40, K)}))
    S = V.T @ (M @ U)
    S = (S + S.T) / 2
    both = geneig((lam[:, None] + lam[None]) * S - 2 * S, S, eigvals_only=True)[0]
    return dict(V=len(X), curvature=float(curv), sides=out, both=float(both), lam=[float(v) for v in lam[:12]])


JOBS = [(1, 9, 12, 80), (1, 9, 8, 80), (1, 5, 12, 80), (3, 3, 12, 80), (2, 2, 16, 80), (1, 2, 16, 80), (1, 5, 8, 80), (1, 1, 24, 60), (1, 1, 12, 60),
        (2, 2, 8, 80), (1, 2, 8, 80), (3, 3, 8, 80)]
LAMS = [0.0, 0.25, 0.5, 0.75, 1.0, 1.5, 2.0, 3.0, 5.0, 8.0, 12.0, 20.0]

if __name__ == "__main__":
    modes = []
    for a, b in ((1, 0), (0, 1), (1, 1), (2, 0), (0, 2), (2, 1), (3, 1), (5, 0), (0, 5)):
        T, W, D = clifford(a, b)
        modes.append(dict(a=a, b=b, T=T, W=W, D=D))
        print((a, b), "T/W %.4f" % (T / W), "T / (3/2 int d^2 h^2) %.2f" % (T / 1.5 / D), flush=True)
    own = optimum([(2.0, np.pi / 4)], 2.0, np.pi / 4)
    print("Clifford torus, its own segments: B = %.4f" % own[0])
    t = np.linspace(0, 1, 200001)
    limit = 9 * np.trapezoid((1 - t) ** 3 * (2 + t) ** 2 / (9 * (1 + t)), t)
    print("limit of B Lam^2: %.4f" % limit)
    with mp.Pool(4) as pool:
        A = pool.map_async(side, JOBS, chunksize=1)
        B = pool.map(universal, LAMS, chunksize=1)
        for r in B:
            print("Lam %.2f  B %.5f  B (1 + Lam^2) %.4f  factor %.2f  psi of the theorem %.4f" % (r["Lam"], r["B"], r["B"] * (1 + r["Lam"] ** 2), r["factor"], r["proved"] * (1 + r["Lam"] ** 2)))
        A = A.get()
    (hr.OUT / "thickness.json").write_text(json.dumps(dict(clifford=modes, own=own[0], limit=limit, bound=B, sides=A), indent=1) + "\n")
