#!/usr/bin/env python3
"""Conformal Willmore-Hersch balancing, min-max sweepouts and inequality search (n = 2).

Target: Yau's conjecture for closed EMBEDDED minimal surfaces in S^3: lambda_1 = 2 = n,
i.e. the strip n/2 = 1 < lambda_1 < 2 left open by Choi-Wang (lambda_1 >= n/2) is empty.

NUMERICAL EXPERIMENT, NOT A PROOF. For Lawson xi_{m,k} and KPS surfaces lambda_1 = 2 is
already a theorem (Choe-Soret 2009); the numbers here re-test it and probe which
conformal / min-max quantities could or could not exclude the strip.

1. Hersch / Li-Yau / Yang-Yau: Mobius balancing int phi_xi dA = 0 on meshes of the
   equator, Clifford torus, Lawson xi_{m,k} (g <= 15), KPS genus 6, their Mobius images,
   smooth perturbations and an embedded dumbbell sphere. Checks
   lambda_1 A <= 2 A(phi Sigma) <= 2 V_c <= 2 W and lambda_1 A <= 8 pi floor((g+3)/2).
2. Sweepouts: latitude spheres, parallel tori T_r, 2-parameter Mobius x T_r family,
   mean-curvature flow of T_r (exact ODE), and the discrete Plateau flow that builds each
   Lawson surface; lambda_1 tracked along all of them; Jacobi index and Courant nodal
   domains at the critical points; Steklov sigma_1 by Sturm-Liouville reduction.
3. Symbolic: SymPy identities on T_r, interval-arithmetic certificates (mpmath.iv),
   PSLQ identification, and a brute-force search for lower bounds lambda_1 >= 2 - c phi.

Outputs: visuals_conformal/*.png (300 dpi), results_conformal/{csv,json,md}.
Usage: .venv/bin/python scripts/attacks/conformal_minmax_attack.py [--quick]
"""
import argparse
import csv
import json
import math
import sys
import time
from pathlib import Path

import numpy as np
import scipy.sparse as sp
from scipy.integrate import solve_ivp
from scipy.optimize import least_squares, minimize
from scipy.sparse.csgraph import connected_components
from scipy.sparse.linalg import eigsh, spsolve
from scipy.spatial import ConvexHull

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "numerics"))
import yau_lawson_lambda1 as LW  # noqa: E402

PI = math.pi
TWO_PI2 = 2 * PI ** 2
STRIP_TOL = 0.05  # FEM tolerance: "in strip" means 1 < lambda_1 < 2 - STRIP_TOL


# ----------------------------------------------------------------------------- geometry
def mobius(X, xi):
    """Conformal map of S^3 fixing +-xi/|xi|, pushing mass toward xi; identity at xi=0."""
    xi = np.asarray(xi, float)
    q, a = xi @ xi, X @ xi
    return ((1 - q) * X + 2 * (1 + a)[:, None] * xi) / (1 + 2 * a + q)[:, None]


def ball(eta):
    """R^4 -> open unit ball B^4."""
    return eta / math.sqrt(1 + eta @ eta)


def tri_areas(V, F):
    e1, e2 = V[F[:, 1]] - V[F[:, 0]], V[F[:, 2]] - V[F[:, 0]]
    g = (e1 * e1).sum(1) * (e2 * e2).sum(1) - (e1 * e2).sum(1) ** 2
    return 0.5 * np.sqrt(np.maximum(g, 0))


def angle_defect(V, F):
    d = np.full(len(V), 2 * PI)
    for c in range(3):
        i, j, k = F[:, c], F[:, (c + 1) % 3], F[:, (c + 2) % 3]
        u, w = V[j] - V[i], V[k] - V[i]
        cos = (u * w).sum(1) / np.sqrt((u * u).sum(1) * (w * w).sum(1))
        np.subtract.at(d, i, np.arccos(np.clip(cos, -1, 1)))
    return d


def fib_sphere(n):
    i = np.arange(n) + 0.5
    z = 1 - 2 * i / n
    th = PI * (1 + 5 ** 0.5) * i
    r = np.sqrt(1 - z * z)
    p = np.stack([r * np.cos(th), r * np.sin(th), z], 1)
    return p, ConvexHull(p).simplices


def sphere_mesh(t=0.0, n=2000):
    """Latitude 2-sphere {x4 = t} in S^3 (t = 0: totally geodesic equator)."""
    p, F = fib_sphere(n)
    return np.hstack([math.sqrt(1 - t * t) * p, np.full((n, 1), t)]), F


def torus_mesh(r, N=72):
    """T_r = S^1(r) x S^1(sqrt(1-r^2)); r = 1/sqrt2 is the Clifford torus."""
    s = math.sqrt(1 - r * r)
    nu, nv = max(12, round(2 * N * r)), max(12, round(2 * N * s))
    U, W = np.meshgrid(2 * PI * np.arange(nu) / nu, 2 * PI * np.arange(nv) / nv, indexing="ij")
    V = np.stack([r * np.cos(U), r * np.sin(U), s * np.cos(W), s * np.sin(W)], -1).reshape(-1, 4)
    idx = np.arange(nu * nv).reshape(nu, nv)
    i1, j1 = np.roll(idx, -1, 0), np.roll(idx, -1, 1)
    ij = np.roll(i1, -1, 1)
    F = np.vstack([np.stack([idx, i1, ij], -1).reshape(-1, 3),
                   np.stack([idx, ij, j1], -1).reshape(-1, 3)])
    return V, F


def dumbbell_mesh(delta, n=3000, scale=0.6):
    """Embedded rotational sphere with a neck of relative width delta, carried into S^3
    by inverse stereographic projection (Willmore energy is conformally invariant)."""
    p, F = fib_sphere(n)
    w = delta + (1 - delta) * np.sin(PI * p[:, 2] / 2) ** 2
    y = scale * np.stack([w * p[:, 0], w * p[:, 1], 1.6 * p[:, 2]], 1)
    q = (y * y).sum(1)[:, None]
    return np.hstack([2 * y, q - 1]) / (1 + q), F


def perturb(V, eps, seed=0):
    """Smooth non-minimal perturbation: x -> normalise(x + eps * quadratic field)."""
    rng = np.random.default_rng(seed)
    A, B = rng.normal(size=(4, 4)), rng.normal(size=(4, 4, 4))
    fld = V @ A.T + 0.5 * np.einsum("ijk,nj,nk->ni", B, V, V)
    fld -= (fld * V).sum(1)[:, None] * V
    W = V + eps * fld / np.abs(fld).max()
    return W / np.linalg.norm(W, axis=1, keepdims=True)


def plateau_flow(corners, n, iters=1600, snaps=(), tol=1e-11, relax=0.5):
    """Pinkall-Polthier-type flow Delta X = -2X on the Lawson quadrilateral (same scheme as
    numerics/yau_lawson_lambda1.py), with closed-surface snapshots for spectral flow."""
    P1, Q1, P2, Q2 = corners
    u = np.linspace(0, 1, n + 1)
    U, Vv = (g[..., None] for g in np.meshgrid(u, u, indexing="ij"))
    X = ((1 - U) * (1 - Vv) * P1 + U * (1 - Vv) * Q1 + U * Vv * P2 + (1 - U) * Vv * Q2)
    X = X.reshape(-1, 4)
    X /= np.linalg.norm(X, axis=1, keepdims=True)
    T = LW.quad_mesh(n)
    ii, jj = np.meshgrid(np.arange(n + 1), np.arange(n + 1), indexing="ij")
    inner = ((ii > 0) & (ii < n) & (jj > 0) & (jj < n)).ravel()
    free, fixed = np.where(inner)[0], np.where(~inner)[0]
    edges = [(P1, Q1), (Q1, P2), (P2, Q2), (Q2, P1)]
    out, step, it = [], np.inf, 0
    for it in range(iters + 1):
        if it in snaps:
            Vs, Fs, _ = LW.assemble(X.copy(), T, edges)
            out.append((it, Vs, Fs, quad_modulus(X, n)))
        K, Mm, _ = LW.fem(X, T)
        K = K.tocsr()
        rhs = 2 * (Mm @ X)[free] - K[free][:, fixed] @ X[fixed]
        Xn = spsolve(K[free][:, free].tocsc(), rhs)
        Xn /= np.linalg.norm(Xn, axis=1, keepdims=True)
        step = np.abs(Xn - X[free]).max()
        X[free] = (1 - relax) * X[free] + relax * Xn
        X[free] /= np.linalg.norm(X[free], axis=1, keepdims=True)
        if step < tol:
            break
    V, F, pieces = LW.assemble(X, T, edges)
    return dict(V=V, F=F, X=X, n=n, pieces=pieces, step=float(step), iters=it, snaps=out)


def quad_modulus(X, n):
    """Extremal-length modulus of the Lawson quadrilateral (P1Q2 | Q1P2): Dirichlet energy
    of u harmonic, u = 0 / 1 on the two sides, Neumann on the others. Conformal invariant."""
    K, _, _ = LW.fem(X, LW.quad_mesh(n))
    K = K.tocsr()
    idx = np.arange((n + 1) ** 2).reshape(n + 1, n + 1)
    fixed = np.concatenate([idx[0], idx[n]])
    free = np.setdiff1d(np.arange((n + 1) ** 2), fixed)
    u = np.zeros((n + 1) ** 2)
    u[idx[n]] = 1
    u[free] = spsolve(K[free][:, free].tocsc(), -K[free][:, fixed] @ u[fixed])
    return float(u @ (K @ u))


# ----------------------------------------------------------------------------- spectra
def analyse(V, F, nev=10):
    K, M, A = LW.fem(V, F)
    a = np.asarray(M.sum(1)).ravel()
    vals, vecs = eigsh(K, k=nev, M=M, sigma=-0.01, which="LM")
    o = np.argsort(vals)
    vals, vecs = vals[o], vecs[:, o]
    Hv = -(K @ V) / a[:, None] + 2 * V  # Delta x + 2x = mean curvature vector
    Hv -= (Hv * V).sum(1)[:, None] * V
    Hn = np.linalg.norm(Hv, axis=1)
    return dict(K=K, M=M, a=a, area=float(A), vals=vals, vecs=vecs, lam1=float(vals[1]),
                W=float((a * (1 + Hn ** 2 / 4)).sum()),
                H_L2=float(np.sqrt((a * Hn ** 2).sum() / A)),
                H_p99=float(np.percentile(Hn, 99)))


def nodal_domains(F, f, rel=1e-8):
    E = np.vstack([F[:, [0, 1]], F[:, [1, 2]], F[:, [2, 0]]])
    nV, cnt = len(f), 0
    for sgn in (1, -1):
        on = sgn * f > rel * np.abs(f).max()
        e = E[on[E[:, 0]] & on[E[:, 1]]]
        adj = sp.coo_matrix((np.ones(len(e)), (e[:, 0], e[:, 1])), shape=(nV, nV))
        _, lab = connected_components(adj, directed=False)
        cnt += len(np.unique(lab[on]))
    return cnt


def jacobi_index(V, F, st, expect=None, tol=0.12):
    """Index/nullity of -Delta - |A|^2 - 2 for a MINIMAL surface in S^3, with
    |A|^2 = 2(1 - K) (Gauss equation) and K from angle defects (lumped)."""
    pot = 4 * st["a"] - 2 * angle_defect(V, F)
    P = sp.diags(pot)
    nev = min(len(V) - 2, (expect or 8) + 14)
    sig = -(pot / st["a"]).max() - 1.0
    mu = np.sort(eigsh(st["K"] - P, k=nev, M=st["M"], sigma=sig, which="LM")[0])
    return int((mu < -tol).sum()), int((np.abs(mu) <= tol).sum()), mu


# ----------------------------------------------------------------------------- Hersch
def com(V, a, xi):
    return (a[:, None] * mobius(V, xi)).sum(0) / a.sum()


def hersch_balance(V, F, st):
    """Solve int phi_xi dA = 0 (Hersch / Li-Yau). The four coordinates of phi_xi o x are
    then M-orthogonal to constants, so the discrete Rayleigh quotient bounds lambda_1^h."""
    a = st["a"]
    sol = least_squares(lambda e: com(V, a, ball(e)), np.zeros(4), xtol=1e-15,
                        ftol=1e-15, gtol=1e-15, method="lm")
    xi = ball(sol.x)
    Y = mobius(V, xi)
    num = sum(Y[:, c] @ (st["K"] @ Y[:, c]) for c in range(4))
    den = sum(Y[:, c] @ (st["M"] @ Y[:, c]) for c in range(4))
    Ac = float(tri_areas(Y, F).sum())
    return dict(xi=xi, xi_norm=float(np.linalg.norm(xi)),
                com_res=float(np.linalg.norm(com(V, a, xi))),
                hersch_discrete=float(num / den), conf_area=Ac,
                hersch_cont=2 * Ac / st["area"])


def conformal_area_max(V, F, starts=3, seed=1, maxiter=500):
    """max_xi Area(phi_xi Sigma) -- lower bound for the Li-Yau conformal volume V_c."""
    f = lambda e: -tri_areas(mobius(V, ball(e)), F).sum()  # noqa: E731
    rng = np.random.default_rng(seed)
    best = (-f(np.zeros(4)), np.zeros(4))
    for s in range(starts):
        e0 = np.zeros(4) if s == 0 else 0.6 * rng.normal(size=4)
        r = minimize(f, e0, method="Nelder-Mead",
                     options=dict(xatol=1e-7, fatol=1e-10, maxiter=maxiter))
        if -r.fun > best[0]:
            best = (-r.fun, ball(r.x))
    return float(best[0]), float(np.linalg.norm(best[1]))


def yang_yau(g):
    return 8 * PI * ((g + 3) // 2), 8 * PI * math.ceil((g + 3) / 2)


# ----------------------------------------------------------------------------- Steklov
def steklov_torus(theta0, amax=4):
    """sigma_1 of Omega = {theta <= theta0} in S^3, metric dth^2 + cos^2 du^2 + sin^2 dv^2,
    modes f(th) e^{i(au+bv)}: (cs f')'/(cs) = (a^2/c^2 + b^2/s^2) f, f'(th0) = sigma f."""
    best = np.inf
    for a in range(amax + 1):
        for b in range(amax + 1):
            if a == b == 0:
                continue
            e = 1e-5
            f0, fp0 = (1.0, a * a * e / 2) if b == 0 else (1.0, b / e)

            def rhs(t, y, a=a, b=b):
                c, s = math.cos(t), math.sin(t)
                return [y[1] / (c * s), c * s * (a * a / c ** 2 + b * b / s ** 2) * y[0]]
            y = solve_ivp(rhs, (e, theta0), [f0, math.cos(e) * math.sin(e) * fp0],
                          method="DOP853", rtol=1e-12, atol=1e-14).y[:, -1]
            best = min(best, y[1] / (math.cos(theta0) * math.sin(theta0) * y[0]))
    return float(best)


def steklov_ball(rho, lmax=4):
    """sigma_1 of the geodesic ball B_rho in S^3: (sin^2 f')' = l(l+1) f, f ~ r^l."""
    best = np.inf
    for l in range(1, lmax + 1):
        e = 1e-5
        y = solve_ivp(lambda t, y, l=l: [y[1] / math.sin(t) ** 2, l * (l + 1) * y[0]],
                      (e, rho), [1.0, math.sin(e) ** 2 * l / e], method="DOP853",
                      rtol=1e-12, atol=1e-14).y[:, -1]
        best = min(best, y[1] / (math.sin(rho) ** 2 * y[0]))
    return float(best)


# ----------------------------------------------------------------------------- symbolic
def symbolic_families():
    import sympy as S
    r, t = S.symbols("r t", positive=True)
    s = S.sqrt(1 - r ** 2)
    A, H = 4 * S.pi ** 2 * r * s, s / r - r / s
    W = S.simplify(A * (1 + H ** 2 / 4))
    lam = 1 / s ** 2  # r <= 1/sqrt2
    out = {
        "W(T_r)": str(W),
        "W(T_r) == pi^2/(r s)": bool(S.simplify(W - S.pi ** 2 / (r * s)) == 0),
        "1 - A/W == (1-2r^2)^2": bool(S.simplify(1 - A / W - (1 - 2 * r ** 2) ** 2) == 0),
        "2 - lam1 == |H| r/s  (r<=1/sqrt2)":
            bool(S.simplify((2 - lam) - (1 - 2 * r ** 2) / (r * s) * r / s) == 0),
        "lam1 == 2/(1+sqrt(1-A/W))  (r<=1/sqrt2)":
            bool(S.simplify(lam - 2 / (1 + (1 - 2 * r ** 2))) == 0),
        "lam1*A/(2W) == 2 r^2  (r<=1/sqrt2)": bool(S.simplify(lam * A / (2 * W) - 2 * r ** 2) == 0),
    }
    As, ls = 4 * S.pi * (1 - t ** 2), 2 / (1 - t ** 2)
    Hs = 2 * t / S.sqrt(1 - t ** 2)
    out["latitude: lam1*A == 8 pi (Hersch equality)"] = bool(S.simplify(ls * As - 8 * S.pi) == 0)
    out["latitude: W == 4 pi"] = bool(S.simplify(As * (1 + Hs ** 2 / 4) - 4 * S.pi) == 0)
    x = S.symbols("x", positive=True)
    f = (x - S.sin(x) * S.cos(x)) / S.sin(x) ** 2
    out["Steklov l=1 on S^3 balls: f=(x - sin x cos x)/sin^2 x solves (sin^2 f')' = 2f"] = \
        bool(S.simplify(S.diff(S.sin(x) ** 2 * S.diff(f, x), x) - 2 * f) == 0)
    out["  => sigma_1(hemisphere) = f'(pi/2)/f(pi/2) = 4/pi"] = \
        bool(S.simplify(S.diff(f, x).subs(x, S.pi / 2) / f.subs(x, S.pi / 2) - 4 / S.pi) == 0)
    return out


def certify_nonpos(f, lo, hi, max_boxes=200000):
    """Branch-and-bound with mpmath interval arithmetic: proves f <= 0 on [lo, hi]."""
    from mpmath import iv
    stack, n = [(lo, hi)], 0
    while stack:
        a, b = stack.pop()
        n += 1
        if n > max_boxes:
            return False, n, None
        y = f(iv.mpf([a, b]))
        if y.b <= 0:
            continue
        if b - a < 1e-12:
            return False, n, (a, b)
        m = 0.5 * (a + b)
        stack += [(a, m), (m, b)]
    return True, n, None


def interval_claims():
    from mpmath import iv
    pi = iv.pi
    sq = lambda r: iv.sqrt(1 - r ** 2)  # noqa: E731
    lam = lambda r: 1 / (1 - r ** 2)  # noqa: E731  (r <= 1/sqrt2)
    A = lambda r: 4 * pi ** 2 * r * sq(r)  # noqa: E731
    W = lambda r: pi ** 2 / (r * sq(r))  # noqa: E731
    H = lambda r: (1 - 2 * r ** 2) / (r * sq(r))  # noqa: E731
    claims = [
        ("T_r: lambda_1 A - 2W <= 0 (Li-Yau/Hersch)", lambda r: lam(r) * A(r) - 2 * W(r),
         0.01, 0.707),
        ("T_r: 2 - lambda_1 - |H| <= 0 (mean-curvature deficit bound)",
         lambda r: 2 - lam(r) - H(r), 0.02, 0.707),
        ("T_r: 1 - lambda_1 <= 0 (Choi-Wang level n/2)", lambda r: 1 - lam(r), 0.001, 0.707),
        ("T_r: 2 - lambda_1 - 2 sqrt(1 - A/W) <= 0 (Willmore deficit bound; uses the SymPy "
         "identity sqrt(1 - A/W) = 1 - 2r^2 on r <= 1/sqrt2)",
         lambda r: 2 - lam(r) - 2 * (1 - 2 * r ** 2), 0.02, 0.707),
    ]
    res = []
    for name, f, lo, hi in claims:
        ok, n, bad = certify_nonpos(f, lo, hi)
        res.append(dict(claim=name, interval=[lo, hi], certified=ok, boxes=n, failing_box=bad))
    return res


def pslq_identify(vals):
    import mpmath as mp
    mp.mp.dps = 20
    out = {}
    for k, v in vals.items():
        try:
            out[k] = dict(value=v, identify=mp.identify(v, ["pi", "log(2)", "sqrt(2)"],
                                                         tol=1e-9))
        except Exception as e:  # pragma: no cover
            out[k] = dict(value=v, identify=None, error=str(e))
    return out


def candidate_search(rows):
    """Lower bounds lambda_1 >= 2 - c * phi(invariants), phi = 0 on minimal surfaces.
    c* = smallest constant consistent with every sample that is clearly below 2."""
    def defi(r):
        return max(0.0, 1 - r["area"] / r["willmore"]) if r["willmore"] > 0 else 0.0
    grammar = [
        ("1 - A/W", 2, defi),
        ("sqrt(1 - A/W)", 3, lambda r: math.sqrt(defi(r))),
        ("2 sqrt(1-A/W)/(1+sqrt(1-A/W))", 6,
         lambda r: 2 * math.sqrt(defi(r)) / (1 + math.sqrt(defi(r)))),
        ("||H||_L2", 1, lambda r: r["H_L2"]),
        ("||H||_p99", 1, lambda r: r["H_p99"]),
        ("sqrt(||H||_L2)", 2, lambda r: math.sqrt(r["H_L2"])),
        ("||H||_L2 sqrt(A/8pi)", 4, lambda r: r["H_L2"] * math.sqrt(r["area"] / (8 * PI))),
        ("(W - A)/(8 pi)", 3, lambda r: (r["willmore"] - r["area"]) / (8 * PI)),
    ]
    sets = {"rotational_families": [r for r in rows if r["kind"] in ("torus_family",
                                                                    "latitude_sweep")],
            "all_samples": [r for r in rows if r["kind"] != "minimal"]}
    out = []
    for name, cx, phi in grammar:
        rec = dict(phi=name, complexity=cx)
        for sname, R in sets.items():
            below = [(2 - r["lambda1"], phi(r), r["name"]) for r in R
                     if r["lambda1"] < 2 - STRIP_TOL]
            if not below:
                rec[sname] = dict(c_star=0.0, n_below=0)
                continue
            ratios = [(d / p if p > 1e-12 else math.inf, nm) for d, p, nm in below]
            c, worst = max(ratios)
            slack = [r["lambda1"] - (2 - c * phi(r)) for r in R] if math.isfinite(c) else []
            rec[sname] = dict(c_star=c, worst_sample=worst, n_below=len(below),
                              mean_slack=float(np.mean(slack)) if slack else None)
        out.append(rec)
    return out


# ----------------------------------------------------------------------------- pipeline
def row(kind, name, genus, st, **kw):
    lam1 = st["lam1"]
    r = dict(kind=kind, name=name, genus=genus, area=st["area"], willmore=st["W"],
             willmore_discrete=st["W"],
             lambda1=lam1, lambda2=float(st["vals"][2]), lambda1_x_area=lam1 * st["area"],
             H_L2=st["H_L2"], H_p99=st["H_p99"],
             in_strip=bool(1 < lam1 < 2 - STRIP_TOL), minimal=kind == "minimal")
    r.update(kw)
    return r


def run(quick=False):
    t0 = time.time()
    OUTV, OUTR = ROOT / "visuals_conformal", ROOT / "results_conformal"
    OUTV.mkdir(exist_ok=True)
    OUTR.mkdir(exist_ok=True)
    nL = 10 if quick else 14
    gmax = 6 if quick else 15
    rows, minimal, flows = [], {}, {}

    # ---- 1. critical points: equator, Clifford, Lawson xi_{m,k}, KPS6
    specs = [("equator", 0, None), ("Clifford", 1, None)]
    specs += [(f"xi_{g},1", g, (g, 1)) for g in range(2, gmax + 1)]
    specs += [] if quick else [("xi_2,2", 4, (2, 2)), ("xi_3,2", 6, (3, 2)),
                               ("xi_3,3", 9, (3, 3)), ("xi_4,3", 12, (4, 3)),
                               ("KPS_6", 6, "kps6")]
    flow_targets = {"xi_2,1", "xi_3,1", "xi_2,2", "KPS_6"}
    snaps = (0, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987)
    for name, g, spec in specs:
        mod, steklov, st2 = None, None, None  # st2: finer mesh for Richardson (error ~ h^2)
        if spec is None and g == 0:
            V, F = sphere_mesh(0.0, 1500 if quick else 4000)
            steklov = steklov_ball(PI / 2)
            if not quick:
                st2, w1, w2 = analyse(*sphere_mesh(0.0, 9000), 8), 4000, 9000
        elif spec is None:
            V, F = torus_mesh(1 / math.sqrt(2), 40 if quick else 80)
            mod, steklov = 1.0, steklov_torus(PI / 4)
            if not quick:
                st2, w1, w2 = analyse(*torus_mesh(1 / math.sqrt(2), 120), 8), 80 ** 2, 120 ** 2
        else:
            corners = LW.corners_from_gram(LW.KPS6_GRAM) if spec == "kps6" \
                else LW.lawson_corners(*spec)
            pf = plateau_flow(corners, nL, snaps=snaps if name in flow_targets else ())
            V, F, mod = pf["V"], pf["F"], quad_modulus(pf["X"], nL)
            if name in flow_targets:
                flows[name] = pf["snaps"]
            if not quick:
                pf2 = plateau_flow(corners, nL + 6)
                st2, w1, w2 = analyse(pf2["V"], pf2["F"], 8), nL ** 2, (nL + 6) ** 2
        st = analyse(V, F, 12)
        gm = (2 - (len(V) - len({tuple(sorted(e)) for e in np.vstack(
            [F[:, [0, 1]], F[:, [1, 2]], F[:, [2, 0]]]).tolist()}) + len(F))) // 2
        lam_rich, area_rich = st["lam1"], st["area"]
        if st2 is not None:
            lam_rich = (w2 * st2["lam1"] - w1 * st["lam1"]) / (w2 - w1)
            area_rich = (w2 * st2["area"] - w1 * st["area"]) / (w2 - w1)
        hb = hersch_balance(V, F, st)
        cmax, cmax_xi = conformal_area_max(V, F, starts=2 if quick else 3)
        expect = {0: 1, 1: 5}.get(g, 2 * g + 3 if spec and spec != "kps6" and spec[1] == 1
                                  else 4 * g)
        ind, nul, mu = jacobi_index(V, F, st, expect)
        clus = [i for i in range(1, len(st["vals"])) if abs(st["vals"][i] - st["lam1"]) < 0.06]
        nod = [nodal_domains(F, st["vecs"][:, i]) for i in clus]
        rng = np.random.default_rng(g)
        nod_x = [nodal_domains(F, V @ rng.normal(size=4)) for _ in range(4)]
        yy, yyc = yang_yau(g)
        r = row("minimal", name, g, st, genus_mesh=int(gm), lambda1_richardson=lam_rich,
                area_richardson=area_rich, mult_lambda1=len(clus),
                hersch_xi_norm=hb["xi_norm"], hersch_com_residual=hb["com_res"],
                hersch_bound_discrete=hb["hersch_discrete"], hersch_bound=hb["hersch_cont"],
                conformal_area_balanced=hb["conf_area"], conformal_area_max=cmax,
                conformal_area_argmax_norm=cmax_xi, yang_yau_floor=yy, yang_yau_ceil=yyc,
                li_yau_ratio=st["lam1"] * st["area"] / (2 * st["W"]),
                morse_index=ind, nullity=nul, morse_index_parity=ind % 2,
                nodal_domains_lambda1=max(nod) if nod else None,
                nodal_domains_coord=max(nod_x), modulus=mod, steklov_sigma1=steklov,
                vertices=len(V))
        r["in_strip"] = bool(1 < lam_rich < 2 - STRIP_TOL)
        r["jacobi_low_spectrum"] = [round(float(x), 4) for x in mu[:ind + nul + 2]]
        rows.append(r)
        minimal[name] = (V, F, st)
        print(f"[{time.time()-t0:6.1f}s] {name:8s} g={gm} V={len(V):6d} A={st['area']:.4f} "
              f"lam1={st['lam1']:.4f} (rich {lam_rich:.4f}) mult={len(clus)} ind={ind} "
              f"nul={nul} |xi*|={hb['xi_norm']:.1e} HB={hb['hersch_discrete']:.4f} "
              f"Acmax/A={cmax/st['area']:.5f} nodal={nod} mod={mod}", flush=True)

    # ---- 1b. Mobius orbits, perturbations, dumbbells (non-minimal comparison data)
    e = np.array([1.0, 0.3, -0.2, 0.5])
    e /= np.linalg.norm(e)
    orbit_src = ["equator", "Clifford", "xi_2,1", "xi_3,1"] + ([] if quick else ["xi_5,1"])
    for name in orbit_src:
        V, F, st0 = minimal[name]
        for tt in ([0.2, 0.4, 0.6] if quick else [0.1, 0.2, 0.3, 0.4, 0.5, 0.6]):
            Vt = mobius(V, tt * e)
            st = analyse(Vt, F, 8)
            hb = hersch_balance(Vt, F, st)
            # W is Mobius-invariant and W = A on minimal surfaces: use the exact value,
            # keep the mesh estimate (which drifts on strongly pushed meshes) as a diagnostic
            rows.append(row("mobius_orbit", f"{name}@t={tt}", rows_genus(rows, name), st,
                            orbit_of=name, t=tt, W_ratio=st["W"] / st0["W"],
                            willmore_discrete=st["W"], willmore=st0["area"],
                            hersch_xi_norm=hb["xi_norm"], hersch_bound=hb["hersch_cont"],
                            hersch_bound_discrete=hb["hersch_discrete"],
                            conformal_area_balanced=hb["conf_area"],
                            li_yau_ratio=st["lam1"] * st["area"] / (2 * st0["area"])))
    for name in ["Clifford", "xi_2,1", "xi_3,1"]:
        V, F, _ = minimal[name]
        for eps in [0.02, 0.05, 0.1, 0.2]:
            Vp = perturb(V, eps, seed=7)
            st = analyse(Vp, F, 8)
            hb = hersch_balance(Vp, F, st)
            rows.append(row("perturbed", f"{name}+{eps}", rows_genus(rows, name), st, eps=eps,
                            hersch_xi_norm=hb["xi_norm"], hersch_bound=hb["hersch_cont"],
                            hersch_bound_discrete=hb["hersch_discrete"],
                            li_yau_ratio=st["lam1"] * st["area"] / (2 * st["W"])))
    for d in [0.6, 0.35, 0.2, 0.12]:
        V, F = dumbbell_mesh(d, 2500 if quick else 5000)
        st = analyse(V, F, 8)
        hb = hersch_balance(V, F, st)
        rows.append(row("dumbbell", f"dumbbell_delta={d}", 0, st, hersch_xi_norm=hb["xi_norm"],
                        hersch_bound=hb["hersch_cont"],
                        hersch_bound_discrete=hb["hersch_discrete"],
                        li_yau_ratio=st["lam1"] * st["area"] / (2 * st["W"])))
    print(f"[{time.time()-t0:6.1f}s] orbits/perturbations/dumbbells done", flush=True)

    # ---- 2. sweepouts
    for tt in np.linspace(-0.9, 0.9, 13 if quick else 19):
        A, lam = 4 * PI * (1 - tt ** 2), 2 / (1 - tt ** 2)
        rows.append(dict(kind="latitude_sweep", name=f"S_t={tt:.2f}", genus=0, t=float(tt),
                         area=A, willmore=4 * PI, lambda1=lam, lambda1_x_area=lam * A,
                         H_L2=2 * abs(tt) / math.sqrt(1 - tt ** 2),
                         H_p99=2 * abs(tt) / math.sqrt(1 - tt ** 2),
                         steklov_sigma1=min(steklov_ball(math.acos(tt)),
                                            steklov_ball(PI - math.acos(tt))),
                         in_strip=bool(1 < lam < 2 - STRIP_TOL), minimal=abs(tt) < 1e-12,
                         li_yau_ratio=lam * A / (8 * PI), morse_index=1 if abs(tt) < 1e-12 else None))
    for rr in np.linspace(0.12, 0.98, 18 if quick else 36):
        s = math.sqrt(1 - rr * rr)
        A, lam, H = 4 * PI ** 2 * rr * s, 1 / max(rr, s) ** 2, abs(s / rr - rr / s)
        th0 = math.acos(rr)
        rows.append(dict(kind="torus_family", name=f"T_r={rr:.3f}", genus=1, r=float(rr),
                         area=A, willmore=PI ** 2 / (rr * s), lambda1=lam, lambda1_x_area=lam * A,
                         H_L2=H, H_p99=H, modulus=rr / s,
                         steklov_sigma1=min(steklov_torus(th0), steklov_torus(PI / 2 - th0)),
                         in_strip=bool(1 < lam < 2 - STRIP_TOL), minimal=False,
                         li_yau_ratio=lam * A * rr * s / (2 * PI ** 2)))
    grid = []  # 2-parameter family phi_{t e1}(T_r)
    for rr in np.linspace(0.3, 0.92, 7 if quick else 12):
        for tt in np.linspace(0, 0.7, 5 if quick else 9):
            V, F = torus_mesh(rr, 28 if quick else 40)
            st = analyse(mobius(V, tt * np.array([1.0, 0, 0, 0])), F, 6)
            grid.append(dict(r=rr, t=tt, area=st["area"], lambda1=st["lam1"], W=st["W"],
                             modulus=rr / math.sqrt(1 - rr * rr)))
    mcf = []  # exact MCF of T_r: d(r^2)/dt = -2(1 - 2r^2); 1 - 2r^2 = (1 - 2r0^2) e^{4t}
    for r0 in [0.70, 0.69, 0.66, 0.72, 0.74]:
        c0 = 1 - 2 * r0 ** 2
        tc = 0.25 * math.log(1 / abs(c0))
        for tt in np.linspace(0, 0.999 * tc, 60):
            r2 = (1 - c0 * math.exp(4 * tt)) / 2
            rr, s = math.sqrt(r2), math.sqrt(1 - r2)
            mcf.append(dict(r0=r0, t=tt, tau=tt / tc, r=rr, area=4 * PI ** 2 * rr * s,
                            lambda1=1 / max(rr, s) ** 2, modulus=rr / s))
    flow_rows = []
    for name, sn in flows.items():
        for it, Vs, Fs, md in sn:
            st = analyse(Vs, Fs, 8)
            nd = nodal_domains(Fs, st["vecs"][:, 1])
            rr = row("plateau_flow", f"{name}@it={it}", rows_genus(rows, name), st,
                     flow_of=name, iteration=it, modulus=md, nodal_domains_lambda1=nd,
                     li_yau_ratio=st["lam1"] * st["area"] / (2 * st["W"]))
            rows.append(rr)
            flow_rows.append(rr)
    print(f"[{time.time()-t0:6.1f}s] sweepouts done", flush=True)

    # ---- 3. symbolic / interval / PSLQ / candidate search / fits
    sym = symbolic_families()
    cert = interval_claims()
    mins = [r for r in rows if r["kind"] == "minimal"]
    lawson1 = [r for r in mins if r["name"] == "Clifford" or
               (r["name"].startswith("xi_") and r["name"].endswith(",1"))]
    gs = np.array([r["genus"] for r in lawson1], float)
    ind = np.array([r["morse_index"] for r in lawson1], float)
    coef = np.polyfit(gs, ind, 1)
    fit_index = dict(slope=float(coef[0]), intercept=float(coef[1]),
                     rounded=f"{round(coef[0])} g + {round(coef[1])}",
                     max_abs_residual=float(np.abs(ind - np.round(coef[0]) * gs
                                                   - np.round(coef[1])).max()),
                     data={r["name"]: r["morse_index"] for r in lawson1},
                     literature="Kapouleas-Wiygul: ind(xi_{g,1}) = 2g+3, nullity 6")
    Ar = np.array([r["area_richardson"] for r in lawson1])
    x, yA = 1 / (gs + 1), 1 - Ar / (8 * PI)
    fits = {}
    for key, p in [("x+x^3", 3), ("x+x^2", 2)]:
        Xd = np.stack([x, x ** p], 1)
        cf, *_ = np.linalg.lstsq(Xd, yA, rcond=None)
        fits[key] = dict(c1=float(cf[0]), c_hi=float(cf[1]), power=p,
                         rms=float(np.sqrt(np.mean((yA - Xd @ cf) ** 2))))
    f3 = fits["x+x^3"]
    fit_area = dict(model="1 - A(xi_{g,1})/8pi = c1 x + c3 x^3,  x = 1/(g+1)",
                    c1=f3["c1"], c3=f3["c_hi"], rms_residual=f3["rms"],
                    c1_rel_err_vs_ln2_over_2=f3["c1"] / (math.log(2) / 2) - 1,
                    alt_model_x_plus_x2=fits["x+x^2"], ln2_over_2=math.log(2) / 2,
                    literature="Heller-Heller-Traizet (arXiv:1907.07139): Area(xi_{1,g}) = "
                               "8 pi (1 - ln2/(2(g+1)) + O((g+1)^-3))",
                    note="FEM areas, Richardson-extrapolated in mesh size; genus 1..15")
    pslq = pslq_identify({
        "sigma1(hemisphere of S^3)": steklov_ball(PI / 2),
        "sigma1(Clifford solid torus)": steklov_torus(PI / 4),
        "area-fit c1": fit_area["c1"]})
    search = candidate_search(rows)
    ineq_rows = inequality_table(mins)
    disc = dict(
        disclaimer="Numerical experiment. Nothing here proves Yau's conjecture.",
        strip=dict(n=2, lower_choi_wang=1.0, conjecture=2.0, fem_tolerance=STRIP_TOL),
        minimal_surfaces_in_strip=[r["name"] for r in mins if r["in_strip"]],
        nonminimal_samples_in_strip=sorted({r["name"] for r in rows
                                            if r["in_strip"] and not r["minimal"]})[:40],
        sympy_identities=sym, interval_certificates=cert, morse_index_fit=fit_index,
        lawson_area_fit=fit_area, pslq=pslq, candidate_lower_bounds=search,
        verified_inequalities=ineq_rows,
        runtime_s=round(time.time() - t0, 1))
    with open(OUTR / "discovered_inequalities.json", "w") as fh:
        json.dump(disc, fh, indent=2, default=_json)
    keys = []
    for r in rows:
        keys += [k for k in r if k not in keys]
    with open(OUTR / "conformal_minmax_data.csv", "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=keys)
        w.writeheader()
        for r in rows:
            w.writerow({k: _csv(v) for k, v in r.items()})
    import conformal_minmax_figures as FIG
    FIG.figure1(rows, minimal, OUTV / "conformal_hersch_flow_landscape.png")
    FIG.figure2(rows, grid, mcf, flow_rows, OUTV / "minmax_spectral_flow_3d.png")
    FIG.figure3(rows, search, ineq_rows, fit_area, lawson1, OUTV / "symbolic_invariant_pareto.png")
    FIG.report(rows, disc, OUTR / "CONFORMAL_MINMAX_REPORT.md")
    print(f"[{time.time()-t0:6.1f}s] done", flush=True)
    return rows, disc


def rows_genus(rows, name):
    return next(r["genus"] for r in rows if r["name"] == name)


def inequality_table(mins):
    """Normalised slack (rhs - lhs)/|rhs| of proven inequalities on each minimal surface
    (>= 0: holds). Hersch is the discrete Rayleigh form, which holds exactly for the FEM
    eigenvalue; on minimal surfaces the continuum Hersch/Li-Yau bounds are equalities."""
    out = []
    for r in mins:
        lam, A, g = r["lambda1_richardson"], r["area_richardson"], r["genus"]
        out.append({
            "surface": r["name"],
            "Choi-Wang  λ₁ ≥ 1": lam - 1,
            "Hersch (discrete)  λ₁ʰ ≤ R[φ_ξ*∘x]":
                (r["hersch_bound_discrete"] - r["lambda1"]) / r["hersch_bound_discrete"],
            "Li-Yau  max_ξ A(φ_ξΣ) ≤ A(Σ)": (r["area"] - r["conformal_area_max"]) / r["area"],
            "Yang-Yau  λ₁A ≤ 8π⌊(g+3)/2⌋": (r["yang_yau_floor"] - lam * A) / r["yang_yau_floor"],
            "Li-Yau embedded  W < 8π": (8 * PI - A) / (8 * PI) if g else None,
            "Marques-Neves  A ≥ 2π² (g ≥ 1)": (A - TWO_PI2) / TWO_PI2 if g else None,
            "Yau  −|λ₁ − 2|/2": -abs(lam - 2) / 2,
        })
    return out


def _csv(v):
    if isinstance(v, float):
        return f"{v:.10g}"
    if isinstance(v, (list, tuple)):
        return " ".join(str(x) for x in v)
    return v


def _json(o):
    if isinstance(o, (np.floating, np.integer)):
        return o.item()
    if isinstance(o, np.ndarray):
        return o.tolist()
    return str(o)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--quick", action="store_true")
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    run(ap.parse_args().quick)
