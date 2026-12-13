"""Steklov (Dirichlet-to-Neumann) spectra of domains in S^{n+1} bounded by minimal hypersurfaces.

Domains treated (all rotationally symmetric, so the DtN operator is diagonal in Fourier /
spherical-harmonic modes and each mode reduces to a radial ODE):

* spherical cap  {t < T} in S^m (m = n+1), polar angle t, metric dt^2 + sin^2 t g_{S^{m-1}}.
  Mode of degree k:  g'' + (m-1) cot t g' - k(k+m-2)/sin^2 t g = 0,  g ~ t^k at t = 0.
  T = pi/2 is the hemisphere bounded by the totally geodesic equator S^n.
* the solid torus {theta < pi/4} in S^3 bounded by the Clifford torus, with
  x = (cos th e^{i p1}, sin th e^{i p2}), metric dth^2 + cos^2 th dp1^2 + sin^2 th dp2^2.
  Mode e^{i(k p1 + l p2)}:  g'' + 2 cot(2 th) g' - (k^2/cos^2 + l^2/sin^2) g = 0,  g ~ th^|l|.

For each mode the Steklov eigenvalue is sigma = g'(T) / g(T) (outward normal +d/dt). It is
computed two independent ways: (a) shooting with solve_ivp from a regular series start,
(b) a second-order finite-difference discretization of the Dirichlet problem g(T) = 1 and a
one-sided flux. The Laplace eigenvalue of the boundary for the same mode is printed alongside.

Results go to benchmarks/steklov_checks.jsonl. Exact control: for m = 2 the hemisphere has
sigma_k = k (conformal to the unit disk, isometric on the boundary).
"""
import json
import sys
from pathlib import Path

import numpy as np
from scipy.integrate import solve_ivp
import scipy.sparse as sp
import scipy.sparse.linalg as spla

OUT = Path(__file__).resolve().parents[1] / "benchmarks" / "steklov_checks.jsonl"


# ---------------------------------------------------------------- spherical caps
def cap_coeffs(m, k):
    p = lambda t: (m - 1) / np.tan(t)
    q = lambda t: k * (k + m - 2) / np.sin(t) ** 2
    return p, q, k  # regular exponent k


def torus_coeffs(k, l):
    p = lambda t: 2.0 / np.tan(2 * t)
    q = lambda t: k * k / np.cos(t) ** 2 + l * l / np.sin(t) ** 2
    return p, q, abs(l)


def sigma_shoot(p, q, a, T, t0=1e-4):
    """g'' + p g' - q g = 0 from g ~ t^a; returns g'(T)/g(T)."""
    g0 = t0 ** a
    dg0 = a * t0 ** (a - 1) if a > 0 else 0.0
    f = lambda t, y: [y[1], -p(t) * y[1] + q(t) * y[0]]
    sol = solve_ivp(f, (t0, T), [g0, dg0], rtol=1e-11, atol=1e-14, method="DOP853")
    g, dg = sol.y[0, -1], sol.y[1, -1]
    return dg / g


def sigma_fd(p, q, a, T, N=4000):
    """Finite-difference DtN for one mode: solve on (0,T] with g(T)=1 and the regularity
    condition g(0)=0 (a>0) or g'(0)=0 (a=0); flux by 2nd-order one-sided difference."""
    t = np.linspace(0.0, T, N + 1)
    h = t[1] - t[0]
    n_int = N  # unknowns g_0..g_{N-1}; g_N = 1
    main = np.zeros(n_int); lo = np.zeros(n_int - 1); up = np.zeros(n_int - 1)
    rhs = np.zeros(n_int)
    for i in range(1, n_int):
        ti = t[i]
        cm = 1 / h**2 - p(ti) / (2 * h)
        cp = 1 / h**2 + p(ti) / (2 * h)
        main[i] = -2 / h**2 - q(ti)
        lo[i - 1] = cm
        if i + 1 < n_int:
            up[i] = cp
        else:
            rhs[i] -= cp  # g_N = 1
    if a > 0:
        main[0] = 1.0  # g(0) = 0
    else:
        main[0] = -1.0; up[0] = 1.0  # g'(0) = 0
    A = sp.diags([lo, main, up], [-1, 0, 1], format="csc")
    g = np.append(spla.spsolve(A, rhs), 1.0)
    return (3 * g[-1] - 4 * g[-2] + g[-3]) / (2 * h)


def record(rows, **kw):
    rows.append(kw)
    print(json.dumps(kw))


def main():
    rows = []
    # Exact control: hemisphere in S^2 has sigma_k = k.
    for k in (1, 2, 3):
        p, q, a = cap_coeffs(2, k)
        s = sigma_shoot(p, q, a, np.pi / 2)
        record(rows, domain="hemisphere", ambient="S^2", n=1, mode=[k], sigma_shoot=s,
               sigma_fd=sigma_fd(p, q, a, np.pi / 2), sigma_exact=float(k),
               lambda_boundary=float(k * k))
    # Caps in S^{n+1}, n = 2, 3, 4; T = pi/2 is the equatorial hemisphere.
    for n in (2, 3, 4):
        m = n + 1
        for T in (np.pi / 4, np.pi / 3, np.pi / 2, 2 * np.pi / 3):
            for k in (1, 2, 3):
                p, q, a = cap_coeffs(m, k)
                record(rows, domain="cap", ambient=f"S^{m}", n=n, cap_angle=T, mode=[k],
                       sigma_shoot=sigma_shoot(p, q, a, T), sigma_fd=sigma_fd(p, q, a, T),
                       lambda_boundary=k * (k + n - 1) / np.sin(T) ** 2)
    # Clifford solid torus in S^3 (n = 2); the other side is the mirror image (k <-> l).
    for k, l in [(1, 0), (0, 1), (1, 1), (2, 0), (0, 2), (2, 1), (1, 2)]:
        p, q, a = torus_coeffs(k, l)
        record(rows, domain="clifford_solid_torus", ambient="S^3", n=2, mode=[k, l],
               sigma_shoot=sigma_shoot(p, q, a, np.pi / 4),
               sigma_fd=sigma_fd(p, q, a, np.pi / 4),
               lambda_boundary=2.0 * (k * k + l * l))
    # Summary: sigma_1 per domain = min over nonconstant modes.
    for dom in ("hemisphere", "cap", "clifford_solid_torus"):
        for amb in sorted({r["ambient"] for r in rows if r["domain"] == dom}):
            for T in sorted({r.get("cap_angle") for r in rows
                             if r["domain"] == dom and r["ambient"] == amb},
                            key=lambda x: -1 if x is None else x):
                sel = [r for r in rows if r["domain"] == dom and r["ambient"] == amb
                       and r.get("cap_angle") == T]
                s1 = min(r["sigma_shoot"] for r in sel)
                err = max(abs(r["sigma_shoot"] - r["sigma_fd"]) for r in sel)
                record(rows, summary=True, domain=dom, ambient=amb, cap_angle=T,
                       sigma1=s1, sigma1_ge_1=bool(s1 >= 1 - 1e-6), shoot_vs_fd_err=err)
    OUT.write_text("".join(json.dumps(r) + "\n" for r in rows))
    print(f"wrote {len(rows)} rows to {OUT}", file=sys.stderr)


if __name__ == "__main__":
    main()
