"""Floating-point reproduction of Perdomo's Yau criterion for Carlotto-Schulz hypertori.

Stage 0 of docs/TARGET_CARLOTTO_SCHULZ.md: NOT rigorous. It checks that the ODE set-up,
shooting and criterion are understood before building interval enclosures.

Profile (Perdomo 2508.09104 eqs. (4),(6)):
  r' = cos a,  th' = sin a / sin r,
  a' = (2n-2) csc r cos a cot(2 th) - (2n-1) cot r sin a,
  th(0) = pi/4, r(0) = r0, a(0) = -pi/2;  at s* = T/4: r = pi/2, a = 0.
Yau ODE: z'' + (n-1)/2 (ln EG)' z' + (2n-1) z = 0, EG = sin^4 r sin^2(2 th) / 4.
Criterion: Yau holds iff z'(end) > 0 over one period from a critical point of z.

Usage: python3 scripts/cs_yau_shoot.py [n ...]
"""
import sys

import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

RTOL, ATOL = 1e-12, 1e-12


def profile_rhs(n):
    def f(_, y):
        r, th, a = y[:3]
        return [np.cos(a), np.sin(a) / np.sin(r),
                (2 * n - 2) * np.cos(a) / (np.sin(r) * np.tan(2 * th))
                - (2 * n - 1) * np.sin(a) / np.tan(r)]
    return f


def full_rhs(n):
    prof = profile_rhs(n)

    def f(t, y):
        r, th, a, z, w = y
        dlog = 4 * np.cos(a) / np.tan(r) + 4 * np.sin(a) / (np.tan(2 * th) * np.sin(r))
        return prof(t, y[:3]) + [w, -(n - 1) / 2 * dlog * w - (2 * n - 1) * z]
    return f


def quarter(n, r0, tmax=10.0):
    """Integrate from t=0 until r first reaches pi/2; return (t*, alpha(t*))."""
    ev = lambda _, y: y[0] - np.pi / 2
    ev.terminal, ev.direction = True, 0
    sol = solve_ivp(profile_rhs(n), (0, tmax), [r0, np.pi / 4, -np.pi / 2],
                    events=ev, rtol=RTOL, atol=ATOL, method="DOP853")
    if not sol.t_events[0].size:
        return None, None
    return sol.t_events[0][0], sol.y_events[0][0][2]


def shoot(n):
    """Find r0 in (0, pi/2) with alpha = 0 when r first hits pi/2 (scan, then Brent)."""
    def g(r0):
        _, a = quarter(n, r0)
        return np.nan if a is None else np.sin(a)  # sin: robust to 2pi wraps
    grid = np.linspace(0.3, np.pi / 2 - 1e-3, 200)
    vals = [g(x) for x in grid]
    roots = []
    for x0, x1, v0, v1 in zip(grid, grid[1:], vals, vals[1:]):
        if np.isfinite(v0) and np.isfinite(v1) and v0 * v1 < 0:
            roots.append(brentq(g, x0, x1, xtol=1e-14))
    return roots


def yau(n, r0, T, z0_time=0.0):
    """Integrate profile + Yau ODE over [z0_time, z0_time + T], z=1, z'=0 at start."""
    f = full_rhs(n)
    y0 = [r0, np.pi / 4, -np.pi / 2]
    if z0_time > 0:
        pre = solve_ivp(profile_rhs(n), (0, z0_time), y0, rtol=RTOL, atol=ATOL,
                        method="DOP853")
        y0 = list(pre.y[:, -1])
    sol = solve_ivp(f, (z0_time, z0_time + T), y0 + [1.0, 0.0], rtol=RTOL, atol=ATOL,
                    method="DOP853", dense_output=True)
    ts = np.linspace(z0_time, z0_time + T, 20001)
    zs = sol.sol(ts)[3]
    zeros = int(np.sum(zs[:-1] * zs[1:] < 0))
    end = sol.y[:, -1]
    d = end[:3] - np.array(y0[:3])
    d[2] = np.angle(np.exp(1j * d[2]))  # alpha is an angle: compare mod 2pi
    closure = np.abs(d).max()
    return end[4], zeros, closure


def main():
    ns = [int(a) for a in sys.argv[1:]] or [2]
    for n in ns:
        for r0 in shoot(n):
            tq, _ = quarter(n, r0)
            T = 4 * tq
            print(f"n={n}  r0={r0:.10f}  T/4={tq:.10f}")
            for label, start in (("t0=0  ", 0.0), ("t0=T/4", tq)):
                dz, zeros, clo = yau(n, r0, T, start)
                verdict = "Yau holds" if dz > 0 else "Yau FAILS"
                print(f"  {label}: z'(t0+T) = {dz:+.6f}  zeros={zeros}  "
                      f"profile closure err={clo:.1e}  -> {verdict}")


if __name__ == "__main__":
    main()
