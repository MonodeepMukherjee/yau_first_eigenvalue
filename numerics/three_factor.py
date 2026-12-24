#!/usr/bin/env python3
"""Three-factor attack: O(k)×O(k)×O(k)-invariant minimal hypersurfaces in spheres.

A hypersurface Σⁿ ⊂ S^(n+1) ⊂ ℝ^(k₀) × ℝ^(k₁) × ℝ^(k₂), with n = 1 + m₀ + m₁ + m₂ and mᵢ = kᵢ − 1,
invariant under O(k₀) × O(k₁) × O(k₂), is given by a unit-speed profile curve γ = (r₀, r₁, r₂) in
the octant of S², with orbit volume V = ∏ rᵢ^mᵢ. The minimal surface equation is

    γ' = T,    T' = −γ + κ ν,    κ = Σ mⱼ νⱼ / rⱼ,    ν = γ × T.

The invariant eigenfunctions solve −(V U')' = λ V U, and for a closed curve they are periodic.
If no invariant eigenvalue lies in (0, n), then λ₁ = n, since the coordinates are non-invariant
eigenfunctions with eigenvalue n.

For m = (p, p, p) this script does the following.

1. Finds the closed curves with full S₃ symmetry. Such a curve leaves the wall r₀ = r₁
   orthogonally, and its first hit of another wall, after length L/6, is orthogonal too. That
   leaves one shooting parameter, so the search is a root search in one variable.
2. Checks the mirror conditions of `ClosedProfile.isLeast_dim_of_permutations` in Lean: the
   exchange of radii 0 ↔ 1 reverses the curve about s = 0, and the exchange 0 ↔ 2 reverses it
   about s = L/3. Also checks closure, and that points far apart along the curve stay apart
   (embeddedness).
3. Computes λ₁^inv / n for the periodic problem by piecewise-linear finite elements.

Not done here: a search over all closed or boundary-to-boundary embedded profile curves. A shooting
search from the sides of the octant needs a reflection test that was not robust enough, so no such
survey is reported.

Writes results_three/three_factor.json and prints a summary. Takes about ten seconds.
"""
import json
import math
import pathlib
import time

import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as sla
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = ROOT / "results_three" / "three_factor.json"
E = np.eye(3)
PAIRS = [(0, 1), (0, 2), (1, 2)]


def rhs(m):
    m = np.asarray(m, float)

    def f(_, y):
        g, T = y[:3], y[3:]
        nu = np.cross(g, T)
        kappa = np.sum(m * nu / g)
        return np.concatenate([T, -g + kappa * nu])

    return f


def integrate(m, y0, t_end, events=None, rtol=1e-12):
    return solve_ivp(rhs(m), (0.0, t_end), y0, method="DOP853", rtol=rtol,
                     atol=min(rtol * 10, 1e-10), events=events, dense_output=True)


def swap_coords(v, i, j):
    """Coordinates of the transposition (i j) applied to v: (σv)_k = v_{σ(k)}."""
    w = np.array(v, float)
    w[i], w[j] = v[j], v[i]
    return w


def wall_normal(m, i, j):
    """Normal a of the wall {√m_j r_i = √m_i r_j}, a great circle a · γ = 0."""
    a = np.zeros(3)
    a[i] = math.sqrt(m[j])
    a[j] = -math.sqrt(m[i])
    return a


def hit_wall(m, y0, t_max, walls):
    """First hit of the walls in `walls`, with the orthogonality residual there.

    The residual is T · (γ × a). It vanishes exactly when the curve meets the wall orthogonally.
    """
    events = []
    for (i, j) in walls:
        a = wall_normal(m, i, j)

        def ev(_, y, a=a):
            return a @ y[:3]

        ev.terminal = True
        ev.direction = 0
        events.append(ev)
    sol = integrate(m, y0, t_max, events)
    hits = [(sol.t_events[k][0], k) for k in range(len(walls)) if len(sol.t_events[k])]
    if not hits:
        return None
    t_hit, k = min(hits)
    y = sol.y_events[k][0]
    a = wall_normal(m, *walls[k])
    residual = float(y[3:] @ np.cross(y[:3], a))
    return {"t": float(t_hit), "wall": list(walls[k]), "residual": residual}


def s3_start(x):
    """Start on the wall r₀ = r₁ at angle x, with the orthogonal tangent (1, −1, 0)/√2."""
    w = np.array([1.0, 1.0, 0.0]) / math.sqrt(2)
    P = math.cos(x) * w + math.sin(x) * E[2]
    T = np.array([1.0, -1.0, 0.0]) / math.sqrt(2)
    return np.concatenate([P, T])


def s3_hit(p, x):
    """First hit of the walls r₀ = r₂ or r₁ = r₂ from the start at x."""
    return hit_wall((p, p, p), s3_start(x), 6.0, [(0, 2), (1, 2)])


def find_s3_roots(p, grid=80):
    """Angles x in (0, π/2) at which the first hit of another wall is orthogonal."""
    xs = np.linspace(0.02, math.pi / 2 - 0.02, grid)
    vals = [s3_hit(p, x) for x in xs]
    roots = []
    for k in range(grid - 1):
        a, b = vals[k], vals[k + 1]
        if a is None or b is None or a["wall"] != b["wall"]:
            continue
        if a["residual"] * b["residual"] < 0:
            wall = a["wall"]

            def f(x, wall=wall):
                h = s3_hit(p, x)
                if h is None or h["wall"] != wall:
                    return float("nan")
                return h["residual"]

            x_star = brentq(f, xs[k], xs[k + 1], xtol=1e-14)
            h = s3_hit(p, x_star)
            roots.append({"x": float(x_star), "first_wall": h["wall"], "t_first_hit": h["t"],
                          "residual": h["residual"]})
    return roots


def check_s3(p, x, t_first):
    """Mirror conditions, closure, wall crossings and embeddedness of the closed curve."""
    m = (p, p, p)
    L = 6.0 * t_first
    sol = integrate(m, s3_start(x), L)
    g = lambda t: sol.sol(t)[:3]
    tang = lambda t: sol.sol(t)[3:]
    s01 = np.linspace(0.0, L / 2, 801)
    r01 = max(np.linalg.norm(g(L - s) - swap_coords(g(s), 0, 1)) for s in s01)
    s02 = np.linspace(0.0, L / 3, 801)
    r02 = max(np.linalg.norm(g(L / 3 - s) - swap_coords(g(L / 3 + s), 0, 2)) for s in s02)
    closure = float(np.linalg.norm(g(L) - g(0.0)) + np.linalg.norm(tang(L) - tang(0.0)))
    ts = np.linspace(0.0, L, 6001)[1:-1]  # interior points, so that no exact zero is sampled
    crossings = {}
    for (i, j) in PAIRS:
        a = wall_normal(m, i, j)
        v = np.array([a @ g(t) for t in ts])
        idx = np.where(np.sign(v[:-1]) != np.sign(v[1:]))[0]
        crossings[f"{i + 1}{j + 1}"] = sorted(round(float(ts[k] / L), 4) for k in idx)
    N = 3000
    tt = np.linspace(0.0, L, N, endpoint=False)
    P = np.array([g(t) for t in tt])
    d = np.abs(tt[:, None] - tt[None, :])
    d = np.minimum(d, L - d)
    far = d > 0.15 * L
    D = np.linalg.norm(P[:, None, :] - P[None, :, :], axis=2)
    mid = g(L / 2)
    x_mid = math.atan2(mid[2], (mid[0] + mid[1]) / math.sqrt(2))
    return {"L": L, "mirror01_residual": float(r01), "mirror02_residual": float(r02),
            "closure": closure, "wall_crossings_over_L": crossings,
            "min_separation_far_pairs": float(D[far].min()), "angle_at_half_period": x_mid}


def fem_periodic(m, sol, L, N):
    """λ₁^inv of the periodic problem −(V U')' = λ V U on the closed curve, P1 elements."""
    t = np.arange(N) * (L / N)
    G = np.array([sol.sol(tk)[:3] for tk in t])
    V = np.prod(G ** np.asarray(m, float), axis=1)
    h = L / N
    i = np.arange(N)
    j = (i + 1) % N
    Vm = 0.5 * (V + V[j])
    K = sp.csr_matrix((np.concatenate([Vm / h, Vm / h, -Vm / h, -Vm / h]),
                       (np.concatenate([i, j, i, j]), np.concatenate([i, j, j, i]))), shape=(N, N))
    M = sp.diags(np.bincount(i, V * h / 2, N) + np.bincount(j, V * h / 2, N)).tocsc()
    ev = np.sort(sla.eigsh(K, k=3, M=M, sigma=-1.0, return_eigenvectors=False))
    return float(ev[1])


def s3_block(p):
    n = 3 * p + 1
    out = {"p": p, "n": n, "roots": []}
    for r in find_s3_roots(p):
        chk = check_s3(p, r["x"], r["t_first_hit"])
        sol = integrate((p, p, p), s3_start(r["x"]), chk["L"])
        lam = {N: fem_periodic((p, p, p), sol, chk["L"], N) for N in (720, 1440)}
        out["roots"].append({**r, **chk, "lam1_inv_N720": lam[720], "lam1_inv_N1440": lam[1440],
                             "ratio_N1440": lam[1440] / n,
                             "lean_mirrors_hold": bool(max(chk["mirror01_residual"],
                                                           chk["mirror02_residual"]) < 1e-6)})
    return out


def main():
    t0 = time.time()
    blocks = [s3_block(p) for p in (1, 2, 3, 4)]
    seconds = round(time.time() - t0, 1)
    OUT.parent.mkdir(exist_ok=True)
    OUT.write_text(json.dumps({"s3_closed_curves": blocks, "seconds": seconds}, indent=2))
    for block in blocks:
        for r in block["roots"]:
            wall = "".join(str(q + 1) for q in r["first_wall"])
            print(f"p={block['p']} n={block['n']} first wall {wall} x={r['x']:.6f} "
                  f"L={r['L']:.6f} mirror01={r['mirror01_residual']:.1e} "
                  f"mirror02={r['mirror02_residual']:.1e} closure={r['closure']:.1e} "
                  f"min_sep={r['min_separation_far_pairs']:.3f} lam1/n={r['ratio_N1440']:.5f} "
                  f"lean_hyp={r['lean_mirrors_hold']}")
    print(f"wrote {OUT} in {seconds} s")


if __name__ == "__main__":
    main()
