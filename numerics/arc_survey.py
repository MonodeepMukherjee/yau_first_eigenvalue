#!/usr/bin/env python3
"""Arc survey: embedded profile arcs between two sides of the orbit triangle, robustly.

A profile arc of an invariant minimal hypersurface, for m = (m0, m1, m2), meets the octant
boundary (a side r_j = 0, where an orbit collapses) orthogonally at both ends. A geodesic that
starts orthogonally on side i never crosses a side, because the term m_j ν_j / r_j repels it.
An arc is a start angle t for which the geodesic reflects exactly on the side j.

For each start angle t the function

    μ(t) = min { r_j(τ) : τ > 0.2 is a local minimum of r_j, up to tmax }

is continuous and nonnegative. Its zeros are the arcs. Unlike a sign test on the
reflection direction, μ has no sign to get wrong near a coincidence, so the search is a
local-minimum search on a grid, refined by bounded minimisation. Each arc is then checked for
embeddedness and λ₁^inv / n by finite elements with natural ends.

Writes results_arcs/arc_survey.json and prints a summary.
"""
import json
import math
import pathlib
import sys
import time
from multiprocessing import Pool

import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as sla
from scipy.optimize import minimize_scalar

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import three_factor as tf  # noqa: E402

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = ROOT / "results_arcs" / "arc_survey.json"
E = np.eye(3)
ARC_TOL = 1e-5  # μ at an arc is limited by the integrator and the start offset, about 1e-6


def side_start(i, t, eps=1e-7):
    """Start on side r_i = 0 at angle t, a distance eps inside, moving orthogonally."""
    k, l = [q for q in range(3) if q != i]
    P = np.zeros(3)
    P[k], P[l] = math.cos(t), math.sin(t)
    Q = P + eps * E[i]
    Q = Q / np.linalg.norm(Q)
    T = E[i] - (E[i] @ Q) * Q
    return np.concatenate([Q, T / np.linalg.norm(T)])


def turning(m, i, t, tmax=2.6):
    """Smallest radius at a turning point of any r_j after time 0.2, or None."""
    evs = []
    for j in range(3):
        def ev(_, y, j=j):
            return y[3 + j]

        ev.terminal = False
        ev.direction = 1
        evs.append(ev)
    sol = tf.integrate(m, side_start(i, t), tmax, evs, rtol=1e-10)
    best = None
    for j in range(3):
        for k, tau in enumerate(sol.t_events[j]):
            if tau > 0.2:
                r = float(sol.y_events[j][k][j])
                if best is None or r < best[0]:
                    best = (r, float(tau), j)
    return best


def mu(m, i, t):
    h = turning(m, i, t)
    return 1.0 if h is None else h[0]


def arcs_from_side(m, i, G=120):
    ts = np.linspace(0.0, math.pi / 2, G + 2)[1:-1]
    vals = np.array([mu(m, i, t) for t in ts])
    found = []
    for k in range(2, G - 2):
        # refine the grid points that are small and local minima within two steps; the
        # bounded search then finds the zero of μ, which need not be a grid minimum
        window = vals[k - 2:k + 3]
        if vals[k] < 0.1 and vals[k] == window.min():
            step = ts[1] - ts[0]
            res = minimize_scalar(lambda t: mu(m, i, t),
                                  bounds=(ts[k] - step, ts[k] + step),
                                  method="bounded", options={"xatol": 1e-12})
            if res.fun < ARC_TOL and all(abs(res.x - f) > 1e-7 for f in found):
                found.append(float(res.x))
    return found


def arc_fem(m, sol, L, N=800):
    """λ₁^inv of −(V U')' = λ V U on the arc [0, L], natural ends, P1 elements."""
    t = np.linspace(0.0, L, N + 1)
    G = np.array([sol.sol(tk)[:3] for tk in t])
    V = np.prod(np.clip(G, 0.0, None) ** np.asarray(m, float), axis=1)
    h = L / N
    k = np.arange(N)
    Vm = 0.5 * (V[:-1] + V[1:])
    K = sp.csr_matrix((np.concatenate([Vm / h, Vm / h, -Vm / h, -Vm / h]),
                       (np.concatenate([k, k + 1, k, k + 1]),
                        np.concatenate([k, k + 1, k + 1, k]))), shape=(N + 1, N + 1))
    Mdiag = np.zeros(N + 1)
    np.add.at(Mdiag, k, V[:-1] * h / 2)
    np.add.at(Mdiag, k + 1, V[1:] * h / 2)
    M = sp.diags(Mdiag + 1e-300).tocsc()
    ev = np.sort(sla.eigsh(K + 1e-12 * sp.identity(N + 1), k=2, M=M, sigma=-1.0,
                           return_eigenvectors=False))
    return float(ev[1])


def embedded_separation(sol, L, N=2000):
    tt = np.linspace(0.0, L, N)
    P = np.array([sol.sol(t)[:3] for t in tt])
    d = np.abs(tt[:, None] - tt[None, :])
    D = np.linalg.norm(P[:, None, :] - P[None, :, :], axis=2)
    return float(D[d > 0.15 * L].min())


def survey(m):
    m = tuple(m)
    n = 1 + sum(m)
    arcs, seen = [], []
    for i in range(3):
        for t in arcs_from_side(m, i):
            best = turning(m, i, t)
            if best is None or best[0] > 1e-5:
                continue
            r, tau, j = best
            sol = tf.integrate(m, side_start(i, t), tau * (1 + 1e-9), None, rtol=1e-11)
            start = side_start(i, t)[:3]
            end = sol.sol(tau)[:3]
            key = tuple(sorted([tuple(np.round(start, 4)), tuple(np.round(end, 4))]))
            if key in seen:
                continue
            seen.append(key)
            sep = embedded_separation(sol, tau)
            emb = bool(sep > 1e-3)
            lam = arc_fem(m, sol, tau) if emb else None
            arcs.append({"from_side": i + 1, "to_side": j + 1, "t_start": t, "length": tau,
                         "reflection_radius": r, "embedded": emb, "min_separation": sep,
                         "lam1_inv": lam, "ratio": lam / n if lam is not None else None})
    emb = [a for a in arcs if a["embedded"]]
    return {"m": list(m), "n": n, "arcs": arcs, "embedded": len(emb),
            "min_ratio": min((a["ratio"] for a in emb), default=None)}


def main():
    t0 = time.time()
    ms = [(1, 1, 1), (1, 1, 2), (1, 2, 3), (2, 2, 2)]
    with Pool(4) as pool:
        out = pool.map(survey, ms)
    seconds = round(time.time() - t0, 1)
    OUT.parent.mkdir(exist_ok=True)
    OUT.write_text(json.dumps({"surveys": out, "seconds": seconds}, indent=2))
    for s in out:
        print(f"m={tuple(s['m'])} n={s['n']} arcs={len(s['arcs'])} embedded={s['embedded']} "
              f"min lam1/n={s['min_ratio']}")
    print(f"wrote {OUT} in {seconds} s")


if __name__ == "__main__":
    main()
