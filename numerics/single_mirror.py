#!/usr/bin/env python3
"""Single-mirror attack: closed embedded curves with one exchange symmetry only.

Let m = (p, p, q). A closed profile curve that leaves the wall r0 = r1 orthogonally, and returns to
that wall orthogonally at time T, is symmetric about both points, so it has period L = 2T. This is
the only symmetry it is assumed to have: no mirror of type 0 ↔ 2 or 1 ↔ 2 is imposed.

The mirror lemma of the Lean file (`IsEigenfunction.even_of_mirror`) gives evenness of invariant
eigenfunctions below n about one mirror, but the Lean period argument needs a second mirror.
This script searches for such curves for several (p, p, q), checks closure, embeddedness and the
mirror, and computes λ₁^inv / n by the periodic finite-element method of three_factor.py.

Writes results_single/single_mirror.json and prints a summary. Takes about a minute.
"""
import json
import math
import pathlib
import sys
import time

import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import three_factor as tf  # noqa: E402

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = ROOT / "results_single" / "single_mirror.json"


def start(x):
    """Start on r0 = r1 at angle x, orthogonal to the wall (the same as in three_factor)."""
    return tf.s3_start(x)


def return_to_wall(m, x, t_max=6.0):
    """First return to the wall r0 = r1 after leaving it; the event is entered from h > 0."""
    a = tf.wall_normal(m, 0, 1)

    def ev(_, y):
        return a @ y[:3]

    ev.terminal = True
    ev.direction = -1
    sol = tf.integrate(m, start(x), t_max, [ev], rtol=1e-12)
    if not len(sol.t_events[0]):
        return None
    t, y = sol.t_events[0][0], sol.y_events[0][0]
    residual = float(y[3:] @ np.cross(y[:3], a))
    return {"T": float(t), "residual": residual}


def closed_roots(m, grid=60):
    xs = np.linspace(0.02, math.pi / 2 - 0.02, grid)
    vals = [return_to_wall(m, x) for x in xs]
    roots = []
    for k in range(grid - 1):
        a, b = vals[k], vals[k + 1]
        if a is None or b is None or a["residual"] * b["residual"] >= 0:
            continue

        lo, hi, s_lo = xs[k], xs[k + 1], a["residual"]
        for _ in range(60):  # bisection; stops if the return to the wall disappears
            mid = 0.5 * (lo + hi)
            h = return_to_wall(m, mid)
            if h is None:
                break
            if h["residual"] * s_lo > 0:
                lo, s_lo = mid, h["residual"]
            else:
                hi = mid
            if hi - lo < 1e-12:
                break
        h = return_to_wall(m, 0.5 * (lo + hi))
        if h is not None and abs(h["residual"]) < 1e-7:
            roots.append({"x": float(0.5 * (lo + hi)), "T": h["T"], "residual": h["residual"]})
    return roots


def check(m, x, T):
    L = 2.0 * T
    sol = tf.integrate(m, start(x), L)
    g = lambda t: sol.sol(t)[:3]
    tang = lambda t: sol.sol(t)[3:]
    s = np.linspace(0.0, L / 2, 801)
    r01 = max(np.linalg.norm(g(L - u) - tf.swap_coords(g(u), 0, 1)) for u in s)
    closure = float(np.linalg.norm(g(L) - g(0.0)) + np.linalg.norm(tang(L) - tang(0.0)))
    N = 3000
    tt = np.linspace(0.0, L, N, endpoint=False)
    P = np.array([g(t) for t in tt])
    d = np.abs(tt[:, None] - tt[None, :])
    d = np.minimum(d, L - d)
    D = np.linalg.norm(P[:, None, :] - P[None, :, :], axis=2)
    sep = float(D[d > 0.15 * L].min())
    crossings = {}
    ts = np.linspace(0.0, L, 6001)[1:-1]
    for (i, j) in tf.PAIRS:
        a = tf.wall_normal(m, i, j)
        v = np.array([a @ g(t) for t in ts])
        crossings[f"{i + 1}{j + 1}"] = int(np.sum(np.sign(v[:-1]) != np.sign(v[1:])))
    return {"L": L, "mirror01_residual": float(r01), "closure": closure,
            "min_separation_far_pairs": sep, "wall_crossing_counts": crossings, "sol": sol}


def analyse(m):
    n = 1 + sum(m)
    out = []
    for r in closed_roots(m):
        c = check(m, r["x"], r["T"])
        sol = c.pop("sol")
        lam = tf.fem_periodic(m, sol, c["L"], 1440)
        out.append({"x": r["x"], "root_residual": r["residual"], **c,
                    "lam1_inv": lam, "ratio": lam / n,
                    "embedded": bool(c["min_separation_far_pairs"] > 1e-3)})
    return {"m": list(m), "n": n, "curves": out}


def main():
    t0 = time.time()
    ms = [(1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 1, 4), (1, 1, 6), (2, 2, 1), (2, 2, 3),
          (2, 2, 4), (3, 3, 1), (1, 1, 10)]
    results = [analyse(m) for m in ms]
    seconds = round(time.time() - t0, 1)
    OUT.parent.mkdir(exist_ok=True)
    OUT.write_text(json.dumps({"results": results, "seconds": seconds}, indent=2))
    for block in results:
        for c in block["curves"]:
            print(f"m={tuple(block['m'])} n={block['n']} x={c['x']:.6f} L={c['L']:.5f} "
                  f"mirror={c['mirror01_residual']:.1e} closure={c['closure']:.1e} "
                  f"sep={c['min_separation_far_pairs']:.3f} embedded={c['embedded']} "
                  f"walls={c['wall_crossing_counts']} lam1/n={c['ratio']:.4f}")
    print(f"wrote {OUT} in {seconds} s")


if __name__ == "__main__":
    main()
