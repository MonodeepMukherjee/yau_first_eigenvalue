"""Denser sweep for the combined test: great spheres on the surfaces out of order, and rotations on embedded surfaces.

Great spheres: 4000 random directions plus 2000 directions just above the highest points of the surface (where a new piece
would start). Rotations: 4000 random directions in the span of the Killing fields. Records the most pieces on one side and how
many directions give more than one piece.

    python3 numerics/two_piece_sweep.py        writes results_killing/sweep.json
"""
import json
import multiprocessing as mp

import killing_two_piece as kt
import killing_yau as ky
import numpy as np
import two_piece as tp


def surface(kind, p, n):
    if kind == "out":
        return tp.closed_unordered(*p, n)
    return kt.tp.gy.build(*p, n).closed()[:2] if kind == "glued" else ky.lawson(*p, n)


def job(j):
    name, kind, p, n, mode = j
    X, T = surface(kind, p, n)
    s = ky.Surface(X, T)
    E = kt.edges(s.T)
    rng = np.random.default_rng(7)
    if mode == "sphere":
        V = kt.unit(rng.normal(size=(NS, 4)))
        top = X[np.argsort(X[:, 0] ** 2 + X[:, 1] ** 2 - X[:, 2] ** 2 - X[:, 3] ** 2)[-200:]]
        V = np.r_[V, kt.unit(top[rng.integers(len(top), size=NS // 2)] + 0.05 * rng.normal(size=(NS // 2, 4)))]
        W = (X @ v for v in V)
    else:
        span = np.linalg.svd(s.wedge, full_matrices=False)[2][:6]
        C = kt.unit(rng.normal(size=(NS, 6))) @ span
        W = (s.wedge @ c for c in C)
    counts = np.array([kt.count(E, w) for w in W if np.abs(w).max() > 1e-6])
    out = dict(name=name, mode=mode, directions=len(counts), max_pieces=int(counts.max()),
               more_than_one=int((counts > 1).sum()), lam1=LAM[name])
    print(json.dumps(out), flush=True)
    return out


LAM = {"out of order, genus 31": 0.9399, "out of order, genus 49": 1.1453, "out of order, genus 81": 1.2288,
       "glued tori, genus 9": 2.0017, "Lawson ξ(2,2)": 2.0004}
NS = 1500
JOBS = [("out of order, genus 31", "out", (3, 5), 14, "sphere"),
        ("out of order, genus 49", "out", (4, 6), 14, "sphere"),
        ("out of order, genus 81", "out", (5, 8), 14, "sphere"),
        ("glued tori, genus 9", "glued", (2, 1, 1), 16, "rotation"),
        ("Lawson ξ(2,2)", "xi", (2, 2), 24, "rotation")]

if __name__ == "__main__":
    import sys
    part = sys.argv[1:] or [j[0] for j in JOBS]
    with mp.Pool(2) as pool:
        R = pool.map(job, [j for j in JOBS if j[0] in part], chunksize=1)
    (ky.OUT / "sweep.json").write_text(json.dumps(R, indent=1, ensure_ascii=False) + "\n")
