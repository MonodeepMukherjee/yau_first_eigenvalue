"""Smallest T/W on both sides together, for doubled great spheres with more necks (m even, genus m + 1).

    python3 numerics/doubled_both.py     writes results_hessian/doubled_both.json
"""
import json
import multiprocessing as mp
import time

import doubled_sphere as ds
import hessian_resonance as hr
import thickness_bound as tb


def job(m):
    t0 = time.time()
    X, T, base, perms = ds.closed(m, 8)[:4] if False else (None,) * 4
    X, T, base, perms = ds.closed(m, 8)
    r = tb.sides(X, T, base, perms, 60)
    out = dict(m=m, genus=m + 1, V=r["V"], both=r["both"], one=[s["kappa"] for s in r["sides"]],
               lam=r["lam"][:6], seconds=round(time.time() - t0, 1))
    print(out, flush=True)
    return out


if __name__ == "__main__":
    with mp.Pool(4) as pool:
        R = pool.map(job, [4, 6, 8, 10, 12, 14, 16], chunksize=1)
    (hr.OUT / "doubled_both.json").write_text(json.dumps(R, indent=1, default=float) + "\n")
