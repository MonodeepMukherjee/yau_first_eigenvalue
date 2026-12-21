"""Parallel sweep over Lawson surfaces xi_{m,k}: spectra, symmetry sectors, Jacobi index.

Run:  python3 scripts/lawson_sweep.py [--workers 4] [--quick]
Writes results_lawson/raw/*.json (one per surface, resumable), lawson_spectrum_catalog.csv,
lawson_irrep_spectra.json, lawson_convergence.json, lawson_asymptotics.json.
"""
import os

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")

import argparse  # noqa: E402
import csv  # noqa: E402
import json  # noqa: E402
import sys  # noqa: E402
import time  # noqa: E402
from multiprocessing import Pool  # noqa: E402

import numpy as np  # noqa: E402

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lawson_spectrum as L  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(ROOT, "results_lawson")
RAW = os.path.join(OUT, "raw")
CONV = [(1, 1), (1, 2), (2, 2), (1, 4), (3, 3), (1, 8)]
CONV_N = [8, 12, 16, 24, 32, 48]


def grid():
    """Unordered pairs m <= k (xi_{m,k} and xi_{k,m} are congruent)."""
    pairs = {(0, 1), (0, 2), (0, 3)}  # great sphere calibration (genus 0)
    pairs |= {(m, k) for m in range(1, 9) for k in range(m, 9)}  # full 8 x 8 block
    pairs |= {(m, m) for m in range(9, 13)}  # diagonal to 12
    pairs |= {(1, k) for k in range(9, 31)}  # xi_{1,k} = xi_{k,1} to genus 30
    pairs |= {(2, k) for k in range(9, 21)}  # xi_{2,k} to genus 40
    pairs |= {(3, 10), (3, 11), (4, 9), (5, 9), (5, 11), (7, 9)}  # coprime extras
    return sorted(pairs, key=lambda p: (p[0] + 1) * (p[1] + 1), reverse=True)


def resolution(m, k, vt=80000):
    n = 2 * int(round(np.sqrt(vt / (4 * (m + 1) * (k + 1))) / 2))
    return int(np.clip(n, 12, 40))


def run_one(mk):
    m, k = mk
    path = os.path.join(RAW, f"xi_{m}_{k}.json")
    if os.path.exists(path):
        return mk, "cached", 0.0
    n = resolution(m, k)
    n_red = 64 if m != k else 48
    t0 = time.time()
    rec = L.analyse(m, k, n, n_red=n_red)
    with open(path, "w") as fh:
        json.dump(rec, fh, default=float)
    return mk, "ok", time.time() - t0


def run_conv(job):
    m, k, n = job
    rec = L.analyse(m, k, n, with_chars=False, with_jacobi=False)
    keys = ["m", "k", "n", "V", "area", "lambda1", "coord_eigs", "lambda1_dev",
            "lambda2_next", "H_inf", "min_angle_deg"]
    out = {x: rec[x] for x in keys}
    out["h"] = float(np.sqrt(2 * rec["area"] / rec["F"]))  # mean edge-length scale
    return out


def catalog(recs):
    cols = ["m", "k", "genus", "group_order", "n_quads", "n", "V", "F", "area", "willmore",
            "lambda1", "lambda2", "lambda3", "mult_lambda1", "lambda1_dev",
            "min_non_coordinate_eigenvalue", "min_non_coordinate_extrap", "next_irrep_dim",
            "next_sector", "gap_above_2", "morse_index", "index_2g_plus_3", "jacobi_nullity",
            "jacobi_resolution", "H_inf", "H_rms", "min_angle_deg", "mesh_residual"]
    rows = []
    for r in recs:
        ev = r["eigenvalues"]
        distinct = [ev[1]]
        for e in ev[2:]:
            if e - distinct[-1] > max(0.02, 3 * r["lambda1_dev"]):
                distinct.append(e)
        rows.append(dict(
            m=r["m"], k=r["k"], genus=r["genus"], group_order=r["group_order"],
            n_quads=r["n_quads"], n=r["n"], V=r["V"], F=r["F"], area=r["area"],
            willmore=r["willmore"], lambda1=ev[1],
            lambda2=distinct[1] if len(distinct) > 1 else float("nan"),
            lambda3=distinct[2] if len(distinct) > 2 else float("nan"),
            mult_lambda1=r["mult_lambda1"], lambda1_dev=r["lambda1_dev"],
            min_non_coordinate_eigenvalue=r["min_non_coordinate"],
            min_non_coordinate_extrap=r.get("lambda2_next_extrap", float("nan")),
            next_irrep_dim=r.get("next_irrep_dim"), next_sector=r.get("next_sector", ""),
            gap_above_2=r["gap_above_2"], morse_index=r["index"],
            index_2g_plus_3=2 * r["genus"] + 3 if r["m"] == 1 or r["k"] == 1 else "",
            jacobi_nullity=r["nullity"], jacobi_resolution=r["jacobi_resolution"],
            H_inf=r["H_inf"], H_rms=r["H_rms"], min_angle_deg=r["min_angle_deg"],
            mesh_residual=r["lambda1_dev"]))
    with open(os.path.join(OUT, "lawson_spectrum_catalog.csv"), "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=cols)
        w.writeheader()
        for row in rows:
            w.writerow({c: (f"{v:.12g}" if isinstance(v, float) else v) for c, v in row.items()})
    return rows


def irrep_json(recs):
    out = {}
    for r in recs:
        out[f"xi_{r['m']}_{r['k']}"] = dict(
            m=r["m"], k=r["k"], genus=r["genus"], group_order=r["group_order"],
            generators=["R", "S1", "S2"] + (["J"] if r["m"] == r["k"] else []),
            eigenvalues=r["eigenvalues"], coord_eigenvalues=r["coord_eigs"],
            clusters=r["clusters"], one_dim_sectors=r["sectors"], n_red=r["n_red"],
            jacobi=dict(index=r["index"], index_raw=r["index_raw"], nullity=r["nullity"],
                        killing_mu=r["killing_mu"], near_zero=r["jacobi_near_zero"],
                        resolution=r["jacobi_resolution"]))
    with open(os.path.join(OUT, "lawson_irrep_spectra.json"), "w") as fh:
        json.dump(out, fh, indent=1, default=float)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--quick", action="store_true", help="small grid for testing")
    a = ap.parse_args()
    os.makedirs(RAW, exist_ok=True)
    jobs = grid() if not a.quick else [(1, 1), (1, 2), (0, 2)]
    t0 = time.time()
    with Pool(a.workers) as pool:
        for i, (mk, st, dt) in enumerate(pool.imap_unordered(run_one, jobs), 1):
            print(f"[{i}/{len(jobs)}] xi_{mk[0]},{mk[1]} {st} {dt:.0f}s "
                  f"(elapsed {time.time() - t0:.0f}s)", flush=True)
        conv_path = os.path.join(OUT, "lawson_convergence.json")
        if not os.path.exists(conv_path) and not a.quick:
            cj = [(m, k, n) for m, k in CONV for n in CONV_N]
            conv = pool.map(run_conv, cj)
            with open(conv_path, "w") as fh:
                json.dump(conv, fh, indent=1, default=float)
    recs = []
    for m, k in jobs:
        with open(os.path.join(RAW, f"xi_{m}_{k}.json")) as fh:
            recs.append(json.load(fh))
    recs.sort(key=lambda r: (r["m"], r["k"]))
    catalog(recs)
    irrep_json(recs)
    print(f"done in {time.time() - t0:.0f}s")


if __name__ == "__main__":
    main()
