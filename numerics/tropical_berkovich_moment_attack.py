#!/usr/bin/env python3
"""Tropical / Berkovich skeleton and moment-polytope spectral sweep (M1-safe).

Part 1  Quantum (cable) graphs modelling Berkovich skeleta of degenerating minimal surfaces.
        * exact Kirchhoff secular equation (vertex matrix A(k), inertia-count bisection)
        * P1 FEM cable refinement (up to 40k nodes, sparse shift-invert Lanczos)
        * K_{2,m+1} (genus m) and trivalent skeleta (theta, K4, prism C_k x K2), g = 1..50
        * edge-length asymmetry basin and single-neck dumbbell (Cheeger collapse) phase map
Part 2  Moment polytope / Duistermaat-Heckman sweep for the T-equivariant product family
        S^k(sqrt c) x S^{n-k}(sqrt(1-c)) in S^{n+1}, n = 3..8, 201 slices of c per (n, k):
        * Monte Carlo DH pushforward vs exact moments, polytope barycenter / first moment
        * lattice shells <Q m, m> enumerated over |m|_1 <= 4
        * zonal Sturm-Liouville FEM (N = 15000) for each sphere factor, every slice

Honesty notes: the skeleton eigenvalue depends on the edge-length normalisation; we fix
ell* = pi / (2 sqrt 2) so that lambda_1(K_{2,m+1}) = 2. Off the minimal slice c = k/n the
product hypersurfaces are not minimal, which is why lambda_1 < n there. Nothing here proves
Yau's conjecture.
"""
from __future__ import annotations

import gc
import json
import math
import os
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
           "VECLIB_MAXIMUM_THREADS"):
    os.environ.setdefault(_v, "1")

import numpy as np  # noqa: E402
import scipy.sparse as sp  # noqa: E402
from scipy.sparse.linalg import eigsh  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
BENCH = ROOT / "benchmarks" / "tropical_berkovich_results.jsonl"
TASKS = ROOT / "benchmarks" / "tropical_aide2_tasks.json"
SUMMARY = ROOT / "results" / "tropical_berkovich_moment_summary.md"
PLOTDATA = ROOT / "results" / "tropical_berkovich_plotdata.json"
ELL_STAR = math.pi / (2 * math.sqrt(2))  # scale lock: lambda_1(K_{2,m+1}) = 2
MAX_WORKERS = 3

# --------------------------------------------------------------------------- graphs


def kbip_edges(m, ell=ELL_STAR, eps=0.0, seed=0, weight=1.0):
    """Subdivided theta graph K_{2,m+1}: hubs 0,1; mid vertices 2..m+2. Genus m."""
    rng = np.random.default_rng(seed)
    edges = []
    for j in range(m + 1):
        mid = 2 + j
        for hub in (0, 1):
            L = ell * (1 + eps * rng.uniform(-1, 1))
            edges.append((hub, mid, L, weight))
    return m + 3, edges


def trivalent_edges(g, ell=ELL_STAR):
    """Equilateral trivalent skeleton of genus g: theta (2), K4 (3), prism C_{g-1} x K2."""
    if g == 2:
        return 2, [(0, 1, ell, 1.0)] * 3
    if g == 3:
        return 4, [(a, b, ell, 1.0) for a in range(4) for b in range(a + 1, 4)]
    k = g - 1
    e = []
    for i in range(k):
        e += [(i, (i + 1) % k, ell, 1.0), (k + i, k + (i + 1) % k, ell, 1.0),
              (i, k + i, ell, 1.0)]
    return 2 * k, e


def dumbbell_edges(w_neck, eps, seed=0, m=3):
    """Two K_{2,m+1} blobs joined by a single neck edge of weight w (never balanced)."""
    nA, eA = kbip_edges(m, eps=eps, seed=seed)
    _, eB = kbip_edges(m, eps=eps, seed=seed + 1000)
    eB = [(u + nA, v + nA, L, w) for (u, v, L, w) in eB]
    neck = (1, nA, ELL_STAR, w_neck)
    return 2 * nA, eA + eB + [neck]


def von_below_lambda1(nV, edges):
    """Exact lambda_1 of an equilateral graph from the normalised adjacency spectrum."""
    ell = edges[0][2]
    A = np.zeros((nV, nV))
    for u, v, _, w in edges:
        A[u, v] += w
        A[v, u] += w
    d = A.sum(1)
    N = A / np.sqrt(np.outer(d, d))
    mu = np.sort(1 - np.linalg.eigvalsh(N))
    mu1 = mu[mu > 1e-10][0]
    lam = math.acos(max(-1.0, 1 - mu1)) ** 2 / ell ** 2
    return min(lam, (math.pi / ell) ** 2)


# ---------------------------------------------------------------- exact secular equation


def secular_matrix(k, nV, edges):
    A = np.zeros((nV, nV))
    for u, v, L, w in edges:
        s, c = math.sin(k * L), math.cos(k * L)
        A[u, u] -= w * c / s
        A[v, v] -= w * c / s
        A[u, v] += w / s
        A[v, u] += w / s
    return A


def n_pos(k, nV, edges):
    return int((np.linalg.eigvalsh(secular_matrix(k, nV, edges)) > 0).sum())


def secular_lambda1(nV, edges, ngrid=500):
    """First nonzero Kirchhoff eigenvalue in (0, (pi/ell_max)^2) by inertia bisection."""
    kmax = math.pi / max(e[2] for e in edges) * (1 - 1e-9)
    ks = np.linspace(kmax * 1e-4, kmax, ngrid)
    base = n_pos(ks[0], nV, edges)
    prev = ks[0]
    for k in ks[1:]:
        if n_pos(k, nV, edges) != base:
            lo, hi = prev, k
            for _ in range(70):
                mid = 0.5 * (lo + hi)
                if n_pos(mid, nV, edges) == base:
                    lo = mid
                else:
                    hi = mid
            mult = abs(n_pos(hi * (1 + 1e-9), nV, edges) - base)
            return hi * hi, mult
        prev = k
    return kmax * kmax, None


# --------------------------------------------------------------------- P1 cable FEM


def fem_lambda(nV, edges, n_nodes, nev=4):
    total = sum(e[2] for e in edges)
    h = total / n_nodes
    rows, cols, kv, mv = [], [], [], []
    nxt = nV
    for u, v, L, w in edges:
        ne = max(2, int(math.ceil(L / h)))
        he = L / ne
        inner = np.arange(nxt, nxt + ne - 1)
        nxt += ne - 1
        nodes = np.concatenate(([u], inner, [v]))
        a, b = nodes[:-1], nodes[1:]
        ks, ms = w / he, w * he / 6
        rows += [a, b, a, b]
        cols += [a, b, b, a]
        kv += [np.full(ne, ks), np.full(ne, ks), np.full(ne, -ks), np.full(ne, -ks)]
        mv += [np.full(ne, 2 * ms), np.full(ne, 2 * ms), np.full(ne, ms), np.full(ne, ms)]
    r, c = np.concatenate(rows), np.concatenate(cols)
    K = sp.csc_matrix((np.concatenate(kv), (r, c)), shape=(nxt, nxt))
    M = sp.csc_matrix((np.concatenate(mv), (r, c)), shape=(nxt, nxt))
    vals = eigsh(K, k=nev, M=M, sigma=-0.05, which="LM", tol=1e-10,
                 return_eigenvectors=False)
    vals = np.sort(vals)
    del K, M
    return vals, nxt


# --------------------------------------------------------------- part 1 work units


def job_genus(g):
    t0 = time.time()
    out = []
    nV, e = kbip_edges(g)
    exact = von_below_lambda1(nV, e)
    sec, mult = secular_lambda1(nV, e)
    vals, nn = fem_lambda(nV, e, 40000)
    out.append(dict(part="skeleton", family="K2m1", genus=g, lambda1_exact=exact,
                    lambda1_secular=sec, multiplicity=mult, lambda1_fem40k=float(vals[1]),
                    fem_nodes=nn, rel_err_fem=abs(vals[1] - exact) / exact))
    if g >= 2:
        nV, e = trivalent_edges(g)
        exact = von_below_lambda1(nV, e)
        sec, mult = secular_lambda1(nV, e)
        out.append(dict(part="skeleton", family="trivalent", genus=g, lambda1_exact=exact,
                        lambda1_secular=sec, multiplicity=mult))
    for eps in (0.01, 0.02, 0.05, 0.1, 0.2, 0.3):
        lams = [secular_lambda1(*kbip_edges(g, eps=eps, seed=s))[0] for s in range(8)]
        out.append(dict(part="asymmetry", family="K2m1", genus=g, eps=eps,
                        lambda1_mean=float(np.mean(lams)), lambda1_min=float(np.min(lams)),
                        lambda1_max=float(np.max(lams)),
                        dev_mean=float(np.mean(np.abs(np.array(lams) - 2)))))
    for r in out:
        r["seconds"] = round(time.time() - t0, 3)
    gc.collect()
    return out


def job_refine(g):
    nV, e = kbip_edges(g)
    exact = von_below_lambda1(nV, e)
    res = []
    for N in (2500, 5000, 10000, 20000, 40000):
        vals, nn = fem_lambda(nV, e, N)
        res.append(dict(part="fem_refine", genus=g, nodes=nn, lambda1=float(vals[1]),
                        abs_err=abs(float(vals[1]) - exact)))
    gc.collect()
    return res


def job_dumbbell(eps):
    res = []
    for w in np.logspace(-3, 0, 25):
        lam, _ = secular_lambda1(*dumbbell_edges(float(w), eps))
        res.append(dict(part="dumbbell", eps=eps, w_neck=float(w), lambda1=lam))
    bal = [secular_lambda1(*kbip_edges(7, eps=eps, seed=s))[0] for s in range(4)]
    res.append(dict(part="balanced_ref", eps=eps, genus=7, lambda1=float(np.mean(bal))))
    return res


def job_degeneration():
    res = []
    for t in np.logspace(-4, -0.5, 15):
        lams = [secular_lambda1(*kbip_edges(10, eps=float(t), seed=s))[0] for s in range(6)]
        res.append(dict(part="degeneration", proxy="skeleton_asymmetry", t=float(t),
                        dev=float(np.mean(np.abs(np.array(lams) - 2)))))
    return res


# --------------------------------------------------------- part 2: moment polytope / DH


def zonal_sl_lambda1(m, r2, N=15000):
    """First nonzero eigenvalue of the zonal Laplacian on S^m of squared radius r2."""
    phi = np.linspace(0, math.pi, N)
    h = phi[1] - phi[0]
    mid = 0.5 * (phi[:-1] + phi[1:])
    wt = np.sin(mid) ** (m - 1) if m > 1 else np.ones_like(mid)
    i = np.arange(N - 1)
    kd = np.zeros(N)
    md = np.zeros(N)
    np.add.at(kd, i, wt / h)
    np.add.at(kd, i + 1, wt / h)
    np.add.at(md, i, wt * h / 3)
    np.add.at(md, i + 1, wt * h / 3)
    K = sp.diags([kd, -wt / h, -wt / h], [0, 1, -1], format="csc")
    M = sp.diags([md, wt * h / 6, wt * h / 6], [0, 1, -1], format="csc")
    vals = np.sort(eigsh(K, k=3, M=M, sigma=-0.05, which="LM", tol=1e-10,
                         return_eigenvectors=False))
    return float(vals[1]) / r2


def rank(k):
    return (k + 1) // 2


def invariant_min(k, c):
    """Least nonconstant weight-zero eigenvalue on S^k(sqrt c)."""
    return k / c if k % 2 == 0 else 2 * (k + 1) / c


def lattice_min_shell(n, k, c, dmax=4):
    """min_{m != 0} <Q m, m> over weights with |m|_1 <= dmax (minimal carrying degree)."""
    best = math.inf
    shells = []
    for d1 in range(dmax + 1):
        for d2 in range(dmax + 1 - d1):
            if d1 == d2 == 0:
                continue
            val = d1 * (d1 + k - 1) / c + d2 * (d2 + n - k - 1) / (1 - c)
            shells.append(val)
            best = min(best, val)
    return best, shells


def dh_moments(k, nsamp=400_000, seed=0):
    """Monte Carlo DH pushforward y_1 = x_1^2 + x_2^2 on the unit S^k vs exact moments."""
    rng = np.random.default_rng(seed)
    x = rng.standard_normal((nsamp, k + 1))
    x /= np.linalg.norm(x, axis=1, keepdims=True)
    y = x[:, 0] ** 2 + (x[:, 1] ** 2 if k >= 1 else 0)
    d = k + 1
    ex1, ex2 = 2 / d, 8 / (d * (d + 2))
    mc1, mc2 = float(y.mean()), float((y ** 2).mean())
    moment_at_bary = float(np.mean(y - ex1))
    moment_off = float(np.mean(y - 1.2 * ex1))
    del x, y
    return dict(mc_mean=mc1, exact_mean=ex1, mc_second=mc2, exact_second=ex2,
                first_moment_at_barycenter=moment_at_bary, first_moment_off=moment_off,
                torus_rank=rank(k))


def job_polytope(nk):
    n, k = nk
    t0 = time.time()
    cs = np.unique(np.concatenate((np.linspace(0.02, 0.98, 201), [k / n])))
    sl1 = zonal_sl_lambda1(k, 1.0)
    sl2 = zonal_sl_lambda1(n - k, 1.0)
    rows = []
    max_sl_err = 0.0
    for c in cs:
        a = zonal_sl_lambda1(k, c)
        b = zonal_sl_lambda1(n - k, 1 - c)
        lam_sl = min(a, b)
        shell, _ = lattice_min_shell(n, k, c)
        inv = min(invariant_min(k, c), invariant_min(n - k, 1 - c))
        lam_lat = min(shell, inv)
        exact = min(k / c, (n - k) / (1 - c))
        max_sl_err = max(max_sl_err, abs(lam_sl - exact) / exact)
        rows.append(dict(c=float(c), lambda1_sl=lam_sl, lambda1_lattice=lam_lat,
                         lambda1_exact=exact))
    bal = k / n
    _, shells_bal = lattice_min_shell(n, k, bal)
    dh = [dh_moments(k, seed=n * 10 + k), dh_moments(n - k, seed=n * 10 + k + 5)]
    gc.collect()
    return dict(part="moment_polytope", n=n, k=k, slices=len(cs), balance_c=bal,
                lambda1_at_balance=min(k / bal, (n - k) / (1 - bal)),
                min_nonzero_shell_at_balance=min(shells_bal),
                all_shells_ge_n_at_balance=bool(min(shells_bal) >= n - 1e-9),
                max_offbalance_lambda1=max(r["lambda1_exact"] for r in rows
                                           if abs(r["c"] - bal) > 1e-6),
                sl_unit_sphere=[sl1, sl2], sl_unit_exact=[k, n - k],
                max_rel_err_sl=max_sl_err, dh=dh, curve=rows,
                seconds=round(time.time() - t0, 2))


# ------------------------------------------------------------------------------ main


def load_lawson():
    best = {}
    for name in ("yau_lawson_lambda1.jsonl", "yau_lawson_m1_sweep.jsonl"):
        p = ROOT / "benchmarks" / name
        if not p.exists():
            continue
        for line in p.open():
            try:
                d = json.loads(line)
            except json.JSONDecodeError:
                continue
            if d.get("k") != 1 or len(d.get("lambda", [])) < 2:
                continue
            g = d["genus_expected"]
            if g not in best or d["vertices"] > best[g]["vertices"]:
                best[g] = dict(genus=g, vertices=d["vertices"], lambda1=d["lambda"][1])
    return [best[g] for g in sorted(best)]


def main():
    t0 = time.time()
    rows = []
    with ProcessPoolExecutor(max_workers=MAX_WORKERS) as ex:
        for out in ex.map(job_genus, range(1, 51)):
            rows += out
        for out in ex.map(job_refine, (1, 5, 10, 25, 50)):
            rows += out
        for out in ex.map(job_dumbbell, np.round(np.linspace(0, 0.4, 21), 3).tolist()):
            rows += out
        rows += job_degeneration()
        pairs = [(n, k) for n in range(3, 9) for k in range(1, n)]
        poly = list(ex.map(job_polytope, pairs))
    gc.collect()

    # off-balance degeneration proxy: c = k/n + t for the Clifford product (n, k) = (4, 2)
    for t in np.logspace(-4, -0.7, 15):
        c = 0.5 + t
        rows.append(dict(part="degeneration", proxy="clifford_offbalance_n4", t=float(t),
                         dev=abs(min(2 / c, 2 / (1 - c)) - 4)))

    lawson = load_lawson()
    with BENCH.open("w") as f:
        for r in rows:
            f.write(json.dumps(r) + "\n")
        for p in poly:
            q = {k: v for k, v in p.items() if k != "curve"}
            f.write(json.dumps(q) + "\n")
        for r in lawson:
            f.write(json.dumps(dict(part="lawson_mesh_reference", **r)) + "\n")
    PLOTDATA.write_text(json.dumps(dict(rows=rows, poly=poly, lawson=lawson)))
    write_tasks()
    write_summary(rows, poly, lawson, time.time() - t0)
    print(f"done in {time.time() - t0:.1f}s; {len(rows)} rows, {len(poly)} polytope sweeps")


def write_tasks():
    mod_g = "Tropical.BerkovichMetricGraph"
    mod_p = "Tropical.MomentPolytopeSpectrum"
    tasks = [
        (mod_g, "Prove the von Below transfer for equilateral graphs (replace the "
                "quantumEigenvalue definition by a theorem about Kirchhoff eigenfunctions)",
         "open"),
        (mod_g, "Two-edge cut weight bound: balancing implies each crossing weight is at "
                "most the sum of the others in the cut", "open"),
        (mod_g, "Rayleigh upper bound lambda_1 <= (a-b)^2 cutWeight / mass from "
                "two_level_energy under a min-max structure field", "open"),
        (mod_g, "Show the prism skeleton C_k x K_2 has lambda_1 -> 0 (no uniform tropical "
                "gap for trivalent skeleta)", "open"),
        (mod_g, "cut_flux_zero, no_single_edge_neck, two_level_energy, dumbbell_energy, "
                "kbip_quantum_lambda1, tropical_scale_locks_n", "done"),
        (mod_p, "General (non-diagonal) Q_P: lattice_shell_ge for positive definite forms "
                "with min eigenvalue >= n restricted to integer vectors", "open"),
        (mod_p, "Derive weight_lower from an explicit Fourier decomposition along T^r",
         "open"),
        (mod_p, "firstMoment_eq_zero_iff, lattice_shell_ge, unit_shell_eq, "
                "clifford_torus_shells, moment_polytope_barycenter_yau", "done"),
    ]
    TASKS.write_text(json.dumps([dict(id=f"trop-{i + 1}", lean_module=m, goal=g, status=s)
                                 for i, (m, g, s) in enumerate(tasks)], indent=1))


def write_summary(rows, poly, lawson, secs):
    sk = [r for r in rows if r["part"] == "skeleton" and r["family"] == "K2m1"]
    tv = [r for r in rows if r["part"] == "skeleton" and r["family"] == "trivalent"]
    ref = [r for r in rows if r["part"] == "fem_refine"]
    asy = [r for r in rows if r["part"] == "asymmetry"]
    db = [r for r in rows if r["part"] == "dumbbell"]
    deg = [r for r in rows if r["part"] == "degeneration"]
    L = ["# Tropical / Berkovich skeleton and moment-polytope sweep", "",
         f"Runtime {secs:.0f} s on {MAX_WORKERS} workers. Raw rows: "
         "`benchmarks/tropical_berkovich_results.jsonl`.", "",
         "**Scope.** These are model computations on metric graphs and on the product "
         "family S^k x S^{n-k}. They do not prove Yau's conjecture. The skeleton eigenvalue "
         "depends on the edge-length normalisation: ell* = pi/(2 sqrt 2) is chosen so that "
         "lambda_1(K_{2,m+1}) = 2.", "",
         "## 1. Skeleta, g = 1..50", "",
         "| family | genus range | lambda_1 (exact) | max abs(secular - exact) | "
         "max rel err FEM 40k |", "|---|---|---|---|---|"]
    L.append(f"| K_{{2,m+1}} | 1-50 | {min(r['lambda1_exact'] for r in sk):.10f} - "
             f"{max(r['lambda1_exact'] for r in sk):.10f} | "
             f"{max(abs(r['lambda1_secular'] - r['lambda1_exact']) for r in sk):.2e} | "
             f"{max(r['rel_err_fem'] for r in sk):.2e} |")
    L.append(f"| trivalent (theta, K4, prism) | 2-50 | "
             f"{min(r['lambda1_exact'] for r in tv):.4f} - "
             f"{max(r['lambda1_exact'] for r in tv):.4f} | "
             f"{max(abs(r['lambda1_secular'] - r['lambda1_exact']) for r in tv):.2e} | - |")
    t50 = [r for r in tv if r["genus"] == 50][0]["lambda1_exact"]
    L += ["", f"Same edge length, different combinatorics: the trivalent prism skeleton at "
          f"g = 50 has lambda_1 = {t50:.4f}, decaying like 1/g^2. Only the low-diameter "
          "bipartite skeleton keeps lambda_1 = 2 uniformly in genus.", ""]
    if lawson:
        L.append("Discrete Lawson xi_{g,1} meshes from earlier runs (finest mesh per genus): "
                 + ", ".join(f"g={r['genus']}: {r['lambda1']:.4f}" for r in lawson)
                 + ". Choe-Soret proved lambda_1(xi_{g,1}) = 2.")
    L += ["", "FEM refinement (P1, consistent mass), K_{2,m+1}:", "",
          "| genus | nodes | abs error |", "|---|---|---|"]
    L += [f"| {r['genus']} | {r['nodes']} | {r['abs_err']:.2e} |" for r in ref
          if r["genus"] in (1, 50)]
    L += ["", "## 2. Asymmetry basin (K_{2,m+1}, 8 random edge-length perturbations)", "",
          "| eps | mean abs(lambda_1 - 2), g=1 | g=10 | g=50 | min lambda_1 over g |",
          "|---|---|---|---|---|"]
    for eps in sorted({r["eps"] for r in asy}):
        sel = {r["genus"]: r for r in asy if r["eps"] == eps}
        L.append(f"| {eps} | {sel[1]['dev_mean']:.4f} | {sel[10]['dev_mean']:.4f} | "
                 f"{sel[50]['dev_mean']:.4f} | "
                 f"{min(r['lambda1_min'] for r in sel.values()):.4f} |")
    w_small = min(r["w_neck"] for r in db)
    lam_small = max(r["lambda1"] for r in db if r["w_neck"] == w_small)
    L += ["", "## 3. Single-neck dumbbell (Cheeger collapse)", "",
          f"At neck weight w = {w_small:.0e}, lambda_1 <= {lam_small:.2e} for every "
          "asymmetry eps in [0, 0.4]. Lean `no_single_edge_neck` shows such a graph is never "
          "tropically balanced. Balancing does not by itself give a gap: thin necks of two "
          "or more edges are balanced and can still collapse.", "",
          "## 4. Degeneration proxies", ""]
    for proxy in sorted({r["proxy"] for r in deg}):
        d = [r for r in deg if r["proxy"] == proxy]
        x = np.log([r["t"] for r in d])
        y = np.log([max(r["dev"], 1e-300) for r in d])
        slope = np.polyfit(x, y, 1)[0]
        L.append(f"- `{proxy}`: abs(lambda_1 - n) ~ t^{slope:.2f}")
    L += ["", "## 5. Moment polytope / DH sweep, n = 3..8", "",
          "| n | k | slices | lambda_1 at c=k/n | min shell at balance | max lambda_1 off "
          "balance | SL max rel err | DH mean err |", "|---|---|---|---|---|---|---|---|"]
    for p in poly:
        dherr = max(abs(d["mc_mean"] - d["exact_mean"]) for d in p["dh"])
        L.append(f"| {p['n']} | {p['k']} | {p['slices']} | {p['lambda1_at_balance']:.6f} | "
                 f"{p['min_nonzero_shell_at_balance']:.4f} | "
                 f"{p['max_offbalance_lambda1']:.4f} | {p['max_rel_err_sl']:.1e} | "
                 f"{dherr:.1e} |")
    ok = all(p["all_shells_ge_n_at_balance"] for p in poly)
    L += ["", f"All nonzero lattice shells >= n at the balanced slice: {ok}. Off balance, "
          "lambda_1 < n on every slice, because those products are not minimal.", ""]
    SUMMARY.write_text("\n".join(L) + "\n")


if __name__ == "__main__":
    main()
