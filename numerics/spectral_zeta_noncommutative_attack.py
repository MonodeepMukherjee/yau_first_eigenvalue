#!/usr/bin/env python3
"""Spectral zeta / log det' / Connes commutator numerics for minimal hypersurfaces in S^{n+1}.

Companion to YauFirstEigenvalue/ZetaNoncommutative/*.lean.  Nothing here proves Yau's
conjecture; every record carries a `method` and `quality` tag:

* EXACT        closed form (n=2 Clifford torus: zeta = 2^{-s} * 4 zeta_R(s) beta(s);
               surface anomaly zeta(0) = chi/6 - 1).
* SMOOTH-CUTOFF FIT  Clifford tori: exact spectrum, Gaussian-smoothed partial sums at many
               cutoffs Lambda, constant term of the large-Lambda expansion fitted by least
               squares.  APPROXIMATE; validated against EXACT for n=2 and zeta(0) = -1 for odd n.
               At s = n/2 - j poles the finite part (and residue) is reported.
* CUTOFF+WEYL  Lawson: the 4-fold lambda_1 cluster plus a leading Weyl continuum above it.
               A crude MODEL (genus enters only via area and lambda_1).
* FEM+CUTOFF+WEYL Lawson xi_{g,1}: lowest 4 FEM eigenvalues (lambda_1 cluster) from earlier
               (unconverged) mesh runs in benchmarks/, Weyl tail beyond.  MODEL quality only.
* EXTRAPOLATED Lawson g = 13..15: no FEM data; area extrapolated, lambda_1 = 2 (Choe-Soret)
               with assumed multiplicity 4, Weyl beyond.  MODEL quality only.
* LAMBDA1_ONLY Cartan-Munzner minimal isoparametric (g = 3, 4, 6): full spectra not available
               in closed form; only lambda_1 = n (Muto; Tang-Yan) and |A|^2 = (g-1) n are used.
"""
from __future__ import annotations

import json
import math
from multiprocessing import Pool
from pathlib import Path

import mpmath as mp
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
BENCH = ROOT / "benchmarks"
RESULTS = ROOT / "results"
S_VALUES = [0.5, 1.0, 1.5, 2.0, 3.0]
WORKERS = 4


def sphere_vol(k: int) -> float:
    return 2 * math.pi ** ((k + 1) / 2) / math.gamma((k + 1) / 2)


def sphere_levels(k: int, r: float, lam_max: float):
    """(eigenvalue, multiplicity) of S^k(r) up to lam_max (includes the 0-mode)."""
    out, i = [], 0
    while True:
        lam = i * (i + k - 1) / r**2
        if lam > lam_max:
            return out
        mult = 1 if i == 0 else math.comb(i + k, k) - math.comb(i + k - 2, k)
        out.append((lam, mult))
        i += 1


def clifford_spectrum(n: int, k: int, lam_max: float):
    r1, r2 = math.sqrt(k / n), math.sqrt((n - k) / n)
    A, B = sphere_levels(k, r1, lam_max), sphere_levels(n - k, r2, lam_max)
    lam, mult = [], []
    for la, ma in A:
        for lb, mb in B:
            if la + lb > lam_max:
                break
            lam.append(la + lb)
            mult.append(ma * mb)
    lam, mult = np.array(lam), np.array(mult, dtype=float)
    keep = lam > 1e-12
    vol = sphere_vol(k) * r1**k * sphere_vol(n - k) * r2 ** (n - k)
    return lam[keep], mult[keep], vol


def weyl_terms(n: int, heat: list[float]):
    """(B_j, a_j): spectral density sum_j B_j lam^{a_j - 1}, a_j = n/2 - j."""
    out = []
    for j, aj_heat in enumerate(heat):
        a = n / 2 - j
        if a <= 0 and float(a).is_integer():
            continue
        out.append(((4 * math.pi) ** (-n / 2) * aj_heat / math.gamma(a), a))
    return out


def zeta_cutoff(lam, mult, n, heat, s, cut):
    """Return (value, is_finite_part)."""
    sel = lam <= cut
    val = float(np.sum(mult[sel] * lam[sel] ** (-s)))
    pole = False
    for B, a in weyl_terms(n, heat):
        if abs(s - a) < 1e-12:
            val += -B * math.log(cut)
            pole = True
        else:
            val += B * cut ** (a - s) / (s - a)
    return val, pole


def logdet_cutoff(lam, mult, n, heat, cut):
    sel = lam <= cut
    val = float(np.sum(mult[sel] * np.log(lam[sel])))
    for B, a in weyl_terms(n, heat):
        val -= B * cut**a * (math.log(cut) / a - 1 / a**2)
    return val


def zeta0_cutoff(lam, mult, n, heat, cut):
    return zeta_cutoff(lam, mult, n, heat, 0.0, cut)[0]


GAMMA_E = 0.5772156649015329
SMOOTH_P = 2  # phi(x) = exp(-x^P); Mellin transform (1/P) Gamma(w/P)


def fit_exponents(n, s, emin=-2.6):
    """Exponents a_j - s of the large-Lambda expansion (a_j = n/2 - j, residue-free a_j skipped)."""
    out = []
    for j in range(n + 8):
        a = n / 2 - j
        if a - s < emin:
            break
        if a <= 0 and float(a).is_integer():
            continue
        out.append(a - s)
    return out


def smooth_zeta_fit(lam, mult, n, s, L0, span=6.0, npts=60):
    """SMOOTH-CUTOFF FIT.  S(Lambda) = sum m lam^{-s} exp(-(lam/Lambda)^P) has the expansion
    zeta(s) + sum_j c_j Lambda^{a_j - s} (+ R log Lambda at a pole) + O(Lambda^-2.6); the constant
    is extracted by least squares.  Returns (zeta or finite part, residue, dzeta(s) estimate)."""
    Ls = np.geomspace(L0, L0 * span, npts)
    x = Ls / L0
    y, yd = [], []
    for L in Ls:
        w = mult * np.exp(-((lam / L) ** SMOOTH_P)) * lam ** (-s)
        y.append(w.sum())
        yd.append(-(w * np.log(lam)).sum())
    y, yd = np.array(y), np.array(yd)
    E = fit_exponents(n, s)
    pole = any(abs(e) < 1e-12 for e in E)
    E = [e for e in E if abs(e) > 1e-12]
    cols = [np.ones_like(x)] + [x**e for e in E] + ([np.log(x)] if pole else [])
    A = np.array(cols).T
    c, *_ = np.linalg.lstsq(A, y, rcond=None)
    R = float(c[-1]) if pole else 0.0
    val = float(c[0] + R * GAMMA_E / SMOOTH_P - R * math.log(L0)) if pole else float(c[0])
    dval = None
    if not pole:  # d/ds: log-terms are fixed by the coefficients just fitted
        yd2 = yd + sum(c[i + 1] * x**e * np.log(x) for i, e in enumerate(E))
        cd, *_ = np.linalg.lstsq(A, yd2, rcond=None)
        dval = float(cd[0])
    return val, R, dval


def clifford_case(args):
    n, k = args
    vol = clifford_spectrum(n, k, 1.0)[2]
    runs = {}
    for N0 in (3e3, 1e4, 3e4):
        L0 = (N0 * math.gamma(n / 2 + 1) * (4 * math.pi) ** (n / 2) / vol) ** (2 / n)
        lam, mult, _ = clifford_spectrum(n, k, 36 * L0)
        runs[N0] = {s: smooth_zeta_fit(lam, mult, n, s, L0) for s in [0.0] + S_VALUES}
    best = runs[1e4]
    zeta = {}
    for s in S_VALUES:
        v, R, _ = best[s]
        spread = float(np.ptp([runs[N][s][0] for N in runs]))
        zeta[str(s)] = {"value": v, "fit_spread": spread, "finite_part_at_pole": R != 0.0,
                        "residue": R}
    z0 = best[0.0][0]
    ld = -best[0.0][2]
    z0_sp = float(np.ptp([runs[N][0.0][0] for N in runs]))
    ld_sp = float(np.ptp([runs[N][0.0][2] for N in runs]))
    heat = [vol, n * (n - 2) * vol / 6]  # a0, a1 with R = n(n-1) - |A|^2, |A|^2 = n
    lam, mult, _ = clifford_spectrum(n, k, 40 * n * n)
    lam1 = float(lam.min())
    m1 = float(mult[np.isclose(lam, lam1)].sum())
    comm = [k / (k + 1)] * (k + 1) + [(n - k) / (n - k + 1)] * (n - k + 1)
    low = np.unique(np.round(lam[lam < 6 * n], 10))[:12]
    rec = {
        "family": "clifford", "n": n, "k": k, "method": "SMOOTH-CUTOFF FIT", "quality": "approx",
        "volume": vol, "lambda1": lam1, "lambda1_mult": m1, "lambda1_eq_n": abs(lam1 - n) < 1e-9,
        "second_form_sq": n, "scalar_curvature": n * (n - 2),
        "dirac_sq_lower_R_over_4": n * (n - 2) / 4,
        "zeta": zeta, "log_det_prime": ld, "log_det_prime_fit_spread": ld_sp,
        "zeta0": z0, "zeta0_fit_spread": z0_sp,
        "fit_reliable": bool(ld_sp < 1e-2 and z0_sp < 1e-2),
        "zeta0_expected_odd_n": -1.0 if n % 2 else None,
        "zeta_excess_vs_n": {str(s): 0.0 for s in S_VALUES},
        "log_det_shift_log_n_over_lambda1": math.log(n / lam1),
        "commutator_L2_avg_per_coord": comm, "commutator_sum": float(sum(comm)),
        "commutator_sup_norm_per_coord": 1.0,
        "low_spectrum": [float(x) for x in low],
        "commutator_energy_ratio_low": [float(x) for x in low],  # ||[D,f]||^2/||f||^2 = lam
        "heat_remainder": heat_remainder(lam, mult, n, heat),
    }
    if n == 2:
        rec["exact_check"] = clifford_torus_exact()
    return rec


def heat_remainder(lam, mult, n, heat):
    out = []
    for t in np.geomspace(0.02, 2.0, 12):
        Z = 1 + float(np.sum(mult * np.exp(-lam * t)))
        asym = (4 * math.pi * t) ** (-n / 2) * (heat[0] + heat[1] * t)
        out.append({"t": float(t), "Z": Z, "two_term": asym, "remainder": Z - asym})
    return out


def clifford_torus_exact():
    """Square flat torus 2(i^2+j^2): zeta(s) = 2^{-s} * 4 zeta_R(s) * beta(s). EXACT."""
    mp.mp.dps = 30

    def z(s):
        return mp.power(2, -s) * 4 * mp.zeta(s) * mp.dirichlet(s, [0, 1, 0, -1])

    vals = {}
    for s in S_VALUES:
        if s == 1.0:  # pole: finite part via symmetric limit
            e = mp.mpf("1e-10")
            vals[str(s)] = float((z(1 + e) + z(1 - e)) / 2)
        else:
            vals[str(s)] = float(z(s))
    return {"method": "EXACT", "zeta": vals, "zeta0": float(z(0)),
            "log_det_prime": float(-mp.diff(z, 0))}


def lawson_records():
    by_g = {}
    for fname in ["yau_lawson_lambda1.jsonl", "yau_lawson_m1_sweep.jsonl",
                  "lawson_g2_g3_refinement.jsonl"]:
        p = BENCH / fname
        if not p.exists():
            continue
        for line in p.read_text().splitlines():
            d = json.loads(line)
            if d.get("k") == 1 and d.get("genus_mesh") == d.get("m"):
                by_g[d["m"]] = d  # last (most refined) record wins
    gs = sorted(by_g)
    garr = np.array([g for g in gs if g >= 4], float)
    aarr = np.array([by_g[g]["area"] for g in garr.astype(int)])
    c = float(np.mean((8 * math.pi - aarr) * garr))  # model A(g) = 8 pi - c/g
    out = []
    for g in range(1, 16):
        chi = 2 - 2 * g
        if g in by_g:
            d = by_g[g]
            area, low = d["area"], np.array(sorted(d["lambda"])[1:5])  # lambda_1 cluster
            method = "FEM+CUTOFF+WEYL"
        else:
            area = 8 * math.pi - c / g
            low = np.array([2.0] * 4)
            method = "EXTRAPOLATED"
        heat = [area, 2 * math.pi * chi / 3]  # a1 = (1/6) int R = (1/3) int K = 2 pi chi / 3
        lam = low
        mult = np.ones_like(lam)
        cut = float(lam.max())  # same model for every genus: 4 low modes + Weyl continuum
        ld = logdet_cutoff(lam, mult, 2, heat, cut)
        zeta = {}
        for s in S_VALUES:
            v, pole = zeta_cutoff(lam, mult, 2, heat, s, cut)
            zeta[str(s)] = {"value": v, "finite_part_at_pole": pole}
        lam1 = float(lam.min())
        out.append({
            "family": "lawson_xi_g1", "n": 2, "genus": g, "method": method, "quality": "model",
            "area": area, "lambda1": lam1, "zeta": zeta, "log_det_prime": ld,
            "zeta0_exact_anomaly": chi / 6 - 1,
            "fem_converged": bool(by_g.get(g, {}).get("plateau_converged", False)),
            "zeta_excess_vs_n": {str(s): lam1 ** (-s) - 2 ** (-s) for s in S_VALUES},
            "log_det_shift_log_n_over_lambda1": math.log(2 / lam1),
            "commutator_sum": 2.0,
        })
    return out, c


def cartan_munzner_records():
    cases = [(3, 1, 1), (3, 2, 2), (3, 4, 4), (3, 8, 8), (4, 1, 2), (4, 2, 1), (4, 1, 3),
             (4, 2, 2), (6, 1, 1), (6, 2, 2)]
    out = []
    for g, m1, m2 in cases:
        n = g * (m1 + m2) // 2
        A2 = (g - 1) * n
        out.append({
            "family": "cartan_munzner", "g": g, "m1": m1, "m2": m2, "n": n,
            "method": "LAMBDA1_ONLY", "quality": "theorem_input",
            "lambda1": float(n), "lambda1_source": "Muto 1988; Tang-Yan 2013 (g=4,6)",
            "second_form_sq": A2, "scalar_curvature": n * (n - 1) - A2,
            "dirac_sq_lower_R_over_4": (n * (n - 1) - A2) / 4,
            "zeta_excess_vs_n": {str(s): 0.0 for s in S_VALUES},
            "log_det_shift_log_n_over_lambda1": 0.0, "commutator_sum": float(n),
            "zeta": None, "note": "full spectrum not available in closed form",
        })
    return out


def finite_logdet_checks(lam_max: float = 60.0, h: float = 1e-5):
    """Iteration 2: check the Lean identity -zeta_N'(0) = sum log lambda_k
    (neg_zetaTrunc_deriv_zero) on TRUNCATED Clifford spectra (exact finite sums,
    not the regularised determinant), and the log det' shift log(n/lambda1)."""
    out = []
    for n in range(2, 11):
        for k in range(1, n // 2 + 1):
            lam, mult, _ = clifford_spectrum(n, k, lam_max)
            z = lambda t: float(np.sum(mult * lam ** (-t)))
            fd = -(z(h) - z(-h)) / (2 * h)
            exact = float(np.sum(mult * np.log(lam)))
            l1 = float(lam.min())
            out.append({"family": "clifford_truncated", "n": n, "k": k,
                        "method": "EXACT FINITE SUM (truncated at lam_max)",
                        "lam_max": lam_max, "N_eigs": float(mult.sum()),
                        "neg_zeta_prime0_fd": fd, "sum_log_lambda": exact,
                        "rel_err": abs(fd - exact) / abs(exact),
                        "logdet_shift_log_n_over_lam1": math.log(n / l1)})
    return out


def excess_logdet_checks():
    """Iteration 3: test the Lean inequality zetaExcess_le_logdet_shift,
    delta(s) = lam1^{-s} - n^{-s} <= s log(n/lam1) lam1^{-s}, on HYPOTHETICAL
    lam1 in the window [n/2, n] (Choi-Wang lower bound n/2). Exact closed forms."""
    out = []
    for n in range(2, 11):
        for frac in np.linspace(0.5, 1.0, 11):
            l1 = float(frac * n)
            for s in S_VALUES:
                d = l1 ** (-s) - n ** (-s)
                b = s * math.log(n / l1) * l1 ** (-s)
                out.append({"family": "hypothetical_window", "n": n, "lambda1": l1,
                            "s": s, "method": "EXACT CLOSED FORM", "delta": d,
                            "logdet_bound": b, "ratio": d / b if b > 0 else None,
                            "holds": d <= b + 1e-15})
    return out


def sandwich_checks():
    """Iteration 4: test the two-sided Lean sandwich
    s(1-lam1/n) n^{-s} <= s log(n/lam1) n^{-s} <= delta(s) <= s log(n/lam1) lam1^{-s}
    (zetaExcess_ge_tangent, logdet_shift_le_zetaExcess, zetaExcess_le_logdet_shift) and the
    commutator deficit (n - lam1) on HYPOTHETICAL lam1 in [n/2, n]. Exact closed forms."""
    out = []
    for n in range(2, 11):
        for frac in np.linspace(0.5, 1.0, 11):
            l1 = float(frac * n)
            for s in S_VALUES:
                d = l1 ** (-s) - n ** (-s)
                tan = s * (1 - l1 / n) * n ** (-s)
                lo = s * math.log(n / l1) * n ** (-s)
                hi = s * math.log(n / l1) * l1 ** (-s)
                out.append({"family": "hypothetical_sandwich", "n": n, "lambda1": l1,
                            "s": s, "method": "EXACT CLOSED FORM", "tangent": tan,
                            "lower": lo, "delta": d, "upper": hi,
                            "comm_deficit_per_mass": n - l1,
                            "holds": tan <= lo + 1e-15 and lo <= d + 1e-15
                            and d <= hi + 1e-15,
                            "width_ratio": hi / lo if lo > 0 else None})
    return out


def excess_recovery_checks():
    """Iteration 5: Lean `lam1_ge_of_excess_le` gives lam1 >= n exp(-eps n^s / s) from
    delta(s) <= eps. Take eps = delta(s) exactly (HYPOTHETICAL lam1 in [n/2, n]) and report
    the recovered lower bound and its slack. Also checks `commutator_energy_window`:
    ||[D,u]||^2 / ||u||^2 = lam1 in [n/2, n]. Exact closed forms."""
    out = []
    for n in range(2, 11):
        for frac in np.linspace(0.5, 1.0, 11):
            l1 = float(frac * n)
            for s in S_VALUES:
                eps = l1 ** (-s) - n ** (-s)
                bound = n * math.exp(-eps * n ** s / s)
                out.append({"family": "hypothetical_excess_recovery", "n": n, "lambda1": l1,
                            "s": s, "method": "EXACT CLOSED FORM", "eps": eps,
                            "lambda1_lower_bound": bound, "slack": l1 - bound,
                            "holds": bound <= l1 + 1e-12,
                            "comm_window_holds": n / 2 <= l1 <= n,
                            "deficit_over_half_n": (n - l1) / (n / 2)})
    return out


def half_window_checks():
    """Iteration 6: Lean `zetaExcess_le_half_window` (n/2 <= lam1 => delta(s) <= (2^s-1) n^-s)
    and `lam1_window_of_deficit_le` (deficit <= eta m => n - eta <= lam1 <= n), with
    eta = n - lam1 exactly. HYPOTHETICAL lam1 in [n/2, n]; exact closed forms."""
    out = []
    for n in range(2, 11):
        for frac in np.linspace(0.5, 1.0, 11):
            l1 = float(frac * n)
            for s in S_VALUES:
                delta = l1 ** (-s) - n ** (-s)
                ceil = (2 ** s - 1) * n ** (-s)
                eta = n - l1
                out.append({"family": "hypothetical_half_window", "n": n, "lambda1": l1,
                            "s": s, "method": "EXACT CLOSED FORM", "delta": delta,
                            "ceiling": ceil, "ratio": delta / ceil,
                            "holds": delta <= ceil * (1 + 1e-12),
                            "deficit_window_holds": n - eta <= l1 + 1e-12 and l1 <= n})
    return out


def window_logdet_comm_checks(samples: int = 200, seed: int = 7):
    """Iteration 7: Lean `logdet_shift_window` (n/2 <= lam1 <= n => 0 <= log(n/lam1) <= log 2;
    HYPOTHETICAL lam1, exact) and `commSq_le_dim` on Clifford S^k(r1) x S^{n-k}(r2),
    r1^2 = k/n: |grad^T x_a|^2 = 1 - x_a^2/r_i^2 at random points (EXACT formula, sampled)."""
    out = []
    for n in range(2, 11):
        for frac in np.linspace(0.5, 1.0, 11):
            l1 = float(frac * n)
            sh = float(np.log(n / l1))
            out.append({"family": "hypothetical_logdet_window", "n": n, "lambda1": l1,
                        "method": "EXACT CLOSED FORM", "logdet_shift": sh,
                        "holds": bool(-1e-12 <= sh <= np.log(2) + 1e-12)})
    rng = np.random.default_rng(seed)
    for n in range(2, 11):
        for k in range(1, n // 2 + 1):
            radii = (np.sqrt(k / n), np.sqrt((n - k) / n))
            mx, err = 0.0, 0.0
            for _ in range(samples):
                g = []
                for dim, r in ((k, radii[0]), (n - k, radii[1])):
                    v = rng.standard_normal(dim + 1)
                    v *= r / np.linalg.norm(v)
                    g.extend(1.0 - (v / r) ** 2)
                g = np.array(g)
                mx, err = max(mx, g.max()), max(err, abs(g.sum() - n))
            out.append({"family": "clifford_comm_ceiling", "n": n, "k": k,
                        "method": "EXACT FORMULA, RANDOM POINTS", "samples": samples,
                        "max_commSq": float(mx), "sum_err": float(err),
                        "holds": bool(mx <= n + 1e-12 and err < 1e-9)})
    return out


def heat_excess_checks():
    """Iteration 8: Lean `heatExcess_pos`, `le_of_heatExcess_nonpos` and
    `heatExcess_le_half_window`: for HYPOTHETICAL lam1 in [n/2, n] and t > 0,
    0 < e^{-t lam1} - e^{-t n} <= e^{-t n/2} - e^{-t n} (strict pos only if lam1 < n);
    also `commutator_quotient_window` (quotient = lam1). EXACT closed forms."""
    out = []
    for n in range(2, 11):
        for frac in np.linspace(0.5, 1.0, 11):
            l1 = float(frac * n)
            for t in (0.1, 0.5, 1.0, 2.0):
                he = np.exp(-t * l1) - np.exp(-t * n)
                ceil = np.exp(-t * n / 2) - np.exp(-t * n)
                pos_ok = he > 0 if l1 < n - 1e-12 else abs(he) < 1e-15
                m = 1.7
                q = (l1 * m) / m
                out.append({"family": "hypothetical_heat_excess", "n": n, "lambda1": l1,
                            "t": t, "method": "EXACT CLOSED FORM", "heat_excess": float(he),
                            "ceiling": float(ceil),
                            "holds": bool(pos_ok and he <= ceil + 1e-15
                                          and n / 2 - 1e-12 <= q <= n + 1e-12)})
    return out


def heat_tangent_checks():
    """Iteration 9: Lean `heatExcess_ge_tangent`, `heatExcess_le_tangent`,
    `lam1_ge_of_heatExcess_le` and `lam1_window_of_relative_deficit` for HYPOTHETICAL
    lam1 in [n/2, n]: t(n-l)e^{-tn} <= e^{-tl}-e^{-tn} <= t(n-l)e^{-tl}; recovery
    n - eps e^{tn}/t <= lam1 with eps = heat excess; relative deficit = 1 - lam1/n. EXACT."""
    out = []
    for n in range(2, 11):
        for frac in np.linspace(0.5, 1.0, 11):
            l1 = float(frac * n)
            for t in (0.1, 0.5, 1.0, 2.0):
                he = np.exp(-t * l1) - np.exp(-t * n)
                lo = t * (n - l1) * np.exp(-t * n)
                hi = t * (n - l1) * np.exp(-t * l1)
                rec = n - he * np.exp(t * n) / t
                m = 1.3
                rel = (n * m - l1 * m) / (n * m)
                tol = 1e-12 * max(1.0, abs(hi))
                out.append({"family": "hypothetical_heat_tangent", "n": n, "lambda1": l1,
                            "t": t, "method": "EXACT CLOSED FORM", "lower": float(lo),
                            "heat_excess": float(he), "upper": float(hi),
                            "recovery_bound": float(rec), "relative_deficit": float(rel),
                            "holds": bool(lo <= he + tol and he <= hi + tol
                                          and rec <= l1 + 1e-9
                                          and (1 - rel) * n <= l1 + 1e-12)})
    return out


def logdet_recovery_pinch_checks(samples: int = 40, seed: int = 10):
    """Iteration 10: Lean `lam1_ge_of_logdet_shift_le` (log(n/lam1) <= eps =>
    n e^{-eps} <= lam1; HYPOTHETICAL lam1, eps = shift + slack, EXACT) and
    `dirac_sq_pinched_eq` (|A|^2 <= n, rough >= 0: D^2 = rough + (n(n-1)-|A|^2)/4 >= n(n-2)/4,
    equality only at |A|^2 = n, rough = 0; RANDOM ALGEBRAIC DATA + Clifford |A|^2 = n)."""
    out = []
    for n in range(2, 11):
        for frac in np.linspace(0.5, 1.0, 11):
            l1 = float(frac * n)
            for slack in (0.0, 0.05, 0.2):
                eps = float(np.log(n / l1)) + slack
                b = n * np.exp(-eps)
                out.append({"family": "hypothetical_logdet_recovery", "n": n, "lambda1": l1,
                            "eps": eps, "method": "EXACT CLOSED FORM", "bound": float(b),
                            "holds": bool(b <= l1 + 1e-12)})
    rng = np.random.default_rng(seed)
    for n in range(2, 11):
        floor = n * (n - 2) / 4
        gaps = []
        for _ in range(samples):
            a2, rough = rng.uniform(0, n), rng.exponential(1.0)
            gaps.append(rough + (n * (n - 1) - a2) / 4 - floor)
        cliff = (n * (n - 1) - n) / 4 - floor
        out.append({"family": "dirac_pinched_equality", "n": n,
                    "method": "RANDOM ALGEBRAIC DATA + CLIFFORD EXACT", "samples": samples,
                    "min_gap_random": float(min(gaps)), "clifford_gap": float(cliff),
                    "holds": bool(min(gaps) > 0 and abs(cliff) < 1e-12)})
    return out


def relative_logdet_stability_checks(samples: int = 40, seed: int = 11):
    """Iteration 11: Lean `logdet_shift_le_relative` (log(n/lam1) <= (n-lam1)/lam1; EXACT on a
    HYPOTHETICAL lam1 grid in [n/2, n]) and `dirac_sq_pinched_stable` (|A|^2 <= n + eps =>
    D^2 >= n(n-2)/4 - eps/4; RANDOM ALGEBRAIC DATA, not geometry)."""
    out = []
    for n in range(2, 11):
        for frac in np.linspace(0.5, 1.0, 11):
            l1 = float(frac * n)
            ld, rel = float(np.log(n / l1)), (n - l1) / l1
            out.append({"family": "hypothetical_logdet_relative", "n": n, "lambda1": l1,
                        "method": "EXACT CLOSED FORM", "logdet_shift": ld, "relative": rel,
                        "slack": rel - ld, "holds": bool(ld <= rel + 1e-12)})
    rng = np.random.default_rng(seed)
    for n in range(2, 11):
        for eps in (0.0, 0.5, 2.0):
            gaps = []
            for _ in range(samples):
                a2, rough = rng.uniform(0, n + eps), rng.exponential(1.0)
                d2 = rough + (n * (n - 1) - a2) / 4
                gaps.append(d2 - (n * (n - 2) / 4 - eps / 4))
            out.append({"family": "dirac_pinched_stable", "n": n, "eps": eps,
                        "method": "RANDOM ALGEBRAIC DATA", "samples": samples,
                        "min_gap": float(min(gaps)), "holds": bool(min(gaps) >= -1e-12)})
    return out


def logdet_sandwich_near_pinch_checks(samples: int = 40, seed: int = 12):
    """Iteration 12: Lean `relative_le_logdet_shift` ((n-lam1)/n <= log(n/lam1); EXACT on a
    HYPOTHETICAL lam1 grid in [n/2, n]) and `dirac_sq_near_pinched` (|A|^2 <= n and
    D^2 <= n(n-2)/4 + eta => rough <= eta, n - |A|^2 <= 4 eta; RANDOM ALGEBRAIC DATA)."""
    out = []
    for n in range(2, 11):
        for frac in np.linspace(0.5, 1.0, 11):
            l1 = float(frac * n)
            ld, lo, hi = float(np.log(n / l1)), (n - l1) / n, (n - l1) / l1
            out.append({"family": "hypothetical_logdet_sandwich", "n": n, "lambda1": l1,
                        "method": "EXACT CLOSED FORM", "logdet_shift": ld, "lower": lo,
                        "upper": hi, "lower_slack": ld - lo,
                        "holds": bool(lo <= ld + 1e-12 and ld <= hi + 1e-12)})
    rng = np.random.default_rng(seed)
    for n in range(2, 11):
        ok, worst = True, np.inf
        for _ in range(samples):
            a2, rough = rng.uniform(0, n), rng.exponential(1.0)
            d2 = rough + (n * (n - 1) - a2) / 4
            eta = d2 - n * (n - 2) / 4  # tightest admissible eta
            slack = min(eta - rough, 4 * eta - (n - a2))
            worst = min(worst, slack)
            ok = ok and slack >= -1e-12
        out.append({"family": "dirac_near_pinched", "n": n, "method": "RANDOM ALGEBRAIC DATA",
                    "samples": samples, "min_slack": float(worst), "holds": bool(ok)})
    return out


def two_relative_commutator_ratio_checks(samples: int = 40, seed: int = 13):
    """Iteration 13: Lean `logdet_shift_le_two_relative` (n/2 <= lam1 <= n =>
    log(n/lam1) <= 2(n-lam1)/n; EXACT on a HYPOTHETICAL lam1 grid) and
    `commutator_logdet_ratio` (n|u|^2/|[D,u]|^2 = n/lam1; RANDOM ALGEBRAIC DATA)."""
    out = []
    for n in range(2, 11):
        for frac in np.linspace(0.5, 1.0, 11):
            l1 = float(frac * n)
            ld, hi = float(np.log(n / l1)), 2 * (n - l1) / n
            out.append({"family": "hypothetical_logdet_two_relative", "n": n, "lambda1": l1,
                        "method": "EXACT CLOSED FORM", "logdet_shift": ld, "upper": hi,
                        "slack": hi - ld, "holds": bool(ld <= hi + 1e-12)})
    rng = np.random.default_rng(seed)
    for n in range(2, 11):
        worst = 0.0
        for _ in range(samples):
            l1, m = rng.uniform(n / 2, n), rng.exponential(1.0) + 1e-3
            worst = max(worst, abs(n * m / (l1 * m) - n / l1))
        out.append({"family": "commutator_logdet_ratio", "n": n,
                    "method": "RANDOM ALGEBRAIC DATA", "samples": samples,
                    "max_abs_err": float(worst), "holds": bool(worst < 1e-12)})
    return out


def window_linear_heat_commutator_checks(seed: int = 14):
    """Iteration 14: Lean `heatExcess_le_window_linear` (n/2 <= lam1 <= n, t >= 0 =>
    e^{-t lam1} - e^{-tn} <= t(n-lam1)e^{-tn/2}; EXACT on a HYPOTHETICAL lam1 x t grid)
    and `commutator_logdet_window` (0 <= log(n|u|^2/|[D,u]|^2) <= 2(n-lam1)/n;
    RANDOM ALGEBRAIC DATA)."""
    out = []
    ts = np.linspace(0.0, 3.0, 31)
    for n in range(2, 11):
        worst, ok = np.inf, True
        for frac in np.linspace(0.5, 1.0, 11):
            l1 = float(frac * n)
            he = np.exp(-ts * l1) - np.exp(-ts * n)
            ub = ts * (n - l1) * np.exp(-ts * n / 2)
            worst = min(worst, float(np.min(ub - he)))
            ok = ok and bool(np.all(he <= ub + 1e-12))
        out.append({"family": "hypothetical_heat_window_linear", "n": n,
                    "method": "EXACT CLOSED FORM", "grid": "11 lam1 x 31 t",
                    "min_slack": worst, "holds": ok})
    rng = np.random.default_rng(seed)
    for n in range(2, 11):
        worst, ok = np.inf, True
        for _ in range(40):
            l1, m = rng.uniform(n / 2, n), rng.exponential(1.0) + 1e-3
            ld = float(np.log(n * m / (l1 * m)))
            hi = 2 * (n - l1) / n
            worst = min(worst, hi - ld)
            ok = ok and (-1e-12 <= ld <= hi + 1e-12)
        out.append({"family": "commutator_logdet_window", "n": n,
                    "method": "RANDOM ALGEBRAIC DATA", "samples": 40,
                    "min_slack": float(worst), "holds": bool(ok)})
    return out


def logdet_heat_commutator_heat_checks(seed: int = 15):
    """Iteration 15: Lean `heatExcess_le_logdet_shift_window` (n/2 <= lam1 <= n, t >= 0 =>
    e^{-t lam1} - e^{-tn} <= t n log(n/lam1) e^{-tn/2}; EXACT on a HYPOTHETICAL lam1 x t
    grid) and `commutator_heat_window` (q = |[D,u]|^2/|u|^2: 0 <= e^{-tq} - e^{-tn} <=
    t (n|u|^2 - |[D,u]|^2)/|u|^2 e^{-tn/2}; RANDOM ALGEBRAIC DATA)."""
    out = []
    ts = np.linspace(0.0, 3.0, 31)
    for n in range(2, 11):
        worst, ok = np.inf, True
        for frac in np.linspace(0.5, 1.0, 11):
            l1 = float(frac * n)
            he = np.exp(-ts * l1) - np.exp(-ts * n)
            ub = ts * n * np.log(n / l1) * np.exp(-ts * n / 2)
            worst = min(worst, float(np.min(ub - he)))
            ok = ok and bool(np.all(he <= ub + 1e-12))
        out.append({"family": "hypothetical_heat_logdet_window", "n": n,
                    "method": "EXACT CLOSED FORM", "grid": "11 lam1 x 31 t",
                    "min_slack": worst, "holds": ok})
    rng = np.random.default_rng(seed)
    for n in range(2, 11):
        worst, ok = np.inf, True
        for _ in range(40):
            l1, m, t = rng.uniform(n / 2, n), rng.exponential(1.0) + 1e-3, rng.uniform(0, 3)
            c = l1 * m
            q = c / m
            he = np.exp(-t * q) - np.exp(-t * n)
            ub = t * ((n * m - c) / m) * np.exp(-t * n / 2)
            worst = min(worst, float(ub - he))
            ok = ok and (-1e-12 <= he <= ub + 1e-12)
        out.append({"family": "commutator_heat_window", "n": n,
                    "method": "RANDOM ALGEBRAIC DATA", "samples": 40,
                    "min_slack": float(worst), "holds": bool(ok)})
    return out


def logdet_heat_lower_checks(seed: int = 16):
    """Iteration 16: Lean `logdet_shift_window_le_heatExcess` (n/2 <= lam1 <= n, t >= 0 =>
    t (n/2) log(n/lam1) e^{-tn} <= e^{-t lam1} - e^{-tn}; EXACT on a HYPOTHETICAL lam1 x t
    grid) and `commutator_heat_logdet_lower` (same with lam1 = |[D,u]|^2/|u|^2; RANDOM
    ALGEBRAIC DATA). Also records the two-sided ratio heatExcess / (t n log(n/lam1))."""
    out = []
    ts = np.linspace(0.0, 3.0, 31)
    for n in range(2, 11):
        worst, ok, rmin, rmax = np.inf, True, np.inf, 0.0
        for frac in np.linspace(0.5, 1.0, 11):
            l1 = float(frac * n)
            he = np.exp(-ts * l1) - np.exp(-ts * n)
            lg = np.log(n / l1)
            lb = ts * (n / 2) * lg * np.exp(-ts * n)
            worst = min(worst, float(np.min(he - lb)))
            ok = ok and bool(np.all(lb <= he + 1e-12))
            mask = (ts > 0) & (lg > 0)
            if mask.any():
                r = he[mask] / (ts[mask] * n * lg)
                rmin, rmax = min(rmin, float(r.min())), max(rmax, float(r.max()))
        out.append({"family": "hypothetical_heat_logdet_lower", "n": n,
                    "method": "EXACT CLOSED FORM", "grid": "11 lam1 x 31 t",
                    "min_slack": worst, "holds": ok,
                    "ratio_min": rmin, "ratio_max": rmax})
    rng = np.random.default_rng(seed)
    for n in range(2, 11):
        worst, ok = np.inf, True
        for _ in range(40):
            l1, m, t = rng.uniform(n / 2, n), rng.exponential(1.0) + 1e-3, rng.uniform(0, 3)
            q = (l1 * m) / m
            he = np.exp(-t * q) - np.exp(-t * n)
            lb = t * (n / 2) * np.log(n / q) * np.exp(-t * n)
            worst = min(worst, float(he - lb))
            ok = ok and bool(lb <= he + 1e-12)
        out.append({"family": "commutator_heat_logdet_lower", "n": n,
                    "method": "RANDOM ALGEBRAIC DATA", "samples": 40,
                    "min_slack": float(worst), "holds": bool(ok)})
    return out


def zeta_anti_lam1_checks(seed: int = 18):
    """Iteration 18: Lean `zetaExcess_anti_lam1` / `zetaExcess_strict_anti_lam1` (EXACT on a
    HYPOTHETICAL 0 < lam <= mu x s grid) and `commutator_zeta_le_of_comm_lower` (assumed
    c|u|^2 <= |[D,u]|^2 with c > 0; RANDOM ALGEBRAIC DATA)."""
    out = []
    ss = np.array([0.0, 0.5, 1.0, 1.5, 2.0, 3.0])
    grid = np.linspace(0.1, 1.0, 10)
    for n in range(2, 11):
        worst, ok, strict_ok = np.inf, True, True
        for a in grid:
            for b in grid:
                lam, mu = float(a * n), float(b * n)
                if lam > mu:
                    continue
                d = lam ** (-ss) - mu ** (-ss)
                worst = min(worst, float(np.min(d)))
                ok = ok and bool(np.all(d >= -1e-12))
                if lam < mu:
                    strict_ok = strict_ok and bool(np.all(d[ss > 0] > 0))
        out.append({"family": "hypothetical_zeta_anti_lam1", "n": n,
                    "method": "EXACT CLOSED FORM", "grid": "55 (lam<=mu) x 6 s",
                    "min_slack": worst, "holds": ok, "strict_holds": strict_ok})
    rng = np.random.default_rng(seed)
    for n in range(2, 11):
        worst, ok = np.inf, True
        for _ in range(40):
            l1, m, s = rng.uniform(0.1, n), rng.exponential(1.0) + 1e-3, rng.uniform(0, 3)
            q = (l1 * m) / m
            c = rng.uniform(0.05, q)
            ze_q = q ** (-s) - n ** (-s)
            ze_c = c ** (-s) - n ** (-s)
            worst = min(worst, float(ze_c - ze_q))
            ok = ok and bool(ze_q <= ze_c + 1e-12)
        out.append({"family": "commutator_zeta_le_of_comm_lower", "n": n,
                    "method": "RANDOM ALGEBRAIC DATA", "samples": 40,
                    "min_slack": float(worst), "holds": bool(ok)})
    return out


def n_mono_gap_detect_checks(seed: int = 19):
    """Iteration 19: Lean `zetaExcess_mono_n` / `heatExcess_mono_n` (EXACT on a HYPOTHETICAL
    0 < n <= m grid) and `commutator_zeta_nonpos_iff` (RANDOM ALGEBRAIC DATA: sign of the
    zeta excess of q = lam1 vs the test lam1 == n)."""
    out = []
    ss = np.array([0.0, 0.5, 1.0, 1.5, 2.0, 3.0])
    ts = np.linspace(0.0, 3.0, 31)
    for n in range(2, 11):
        wz, wh, ok = np.inf, np.inf, True
        for lam in np.linspace(0.5 * n, n, 6):
            for m in np.linspace(n, 2 * n, 6):
                dz = (lam ** (-ss) - m ** (-ss)) - (lam ** (-ss) - n ** (-ss))
                dh = ((np.exp(-ts * lam) - np.exp(-ts * m))
                      - (np.exp(-ts * lam) - np.exp(-ts * n)))
                wz, wh = min(wz, float(dz.min())), min(wh, float(dh.min()))
                ok = ok and bool(dz.min() >= -1e-12 and dh.min() >= -1e-12)
        out.append({"family": "hypothetical_excess_mono_n", "n": n,
                    "method": "EXACT CLOSED FORM", "grid": "6 lam x 6 m x (6 s | 31 t)",
                    "min_slack_zeta": wz, "min_slack_heat": wh, "holds": ok})
    rng = np.random.default_rng(seed)
    for n in range(2, 11):
        ok = True
        for k in range(40):
            l1 = float(n) if k % 4 == 0 else rng.uniform(0.1, n)
            s = rng.uniform(0.05, 3)
            ze = l1 ** (-s) - n ** (-s)
            ok = ok and ((ze <= 1e-15) == (l1 == n))
        out.append({"family": "commutator_zeta_nonpos_iff", "n": n,
                    "method": "RANDOM ALGEBRAIC DATA", "samples": 40, "holds": bool(ok)})
    return out


def cocycle_heat_gap_checks(seed: int = 20):
    """Iteration 20: Lean `zetaExcess_cocycle` / `heatExcess_cocycle` (EXACT identity on a
    HYPOTHETICAL lam, m grid; reports max float residual) and `commutator_heat_nonpos_iff`
    (RANDOM ALGEBRAIC DATA: sign of the heat excess of q = lam1 vs the test lam1 == n)."""
    out = []
    ss = np.array([0.0, 0.5, 1.0, 1.5, 2.0, 3.0])
    ts = np.linspace(0.0, 3.0, 31)
    for n in range(2, 11):
        rz, rh = 0.0, 0.0
        for lam in np.linspace(0.5 * n, n, 6):
            for m in np.linspace(0.25 * n, 2 * n, 8):
                z = lambda a, b: a ** (-ss) - b ** (-ss)
                h = lambda a, b: np.exp(-ts * a) - np.exp(-ts * b)
                rz = max(rz, float(np.abs(z(lam, n) - z(lam, m) - z(m, n)).max()))
                rh = max(rh, float(np.abs(h(lam, n) - h(lam, m) - h(m, n)).max()))
        out.append({"family": "hypothetical_excess_cocycle", "n": n,
                    "method": "EXACT CLOSED FORM", "grid": "6 lam x 8 m x (6 s | 31 t)",
                    "max_residual_zeta": rz, "max_residual_heat": rh,
                    "holds": bool(rz < 1e-12 and rh < 1e-12)})
    rng = np.random.default_rng(seed)
    for n in range(2, 11):
        ok = True
        for k in range(40):
            l1 = float(n) if k % 4 == 0 else rng.uniform(0.1, n * (1 - 1e-6))
            t = rng.uniform(0.05, 3)
            he = np.exp(-t * l1) - np.exp(-t * n)
            ok = ok and ((he <= 0) == (l1 == n))
        out.append({"family": "commutator_heat_nonpos_iff", "n": n,
                    "method": "RANDOM ALGEBRAIC DATA", "samples": 40, "holds": bool(ok)})
    return out


def antisymm_logdet_gap_checks(seed: int = 21):
    """Iteration 21: Lean `zetaExcess_antisymm` / `heatExcess_antisymm` (EXACT identity on a
    HYPOTHETICAL lam grid; max float residual) and `logdet_shift_nonpos_iff` /
    `commutator_logdet_nonpos_iff` (RANDOM ALGEBRAIC DATA: log(n/lam1) <= 0 vs lam1 == n)."""
    out = []
    ss = np.array([0.0, 0.5, 1.0, 1.5, 2.0, 3.0])
    ts = np.linspace(0.0, 3.0, 31)
    for n in range(2, 11):
        rz, rh = 0.0, 0.0
        for lam in np.linspace(0.5 * n, n, 11):
            rz = max(rz, float(np.abs((lam ** -ss - n ** -ss) + (n ** -ss - lam ** -ss)).max()))
            rh = max(rh, float(np.abs((np.exp(-ts * lam) - np.exp(-ts * n))
                                      + (np.exp(-ts * n) - np.exp(-ts * lam))).max()))
        out.append({"family": "hypothetical_excess_antisymm", "n": n,
                    "method": "EXACT CLOSED FORM", "grid": "11 lam in [n/2,n] x (6 s | 31 t)",
                    "max_residual_zeta": rz, "max_residual_heat": rh,
                    "holds": bool(rz < 1e-12 and rh < 1e-12)})
    rng = np.random.default_rng(seed)
    for n in range(2, 11):
        ok = True
        for k in range(40):
            l1 = float(n) if k % 4 == 0 else rng.uniform(0.5 * n, n * (1 - 1e-6))
            mass = rng.uniform(0.1, 5.0)
            ld = np.log(n * mass / (l1 * mass))
            ok = ok and ((ld <= 0) == (l1 == n))
        out.append({"family": "commutator_logdet_nonpos_iff", "n": n,
                    "method": "RANDOM ALGEBRAIC DATA", "samples": 40, "holds": bool(ok)})
    return out


def cocycle_anti_logdet_checks(seed: int = 22):
    """Iteration 22: Lean `logdet_shift_cocycle` / `commutator_logdet_cocycle` (EXACT identity on
    a HYPOTHETICAL (lam, m) grid; max float residual) and `logdet_shift_strict_anti` /
    `commutator_logdet_strict_anti` (RANDOM ALGEBRAIC DATA: lam < mu => log(n/mu) < log(n/lam))."""
    out = []
    for n in range(2, 11):
        res = 0.0
        for lam in np.linspace(0.5 * n, n, 11):
            for m in np.linspace(0.25 * n, 2.0 * n, 15):
                res = max(res, abs(np.log(n / lam) - np.log(n / m) - np.log(m / lam)))
        out.append({"family": "hypothetical_logdet_cocycle", "n": n,
                    "method": "EXACT CLOSED FORM", "grid": "11 lam in [n/2,n] x 15 m",
                    "max_residual": float(res), "holds": bool(res < 1e-12)})
    rng = np.random.default_rng(seed)
    for n in range(2, 11):
        ok = True
        for _ in range(40):
            a, b = sorted(rng.uniform(0.5 * n, n, 2))
            if a == b:
                continue
            ma, mb = rng.uniform(0.1, 5.0, 2)
            ok = ok and bool(np.log(n * mb / (b * mb)) < np.log(n * ma / (a * ma)))
        out.append({"family": "commutator_logdet_strict_anti", "n": n,
                    "method": "RANDOM ALGEBRAIC DATA", "samples": 40, "holds": bool(ok)})
    return out


def inj_mono_n_logdet_checks(seed: int = 23):
    """Iteration 23: Lean `logdet_shift_inj` / `commutator_logdet_inj` (RANDOM ALGEBRAIC DATA:
    equal shifts <=> equal lam; distinct lam give distinct shifts) and
    `logdet_shift_strict_mono_n` (EXACT on a HYPOTHETICAL lam grid: n < n' => strict increase)."""
    out = []
    rng = np.random.default_rng(seed)
    for n in range(2, 11):
        ok = True
        for _ in range(40):
            a, b = rng.uniform(0.5 * n, n, 2)
            ma, mb = rng.uniform(0.1, 5.0, 2)
            la, lb = np.log(n * ma / (a * ma)), np.log(n * mb / (b * mb))
            ok = ok and bool((la == lb) == (a == b))
        out.append({"family": "commutator_logdet_inj", "n": n,
                    "method": "RANDOM ALGEBRAIC DATA", "samples": 40, "holds": bool(ok)})
    for n in range(2, 10):
        lams = np.linspace(0.5 * n, n, 11)
        gaps = np.log((n + 1) / lams) - np.log(n / lams)
        out.append({"family": "hypothetical_logdet_mono_n", "n": n, "n_prime": n + 1,
                    "method": "EXACT CLOSED FORM", "grid": "11 lam in [n/2,n]",
                    "min_increase": float(gaps.min()), "holds": bool(gaps.min() > 0)})
    return out


def excess_vanishing_checks(cliff, seed: int = 25):
    """Iteration 25: Lean `heatExcess_eq_zero_iff` / `zetaExcess_eq_zero_iff` (vanishing <=>
    lam = n). On Clifford S^k x S^{n-k} the lam1 is COMPUTED FROM THE EXACT SPECTRUM (lam1 = n),
    so both excesses vanish; on a HYPOTHETICAL grid lam in [n/2, n) both are strictly positive.
    `commutator_zeta_inj` is checked on RANDOM ALGEBRAIC DATA. Does not test Yau."""
    out = []
    for r in cliff:
        n, lam = r["n"], r["lambda1"]
        hz = [abs(np.exp(-t * lam) - np.exp(-t * n)) for t in (0.1, 0.5, 1.0)]
        zz = [abs(lam ** (-s) - n ** (-s)) for s in (0.5, 1.0, 2.0)]
        out.append({"family": "clifford_excess_vanishing", "n": n, "k": r["k"],
                    "method": "EXACT SPECTRUM", "lambda1": lam,
                    "max_abs_excess": float(max(hz + zz)),
                    "holds": bool(max(hz + zz) < 1e-12 and abs(lam - n) < 1e-9)})
    rng = np.random.default_rng(seed)
    for n in range(2, 11):
        lams = np.linspace(0.5 * n, n, 21)[:-1]
        mins = min(float(np.min(lams ** (-s) - n ** (-s))) for s in (0.5, 1, 1.5, 2, 3))
        ok = True
        for _ in range(40):
            a, b = rng.uniform(0.5 * n, n, 2)
            ma, mb = rng.uniform(0.1, 5.0, 2)
            za, zb = (a * ma / ma) ** -1.5 - n ** -1.5, (b * mb / mb) ** -1.5 - n ** -1.5
            ok = ok and bool((za == zb) == (a == b))
        out.append({"family": "hypothetical_excess_pos_and_zeta_inj", "n": n,
                    "method": "EXACT CLOSED FORM + RANDOM ALGEBRAIC DATA",
                    "min_zeta_excess_below_n": mins, "holds": bool(mins > 0 and ok)})
    return out


def zeta_window_checks(seed: int = 26):
    """Iteration 26: Lean `zetaExcess_nonneg` (0 < lam <= n, s >= 0) and the conditional
    `commutator_zeta_window` (n/2 <= lam1 => 0 <= q^-s - n^-s <= (2^s-1) n^-s, q = comm/mass).
    EXACT CLOSED FORM on a HYPOTHETICAL lam grid in [n/2, n] with RANDOM ALGEBRAIC mass data;
    the n/2 lower bound is an assumption. Does not test Yau."""
    out = []
    rng = np.random.default_rng(seed)
    for n in range(2, 11):
        ok, min_slack = True, np.inf
        for lam in np.linspace(0.5 * n, n, 21):
            mass = rng.uniform(0.1, 5.0)
            q = (lam * mass) / mass
            for s in (0.0, 0.5, 1.0, 1.5, 2.0, 3.0):
                d = q ** (-s) - n ** (-s)
                ub = (2.0 ** s - 1.0) * n ** (-s)
                ok = ok and bool(d >= -1e-15 and d <= ub + 1e-15)
                min_slack = min(min_slack, ub - d)
        out.append({"family": "commutator_zeta_window", "n": n,
                    "method": "EXACT CLOSED FORM + RANDOM ALGEBRAIC DATA (HYPOTHETICAL lam)",
                    "min_upper_slack": float(min_slack), "holds": ok})
    return out


def zeta_window_strict_checks(seed: int = 27):
    """Iteration 27: Lean `zetaExcess_lt_half_window` / `commutator_zeta_window_strict`
    (n/2 < lam1, s > 0 => q^-s - n^-s < (2^s-1) n^-s strictly). EXACT CLOSED FORM on a
    HYPOTHETICAL lam grid in (n/2, n] with RANDOM ALGEBRAIC mass data; the n/2 lower bound
    is an assumption. Also records the boundary lam = n/2 where equality holds. Not a Yau test."""
    out = []
    rng = np.random.default_rng(seed)
    for n in range(2, 11):
        ok, min_gap, max_eq_err = True, np.inf, 0.0
        for s in (0.5, 1.0, 1.5, 2.0, 3.0):
            ub = (2.0 ** s - 1.0) * n ** (-s)
            max_eq_err = max(max_eq_err, abs((0.5 * n) ** (-s) - n ** (-s) - ub))
            for lam in np.linspace(0.5 * n, n, 21)[1:]:
                mass = rng.uniform(0.1, 5.0)
                q = (lam * mass) / mass
                gap = ub - (q ** (-s) - n ** (-s))
                ok = ok and bool(gap > 0)
                min_gap = min(min_gap, gap)
        out.append({"family": "commutator_zeta_window_strict", "n": n,
                    "method": "EXACT CLOSED FORM + RANDOM ALGEBRAIC DATA (HYPOTHETICAL lam)",
                    "min_strict_gap": float(min_gap), "boundary_equality_err": max_eq_err,
                    "holds": ok})
    return out


def half_window_strict_heat_logdet_checks(seed: int = 28):
    """Iteration 28: Lean `heatExcess_lt_half_window`, `logdet_shift_lt_log_two` and
    `commutator_heat_logdet_strict` (n/2 < lam1, t > 0 => strict heat and log det' ceilings).
    EXACT CLOSED FORM on a HYPOTHETICAL lam grid in (n/2, n] with RANDOM ALGEBRAIC mass data;
    the n/2 lower bound is an assumption. Not a Yau test."""
    out = []
    rng = np.random.default_rng(seed)
    for n in range(2, 11):
        ok, min_heat_gap, min_log_gap = True, np.inf, np.inf
        for lam in np.linspace(0.5 * n, n, 21)[1:]:
            mass = rng.uniform(0.1, 5.0)
            comm = lam * mass
            log_gap = np.log(2.0) - np.log(n * mass / comm)
            ok = ok and bool(log_gap > 0)
            min_log_gap = min(min_log_gap, log_gap)
            for t in (0.05, 0.1, 0.5, 1.0, 2.0):
                q = comm / mass
                ub = np.exp(-t * n / 2) - np.exp(-t * n)
                gap = ub - (np.exp(-t * q) - np.exp(-t * n))
                ok = ok and bool(gap > 0)
                min_heat_gap = min(min_heat_gap, gap)
        out.append({"family": "commutator_heat_logdet_strict", "n": n,
                    "method": "EXACT CLOSED FORM + RANDOM ALGEBRAIC DATA (HYPOTHETICAL lam)",
                    "min_heat_gap": float(min_heat_gap), "min_logdet_gap": float(min_log_gap),
                    "holds": ok})
    return out


def zeta_one_deficit_checks(seed: int = 29):
    """Iteration 29: Lean `zetaExcess_one` and `commutator_zeta_one_deficit`
    (lam^-1 - n^-1 = (n|u|^2 - |[D,u]|^2)/(n |[D,u]|^2)). EXACT CLOSED FORM vs float rpow on a
    HYPOTHETICAL lam grid in (0, n] with RANDOM ALGEBRAIC mass data; lam = n (Clifford tori,
    where lam1 = n is known) must give zero excess. Not a Yau test."""
    out = []
    rng = np.random.default_rng(seed)
    for n in range(2, 11):
        max_err, ok = 0.0, True
        for lam in np.linspace(0.05 * n, n, 40):
            mass = rng.uniform(0.1, 5.0)
            comm = lam * mass
            q = comm / mass
            lhs = q ** (-1.0) - float(n) ** (-1.0)
            rhs = (n * mass - comm) / (n * comm)
            err = abs(lhs - rhs) / max(1.0, abs(lhs))
            max_err = max(max_err, err)
            ok = ok and err < 1e-12 and rhs >= -1e-15
        clifford_zero = abs((n * 1.0 - n * 1.0) / (n * n * 1.0))
        out.append({"family": "commutator_zeta_one_deficit", "n": n,
                    "method": "EXACT CLOSED FORM + RANDOM ALGEBRAIC DATA (HYPOTHETICAL lam)",
                    "max_rel_err": float(max_err), "clifford_lam_eq_n_excess": clifford_zero,
                    "holds": bool(ok and clifford_zero == 0.0)})
    return out


def zeta_two_factor_checks(seed: int = 30):
    """Iteration 30: Lean `zetaExcess_two_factor` and `commutator_zeta_two_factor`
    (lam^-2 - n^-2 = (lam^-1 - n^-1)(|u|^2/|[D,u]|^2 + 1/n)). EXACT CLOSED FORM vs float on a
    HYPOTHETICAL lam grid in (0, n] with RANDOM ALGEBRAIC mass data. Not a Yau test."""
    out = []
    rng = np.random.default_rng(seed)
    for n in range(2, 11):
        max_err, ok = 0.0, True
        for lam in np.linspace(0.05 * n, n, 40):
            mass = rng.uniform(0.1, 5.0)
            comm = lam * mass
            q = comm / mass
            lhs = q ** (-2.0) - float(n) ** (-2.0)
            rhs = (q ** (-1.0) - 1.0 / n) * (mass / comm + 1.0 / n)
            err = abs(lhs - rhs) / max(1.0, abs(lhs))
            max_err = max(max_err, err)
            ok = ok and err < 1e-12
        out.append({"family": "commutator_zeta_two_factor", "n": n,
                    "method": "EXACT CLOSED FORM + RANDOM ALGEBRAIC DATA (HYPOTHETICAL lam)",
                    "max_rel_err": float(max_err), "holds": bool(ok)})
    return out


def zeta_one_gap_sandwich_checks(seed: int = 31):
    """Iteration 31: Lean `zetaExcess_one_gap_sandwich` / `commutator_gap_zeta_one_sandwich`:
    on n/2 <= lam <= n, (n-lam)/n^2 <= delta(1) <= 2(n-lam)/n^2. EXACT CLOSED FORM on a
    HYPOTHETICAL lam grid with RANDOM ALGEBRAIC mass data. Not a Yau test."""
    out = []
    rng = np.random.default_rng(seed)
    for n in range(2, 11):
        ok, min_lo, min_hi = True, np.inf, np.inf
        for lam in np.linspace(n / 2.0, n, 41):
            mass = rng.uniform(0.1, 5.0)
            q = (lam * mass) / mass
            d1 = 1.0 / q - 1.0 / n
            lo, hi = (n - q) / n ** 2, 2.0 * (n - q) / n ** 2
            min_lo, min_hi = min(min_lo, d1 - lo), min(min_hi, hi - d1)
            ok = ok and d1 >= lo - 1e-14 and d1 <= hi + 1e-14
        out.append({"family": "zeta_one_gap_sandwich", "n": n,
                    "method": "EXACT CLOSED FORM + RANDOM ALGEBRAIC DATA (HYPOTHETICAL lam)",
                    "min_lower_slack": float(min_lo), "min_upper_slack": float(min_hi),
                    "holds": bool(ok)})
    return out


def logdet_zeta_one_window_checks(seed: int = 32):
    """Iteration 32: Lean `logdet_shift_zeta_one_sandwich` / `commutator_logdet_zeta_one_window`:
    lam*delta(1) <= log(n/lam) <= n*delta(1); on n/2 <= lam <= n the lower weight is n/2.
    EXACT CLOSED FORM on a HYPOTHETICAL lam grid with RANDOM ALGEBRAIC mass data. Not a Yau test."""
    out = []
    rng = np.random.default_rng(seed)
    for n in range(2, 11):
        ok, min_lo, min_hi = True, np.inf, np.inf
        for lam in np.linspace(n / 2.0, n, 41):
            mass = rng.uniform(0.1, 5.0)
            comm = lam * mass
            q = comm / mass
            d1 = 1.0 / q - 1.0 / n
            ld = np.log(n * mass / comm)
            min_lo, min_hi = min(min_lo, ld - (n / 2.0) * d1), min(min_hi, n * d1 - ld)
            ok = ok and q * d1 <= ld + 1e-14 and (n / 2.0) * d1 <= ld + 1e-14
            ok = ok and ld <= n * d1 + 1e-14
        out.append({"family": "logdet_zeta_one_window", "n": n,
                    "method": "EXACT CLOSED FORM + RANDOM ALGEBRAIC DATA (HYPOTHETICAL lam)",
                    "min_lower_slack": float(min_lo), "min_upper_slack": float(min_hi),
                    "holds": bool(ok)})
    return out


def zeta_two_one_window_checks(seed: int = 33):
    """Iteration 33: Lean `zetaExcess_two_one_window` / `commutator_zeta_two_one_window`:
    n/2 <= lam <= n => (2/n) delta(1) <= delta(2) <= (3/n) delta(1).
    EXACT CLOSED FORM on a HYPOTHETICAL lam grid with RANDOM ALGEBRAIC mass data. Not a Yau test."""
    out = []
    rng = np.random.default_rng(seed)
    for n in range(2, 11):
        ok, min_lo, min_hi = True, np.inf, np.inf
        for lam in np.linspace(n / 2.0, n, 41):
            mass = rng.uniform(0.1, 5.0)
            q = (lam * mass) / mass
            d1 = 1.0 / q - 1.0 / n
            d2 = q ** -2 - float(n) ** -2
            lo, hi = d2 - (2.0 / n) * d1, (3.0 / n) * d1 - d2
            min_lo, min_hi = min(min_lo, lo), min(min_hi, hi)
            ok = ok and lo >= -1e-14 and hi >= -1e-14
        out.append({"family": "zeta_two_one_window", "n": n,
                    "method": "EXACT CLOSED FORM + RANDOM ALGEBRAIC DATA (HYPOTHETICAL lam)",
                    "min_lower_slack": float(min_lo), "min_upper_slack": float(min_hi),
                    "holds": bool(ok)})
    return out


def zeta_two_logdet_window_checks(seed: int = 34):
    """Iteration 34: Lean `zetaExcess_two_logdet_window` / `commutator_zeta_two_logdet_window`:
    n/2 <= lam <= n => (2/n^2) log(n/lam) <= delta(2) <= (6/n^2) log(n/lam).
    EXACT CLOSED FORM on a HYPOTHETICAL lam grid with RANDOM ALGEBRAIC mass data. Not a Yau test."""
    out = []
    rng = np.random.default_rng(seed)
    for n in range(2, 11):
        ok, min_lo, min_hi = True, np.inf, np.inf
        for lam in np.linspace(n / 2.0, n, 41):
            mass = rng.uniform(0.1, 5.0)
            q = (lam * mass) / mass
            L = np.log(n * mass / (q * mass))
            d2 = q ** -2 - float(n) ** -2
            lo, hi = d2 - (2.0 / n ** 2) * L, (6.0 / n ** 2) * L - d2
            min_lo, min_hi = min(min_lo, lo), min(min_hi, hi)
            ok = ok and lo >= -1e-14 and hi >= -1e-14
        out.append({"family": "zeta_two_logdet_window", "n": n,
                    "method": "EXACT CLOSED FORM + RANDOM ALGEBRAIC DATA (HYPOTHETICAL lam)",
                    "min_lower_slack": float(min_lo), "min_upper_slack": float(min_hi),
                    "holds": bool(ok)})
    return out


def zeta_three_one_window_checks(seed: int = 35):
    """Iteration 35: Lean `zetaExcess_three_one_window` / `commutator_zeta_three_one_window`:
    n/2 <= lam <= n => (3/n^2) delta(1) <= delta(3) <= (7/n^2) delta(1).
    EXACT CLOSED FORM on a HYPOTHETICAL lam grid with RANDOM ALGEBRAIC mass data. Not a Yau test."""
    out = []
    rng = np.random.default_rng(seed)
    for n in range(2, 11):
        ok, min_lo, min_hi = True, np.inf, np.inf
        for lam in np.linspace(n / 2.0, n, 41):
            mass = rng.uniform(0.1, 5.0)
            q = (lam * mass) / mass
            d1 = 1.0 / q - 1.0 / n
            d3 = q ** -3 - float(n) ** -3
            lo, hi = d3 - (3.0 / n ** 2) * d1, (7.0 / n ** 2) * d1 - d3
            min_lo, min_hi = min(min_lo, lo), min(min_hi, hi)
            ok = ok and lo >= -1e-14 and hi >= -1e-14
        out.append({"family": "zeta_three_one_window", "n": n,
                    "method": "EXACT CLOSED FORM + RANDOM ALGEBRAIC DATA (HYPOTHETICAL lam)",
                    "min_lower_slack": float(min_lo), "min_upper_slack": float(min_hi),
                    "holds": bool(ok)})
    return out


def zeta_three_two_window_checks(seed: int = 36):
    """Iteration 36: Lean `zetaExcess_three_two_window` / `commutator_zeta_three_two_window`:
    n/2 <= lam <= n => (3/(2n)) delta(2) <= delta(3) <= (7/(3n)) delta(2).
    EXACT CLOSED FORM on a HYPOTHETICAL lam grid with RANDOM ALGEBRAIC mass data. Not a Yau test.
    Also records the ratio delta(3)/delta(2) at lam = n/2 (upper end, tight) and its lam -> n
    limit 3/(2n) (lower end, attained only in the limit)."""
    out = []
    rng = np.random.default_rng(seed)
    for n in range(2, 11):
        ok, min_lo, min_hi = True, np.inf, np.inf
        ratios = []
        for lam in np.linspace(n / 2.0, n, 41)[:-1]:
            mass = rng.uniform(0.1, 5.0)
            q = (lam * mass) / mass
            d2 = q ** -2 - float(n) ** -2
            d3 = q ** -3 - float(n) ** -3
            lo, hi = d3 - (1.5 / n) * d2, (7.0 / (3.0 * n)) * d2 - d3
            min_lo, min_hi = min(min_lo, lo), min(min_hi, hi)
            ok = ok and lo >= -1e-14 and hi >= -1e-14
            ratios.append(n * d3 / d2)
        out.append({"family": "zeta_three_two_window", "n": n,
                    "method": "EXACT CLOSED FORM + RANDOM ALGEBRAIC DATA (HYPOTHETICAL lam)",
                    "min_lower_slack": float(min_lo), "min_upper_slack": float(min_hi),
                    "n_ratio_range": [float(min(ratios)), float(max(ratios))],
                    "holds": bool(ok)})
    return out


def zeta_four_two_window_checks(seed: int = 37):
    """Iteration 37: Lean `zetaExcess_four_factor` / `zetaExcess_four_two_window` /
    `commutator_zeta_four_two_window`: n/2 <= lam <= n => (2/n^2) delta(2) <= delta(4)
    <= (5/n^2) delta(2). EXACT CLOSED FORM on a HYPOTHETICAL lam grid with RANDOM ALGEBRAIC
    mass data. Not a Yau test. Also checks the factorization residual and records the ratio
    n^2 delta(4)/delta(2) (5 at lam = n/2, -> 2 as lam -> n)."""
    out = []
    rng = np.random.default_rng(seed)
    for n in range(2, 11):
        ok, min_lo, min_hi, max_res = True, np.inf, np.inf, 0.0
        ratios = []
        for lam in np.linspace(n / 2.0, n, 41)[:-1]:
            mass = rng.uniform(0.1, 5.0)
            q = (lam * mass) / mass
            d2 = q ** -2 - float(n) ** -2
            d4 = q ** -4 - float(n) ** -4
            max_res = max(max_res, abs(d4 - d2 * (q ** -2 + float(n) ** -2)))
            lo, hi = d4 - (2.0 / n ** 2) * d2, (5.0 / n ** 2) * d2 - d4
            min_lo, min_hi = min(min_lo, lo), min(min_hi, hi)
            ok = ok and lo >= -1e-14 and hi >= -1e-14
            ratios.append(n ** 2 * d4 / d2)
        out.append({"family": "zeta_four_two_window", "n": n,
                    "method": "EXACT CLOSED FORM + RANDOM ALGEBRAIC DATA (HYPOTHETICAL lam)",
                    "min_lower_slack": float(min_lo), "min_upper_slack": float(min_hi),
                    "max_factor_residual": float(max_res),
                    "n2_ratio_range": [float(min(ratios)), float(max(ratios))],
                    "holds": bool(ok)})
    return out


def zeta_four_three_window_checks(seed: int = 38):
    """Iteration 38: Lean `zetaExcess_four_three_window` / `commutator_zeta_four_three_window`:
    n/2 <= lam <= n => (4/(3n)) delta(3) <= delta(4) <= (15/(7n)) delta(3). EXACT CLOSED FORM
    on a HYPOTHETICAL lam grid with RANDOM ALGEBRAIC mass data. Not a Yau test. Records the
    ratio n delta(4)/delta(3) (15/7 at lam = n/2, -> 4/3 as lam -> n)."""
    out = []
    rng = np.random.default_rng(seed)
    for n in range(2, 11):
        ok, min_lo, min_hi = True, np.inf, np.inf
        ratios = []
        for lam in np.linspace(n / 2.0, n, 41)[:-1]:
            mass = rng.uniform(0.1, 5.0)
            q = (lam * mass) / mass
            d3 = q ** -3 - float(n) ** -3
            d4 = q ** -4 - float(n) ** -4
            lo, hi = d4 - (4.0 / (3 * n)) * d3, (15.0 / (7 * n)) * d3 - d4
            min_lo, min_hi = min(min_lo, lo), min(min_hi, hi)
            ok = ok and lo >= -1e-14 and hi >= -1e-14
            ratios.append(n * d4 / d3)
        out.append({"family": "zeta_four_three_window", "n": n,
                    "method": "EXACT CLOSED FORM + RANDOM ALGEBRAIC DATA (HYPOTHETICAL lam)",
                    "min_lower_slack": float(min_lo), "min_upper_slack": float(min_hi),
                    "n_ratio_range": [float(min(ratios)), float(max(ratios))],
                    "holds": bool(ok)})
    return out


def zeta_four_one_window_checks(seed: int = 39):
    """Iteration 39: Lean `zetaExcess_four_one_window` / `commutator_zeta_four_one_window`:
    n/2 <= lam <= n => (4/n^3) delta(1) <= delta(4) <= (15/n^3) delta(1). EXACT CLOSED FORM
    on a HYPOTHETICAL lam grid with RANDOM ALGEBRAIC mass data. Not a Yau test. Records the
    ratio n^3 delta(4)/delta(1) (15 at lam = n/2, -> 4 as lam -> n)."""
    out = []
    rng = np.random.default_rng(seed)
    for n in range(2, 11):
        ok, min_lo, min_hi = True, np.inf, np.inf
        ratios = []
        for lam in np.linspace(n / 2.0, n, 41)[:-1]:
            mass = rng.uniform(0.1, 5.0)
            q = (lam * mass) / mass
            d1 = 1.0 / q - 1.0 / n
            d4 = q ** -4 - float(n) ** -4
            lo, hi = d4 - (4.0 / n ** 3) * d1, (15.0 / n ** 3) * d1 - d4
            min_lo, min_hi = min(min_lo, lo), min(min_hi, hi)
            ok = ok and lo >= -1e-14 and hi >= -1e-14
            ratios.append(n ** 3 * d4 / d1)
        out.append({"family": "zeta_four_one_window", "n": n,
                    "method": "EXACT CLOSED FORM + RANDOM ALGEBRAIC DATA (HYPOTHETICAL lam)",
                    "min_lower_slack": float(min_lo), "min_upper_slack": float(min_hi),
                    "n3_ratio_range": [float(min(ratios)), float(max(ratios))],
                    "holds": bool(ok)})
    return out


def zeta_five_four_window_checks(seed: int = 40):
    """Iteration 40: Lean `zetaExcess_five_four_window` / `commutator_zeta_five_four_window`:
    n/2 <= lam <= n => (5/(4n)) delta(4) <= delta(5) <= (31/(15n)) delta(4). EXACT CLOSED FORM
    on a HYPOTHETICAL lam grid with RANDOM ALGEBRAIC mass data. Not a Yau test. Records the
    ratio n delta(5)/delta(4) (31/15 at lam = n/2, -> 5/4 as lam -> n)."""
    out = []
    rng = np.random.default_rng(seed)
    for n in range(2, 11):
        ok, min_lo, min_hi = True, np.inf, np.inf
        ratios = []
        for lam in np.linspace(n / 2.0, n, 41)[:-1]:
            mass = rng.uniform(0.1, 5.0)
            q = (lam * mass) / mass
            d4 = q ** -4 - float(n) ** -4
            d5 = q ** -5 - float(n) ** -5
            lo, hi = d5 - (5.0 / (4 * n)) * d4, (31.0 / (15 * n)) * d4 - d5
            min_lo, min_hi = min(min_lo, lo), min(min_hi, hi)
            ok = ok and lo >= -1e-14 and hi >= -1e-14
            ratios.append(n * d5 / d4)
        out.append({"family": "zeta_five_four_window", "n": n,
                    "method": "EXACT CLOSED FORM + RANDOM ALGEBRAIC DATA (HYPOTHETICAL lam)",
                    "min_lower_slack": float(min_lo), "min_upper_slack": float(min_hi),
                    "n_ratio_range": [float(min(ratios)), float(max(ratios))],
                    "holds": bool(ok)})
    return out


def zeta_five_one_window_checks(seed: int = 41):
    """Iteration 41: Lean `zetaExcess_five_one_window` / `commutator_zeta_five_one_window`:
    n/2 <= lam <= n => (5/n^4) delta(1) <= delta(5) <= (31/n^4) delta(1). EXACT CLOSED FORM
    on a HYPOTHETICAL lam grid with RANDOM ALGEBRAIC mass data. Not a Yau test. Records the
    ratio n^4 delta(5)/delta(1) (31 at lam = n/2, -> 5 as lam -> n)."""
    out = []
    rng = np.random.default_rng(seed)
    for n in range(2, 11):
        ok, min_lo, min_hi = True, np.inf, np.inf
        ratios = []
        for lam in np.linspace(n / 2.0, n, 41)[:-1]:
            mass = rng.uniform(0.1, 5.0)
            q = (lam * mass) / mass
            d1 = 1.0 / q - 1.0 / n
            d5 = q ** -5 - float(n) ** -5
            lo, hi = d5 - (5.0 / n ** 4) * d1, (31.0 / n ** 4) * d1 - d5
            min_lo, min_hi = min(min_lo, lo), min(min_hi, hi)
            ok = ok and lo >= -1e-14 and hi >= -1e-14
            ratios.append(n ** 4 * d5 / d1)
        out.append({"family": "zeta_five_one_window", "n": n,
                    "method": "EXACT CLOSED FORM + RANDOM ALGEBRAIC DATA (HYPOTHETICAL lam)",
                    "min_lower_slack": float(min_lo), "min_upper_slack": float(min_hi),
                    "n4_ratio_range": [float(min(ratios)), float(max(ratios))],
                    "holds": bool(ok)})
    return out


def zeta_five_two_window_checks(seed: int = 42):
    """Iteration 42: Lean `zetaExcess_five_two_window` / `commutator_zeta_five_two_window`:
    n/2 <= lam <= n => (5/(2n^3)) delta(2) <= delta(5) <= (31/(3n^3)) delta(2). EXACT CLOSED
    FORM on a HYPOTHETICAL lam grid with RANDOM ALGEBRAIC mass data. Not a Yau test. Records
    the ratio n^3 delta(5)/delta(2) (31/3 at lam = n/2, -> 5/2 as lam -> n)."""
    out = []
    rng = np.random.default_rng(seed)
    for n in range(2, 11):
        ok, min_lo, min_hi = True, np.inf, np.inf
        ratios = []
        for lam in np.linspace(n / 2.0, n, 41)[:-1]:
            mass = rng.uniform(0.1, 5.0)
            q = (lam * mass) / mass
            d2 = q ** -2 - float(n) ** -2
            d5 = q ** -5 - float(n) ** -5
            lo, hi = d5 - (5.0 / (2 * n ** 3)) * d2, (31.0 / (3 * n ** 3)) * d2 - d5
            min_lo, min_hi = min(min_lo, lo), min(min_hi, hi)
            ok = ok and lo >= -1e-14 and hi >= -1e-14
            ratios.append(n ** 3 * d5 / d2)
        out.append({"family": "zeta_five_two_window", "n": n,
                    "method": "EXACT CLOSED FORM + RANDOM ALGEBRAIC DATA (HYPOTHETICAL lam)",
                    "min_lower_slack": float(min_lo), "min_upper_slack": float(min_hi),
                    "n3_ratio_range": [float(min(ratios)), float(max(ratios))],
                    "holds": bool(ok)})
    return out


def zeta_five_three_window_checks(seed: int = 43):
    """Iteration 43: Lean `zetaExcess_five_three_window` / `commutator_zeta_five_three_window`:
    n/2 <= lam <= n => (5/(3n^2)) delta(3) <= delta(5) <= (31/(7n^2)) delta(3). EXACT CLOSED
    FORM on a HYPOTHETICAL lam grid with RANDOM ALGEBRAIC mass data. Not a Yau test. Records
    the ratio n^2 delta(5)/delta(3) (31/7 at lam = n/2, -> 5/3 as lam -> n)."""
    out = []
    rng = np.random.default_rng(seed)
    for n in range(2, 11):
        ok, min_lo, min_hi = True, np.inf, np.inf
        ratios = []
        for lam in np.linspace(n / 2.0, n, 41)[:-1]:
            mass = rng.uniform(0.1, 5.0)
            q = (lam * mass) / mass
            d3 = q ** -3 - float(n) ** -3
            d5 = q ** -5 - float(n) ** -5
            lo, hi = d5 - (5.0 / (3 * n ** 2)) * d3, (31.0 / (7 * n ** 2)) * d3 - d5
            min_lo, min_hi = min(min_lo, lo), min(min_hi, hi)
            ok = ok and lo >= -1e-14 and hi >= -1e-14
            ratios.append(n ** 2 * d5 / d3)
        out.append({"family": "zeta_five_three_window", "n": n,
                    "method": "EXACT CLOSED FORM + RANDOM ALGEBRAIC DATA (HYPOTHETICAL lam)",
                    "min_lower_slack": float(min_lo), "min_upper_slack": float(min_hi),
                    "n2_ratio_range": [float(min(ratios)), float(max(ratios))],
                    "holds": bool(ok)})
    return out


def zeta_six_five_window_checks(seed: int = 44):
    """Iteration 44: Lean `zetaExcess_six_five_window` / `commutator_zeta_six_five_window`:
    n/2 <= lam <= n => (6/(5n)) delta(5) <= delta(6) <= (63/(31n)) delta(5). EXACT CLOSED
    FORM on a HYPOTHETICAL lam grid with RANDOM ALGEBRAIC mass data. Not a Yau test. Records
    the ratio n delta(6)/delta(5) (63/31 at lam = n/2, -> 6/5 as lam -> n)."""
    out = []
    rng = np.random.default_rng(seed)
    for n in range(2, 11):
        ok, min_lo, min_hi = True, np.inf, np.inf
        ratios = []
        for lam in np.linspace(n / 2.0, n, 41)[:-1]:
            mass = rng.uniform(0.1, 5.0)
            q = (lam * mass) / mass
            d5 = q ** -5 - float(n) ** -5
            d6 = q ** -6 - float(n) ** -6
            lo, hi = d6 - (6.0 / (5 * n)) * d5, (63.0 / (31 * n)) * d5 - d6
            min_lo, min_hi = min(min_lo, lo), min(min_hi, hi)
            ok = ok and lo >= -1e-14 and hi >= -1e-14
            ratios.append(n * d6 / d5)
        out.append({"family": "zeta_six_five_window", "n": n,
                    "method": "EXACT CLOSED FORM + RANDOM ALGEBRAIC DATA (HYPOTHETICAL lam)",
                    "min_lower_slack": float(min_lo), "min_upper_slack": float(min_hi),
                    "n_ratio_range": [float(min(ratios)), float(max(ratios))],
                    "holds": bool(ok)})
    return out


def zeta_six_one_window_checks(seed: int = 45):
    """Iteration 45: Lean `zetaExcess_six_one_window` / `commutator_zeta_six_one_window`:
    n/2 <= lam <= n => (6/n^5) delta(1) <= delta(6) <= (63/n^5) delta(1). EXACT CLOSED FORM
    on a HYPOTHETICAL lam grid with RANDOM ALGEBRAIC mass data. Not a Yau test. Records the
    ratio n^5 delta(6)/delta(1) (63 at lam = n/2, -> 6 as lam -> n)."""
    out = []
    rng = np.random.default_rng(seed)
    for n in range(2, 11):
        ok, min_lo, min_hi = True, np.inf, np.inf
        ratios = []
        for lam in np.linspace(n / 2.0, n, 41)[:-1]:
            mass = rng.uniform(0.1, 5.0)
            q = (lam * mass) / mass
            d1 = 1.0 / q - 1.0 / n
            d6 = q ** -6 - float(n) ** -6
            lo, hi = d6 - (6.0 / n ** 5) * d1, (63.0 / n ** 5) * d1 - d6
            min_lo, min_hi = min(min_lo, lo), min(min_hi, hi)
            ok = ok and lo >= -1e-14 and hi >= -1e-14
            ratios.append(n ** 5 * d6 / d1)
        out.append({"family": "zeta_six_one_window", "n": n,
                    "method": "EXACT CLOSED FORM + RANDOM ALGEBRAIC DATA (HYPOTHETICAL lam)",
                    "min_lower_slack": float(min_lo), "min_upper_slack": float(min_hi),
                    "n5_ratio_range": [float(min(ratios)), float(max(ratios))],
                    "holds": bool(ok)})
    return out


def zeta_six_two_window_checks(seed: int = 46):
    """Iteration 46: Lean `zetaExcess_six_two_window` / `commutator_zeta_six_two_window`:
    n/2 <= lam <= n => (3/n^4) delta(2) <= delta(6) <= (21/n^4) delta(2). EXACT CLOSED FORM
    on a HYPOTHETICAL lam grid with RANDOM ALGEBRAIC mass data. Not a Yau test. Records the
    ratio n^4 delta(6)/delta(2) (21 at lam = n/2, -> 3 as lam -> n)."""
    out = []
    rng = np.random.default_rng(seed)
    for n in range(2, 11):
        ok, min_lo, min_hi = True, np.inf, np.inf
        ratios = []
        for lam in np.linspace(n / 2.0, n, 41)[:-1]:
            mass = rng.uniform(0.1, 5.0)
            q = (lam * mass) / mass
            d2 = q ** -2 - float(n) ** -2
            d6 = q ** -6 - float(n) ** -6
            lo, hi = d6 - (3.0 / n ** 4) * d2, (21.0 / n ** 4) * d2 - d6
            min_lo, min_hi = min(min_lo, lo), min(min_hi, hi)
            ok = ok and lo >= -1e-14 and hi >= -1e-14
            ratios.append(n ** 4 * d6 / d2)
        out.append({"family": "zeta_six_two_window", "n": n,
                    "method": "EXACT CLOSED FORM + RANDOM ALGEBRAIC DATA (HYPOTHETICAL lam)",
                    "min_lower_slack": float(min_lo), "min_upper_slack": float(min_hi),
                    "n4_ratio_range": [float(min(ratios)), float(max(ratios))],
                    "holds": bool(ok)})
    return out


def heat_anti_lam1_checks(seed: int = 17):
    """Iteration 17: Lean `heatExcess_anti_lam1` / `heatExcess_strict_anti_lam1` (EXACT on a
    HYPOTHETICAL lam <= mu x t grid) and `commutator_heat_le_of_comm_lower` /
    `commutator_heat_lt_of_comm_lower` (assumed c|u|^2 <= |[D,u]|^2; RANDOM ALGEBRAIC DATA)."""
    out = []
    ts = np.linspace(0.0, 3.0, 31)
    grid = np.linspace(0.0, 1.0, 11)
    for n in range(2, 11):
        worst, ok, strict_ok = np.inf, True, True
        for a in grid:
            for b in grid:
                lam, mu = float(a * n), float(b * n)
                if lam > mu:
                    continue
                he_l = np.exp(-ts * lam) - np.exp(-ts * n)
                he_m = np.exp(-ts * mu) - np.exp(-ts * n)
                worst = min(worst, float(np.min(he_l - he_m)))
                ok = ok and bool(np.all(he_m <= he_l + 1e-12))
                if lam < mu:
                    strict_ok = strict_ok and bool(np.all((he_m < he_l)[ts > 0]))
        out.append({"family": "hypothetical_heat_anti_lam1", "n": n,
                    "method": "EXACT CLOSED FORM", "grid": "66 (lam<=mu) x 31 t",
                    "min_slack": worst, "holds": ok, "strict_holds": strict_ok})
    rng = np.random.default_rng(seed)
    for n in range(2, 11):
        worst, ok = np.inf, True
        for _ in range(40):
            l1, m, t = rng.uniform(0.1, n), rng.exponential(1.0) + 1e-3, rng.uniform(0, 3)
            comm = l1 * m
            c = rng.uniform(0.0, comm / m)
            q = comm / m
            he_q = np.exp(-t * q) - np.exp(-t * n)
            he_c = np.exp(-t * c) - np.exp(-t * n)
            worst = min(worst, float(he_c - he_q))
            ok = ok and bool(he_q <= he_c + 1e-12)
        out.append({"family": "commutator_heat_le_of_comm_lower", "n": n,
                    "method": "RANDOM ALGEBRAIC DATA", "samples": 40,
                    "min_slack": float(worst), "holds": bool(ok)})
    return out


def zeta_six_three_window_checks(seed: int = 47):
    """Iteration 47: Lean `zetaExcess_six_three_window` / `commutator_zeta_six_three_window`:
    n/2 <= lam <= n => (2/n^3) delta(3) <= delta(6) <= (9/n^3) delta(3). EXACT CLOSED FORM
    on a HYPOTHETICAL lam grid with RANDOM ALGEBRAIC mass data. Not a Yau test. Records the
    ratio n^3 delta(6)/delta(3) (9 at lam = n/2, -> 2 as lam -> n)."""
    out = []
    rng = np.random.default_rng(seed)
    for n in range(2, 11):
        ok, min_lo, min_hi = True, np.inf, np.inf
        ratios = []
        for lam in np.linspace(n / 2.0, n, 41)[:-1]:
            mass = rng.uniform(0.1, 5.0)
            q = (lam * mass) / mass
            d3 = q ** -3 - float(n) ** -3
            d6 = q ** -6 - float(n) ** -6
            lo, hi = d6 - (2.0 / n ** 3) * d3, (9.0 / n ** 3) * d3 - d6
            min_lo, min_hi = min(min_lo, lo), min(min_hi, hi)
            ok = ok and lo >= -1e-14 and hi >= -1e-14
            ratios.append(n ** 3 * d6 / d3)
        out.append({"family": "zeta_six_three_window", "n": n,
                    "method": "EXACT CLOSED FORM + RANDOM ALGEBRAIC DATA (HYPOTHETICAL lam)",
                    "min_lower_slack": float(min_lo), "min_upper_slack": float(min_hi),
                    "n3_ratio_range": [float(min(ratios)), float(max(ratios))],
                    "holds": bool(ok)})
    return out


def zeta_six_four_window_checks(seed: int = 48):
    """Iteration 48: Lean `zetaExcess_six_four_window` / `commutator_zeta_six_four_window`:
    n/2 <= lam <= n => (3/(2n^2)) delta(4) <= delta(6) <= (21/(5n^2)) delta(4). EXACT CLOSED
    FORM on a HYPOTHETICAL lam grid with RANDOM ALGEBRAIC mass data. Not a Yau test. Records
    the ratio n^2 delta(6)/delta(4) (21/5 at lam = n/2, -> 3/2 as lam -> n)."""
    out = []
    rng = np.random.default_rng(seed)
    for n in range(2, 11):
        ok, min_lo, min_hi = True, np.inf, np.inf
        ratios = []
        for lam in np.linspace(n / 2.0, n, 41)[:-1]:
            mass = rng.uniform(0.1, 5.0)
            q = (lam * mass) / mass
            d4 = q ** -4 - float(n) ** -4
            d6 = q ** -6 - float(n) ** -6
            lo = d6 - (3.0 / (2 * n ** 2)) * d4
            hi = (21.0 / (5 * n ** 2)) * d4 - d6
            min_lo, min_hi = min(min_lo, lo), min(min_hi, hi)
            ok = ok and lo >= -1e-14 and hi >= -1e-14
            ratios.append(n ** 2 * d6 / d4)
        out.append({"family": "zeta_six_four_window", "n": n,
                    "method": "EXACT CLOSED FORM + RANDOM ALGEBRAIC DATA (HYPOTHETICAL lam)",
                    "min_lower_slack": float(min_lo), "min_upper_slack": float(min_hi),
                    "n2_ratio_range": [float(min(ratios)), float(max(ratios))],
                    "holds": bool(ok)})
    return out


def zeta_seven_six_window_checks(seed: int = 49):
    """Iteration 49: Lean `zetaExcess_seven_six_window` / `commutator_zeta_seven_six_window`:
    n/2 <= lam <= n => (7/(6n)) delta(6) <= delta(7) <= (127/(63n)) delta(6). EXACT CLOSED
    FORM on a HYPOTHETICAL lam grid with RANDOM ALGEBRAIC mass data. Not a Yau test. Also
    checks the factorization delta(7) = (1/lam - 1/n) * sum_j lam^-(6-j) n^-j."""
    out = []
    rng = np.random.default_rng(seed)
    for n in range(2, 11):
        ok, min_lo, min_hi, fac_err = True, np.inf, np.inf, 0.0
        ratios = []
        for lam in np.linspace(n / 2.0, n, 41)[:-1]:
            mass = rng.uniform(0.1, 5.0)
            q = (lam * mass) / mass
            d6 = q ** -6 - float(n) ** -6
            d7 = q ** -7 - float(n) ** -7
            a, b = 1.0 / q, 1.0 / n
            fac = (a - b) * sum(a ** (6 - j) * b ** j for j in range(7))
            fac_err = max(fac_err, abs(fac - d7) / max(abs(d7), 1e-300))
            lo = d7 - (7.0 / (6 * n)) * d6
            hi = (127.0 / (63 * n)) * d6 - d7
            min_lo, min_hi = min(min_lo, lo), min(min_hi, hi)
            ok = ok and lo >= -1e-14 and hi >= -1e-14
            ratios.append(n * d7 / d6)
        out.append({"family": "zeta_seven_six_window", "n": n,
                    "method": "EXACT CLOSED FORM + RANDOM ALGEBRAIC DATA (HYPOTHETICAL lam)",
                    "min_lower_slack": float(min_lo), "min_upper_slack": float(min_hi),
                    "factor_rel_err": float(fac_err),
                    "n_ratio_range": [float(min(ratios)), float(max(ratios))],
                    "holds": bool(ok and fac_err < 1e-10)})
    return out


def zeta_eight_seven_window_checks(seed: int = 50):
    """Iteration 50: Lean `zetaExcess_eight_seven_window` / `commutator_zeta_eight_seven_window`:
    n/2 <= lam <= n => (8/(7n)) delta(7) <= delta(8) <= (255/(127n)) delta(7). EXACT CLOSED
    FORM on a HYPOTHETICAL lam grid with RANDOM ALGEBRAIC mass data. Not a Yau test. Also
    checks the factorization delta(8) = (1/lam - 1/n) * sum_j lam^-(7-j) n^-j."""
    out = []
    rng = np.random.default_rng(seed)
    for n in range(2, 11):
        ok, min_lo, min_hi, fac_err = True, np.inf, np.inf, 0.0
        ratios = []
        for lam in np.linspace(n / 2.0, n, 41)[:-1]:
            mass = rng.uniform(0.1, 5.0)
            q = (lam * mass) / mass
            d7 = q ** -7 - float(n) ** -7
            d8 = q ** -8 - float(n) ** -8
            a, b = 1.0 / q, 1.0 / n
            fac = (a - b) * sum(a ** (7 - j) * b ** j for j in range(8))
            fac_err = max(fac_err, abs(fac - d8) / max(abs(d8), 1e-300))
            lo = d8 - (8.0 / (7 * n)) * d7
            hi = (255.0 / (127 * n)) * d7 - d8
            min_lo, min_hi = min(min_lo, lo), min(min_hi, hi)
            ok = ok and lo >= -1e-14 and hi >= -1e-14
            ratios.append(n * d8 / d7)
        out.append({"family": "zeta_eight_seven_window", "n": n,
                    "method": "EXACT CLOSED FORM + RANDOM ALGEBRAIC DATA (HYPOTHETICAL lam)",
                    "min_lower_slack": float(min_lo), "min_upper_slack": float(min_hi),
                    "factor_rel_err": float(fac_err),
                    "n_ratio_range": [float(min(ratios)), float(max(ratios))],
                    "holds": bool(ok and fac_err < 1e-10)})
    return out


def zeta_nine_eight_window_checks(seed: int = 51):
    """Iteration 51: Lean `zetaExcess_nine_eight_window` / `commutator_zeta_nine_eight_window`:
    n/2 <= lam <= n => (9/(8n)) delta(8) <= delta(9) <= (511/(255n)) delta(8). EXACT CLOSED
    FORM on a HYPOTHETICAL lam grid with RANDOM ALGEBRAIC mass data. Not a Yau test. Also
    checks the factorization delta(9) = (1/lam - 1/n) * sum_j lam^-(8-j) n^-j."""
    out = []
    rng = np.random.default_rng(seed)
    for n in range(2, 11):
        ok, min_lo, min_hi, fac_err = True, np.inf, np.inf, 0.0
        ratios = []
        for lam in np.linspace(n / 2.0, n, 41)[:-1]:
            mass = rng.uniform(0.1, 5.0)
            q = (lam * mass) / mass
            d8 = q ** -8 - float(n) ** -8
            d9 = q ** -9 - float(n) ** -9
            a, b = 1.0 / q, 1.0 / n
            fac = (a - b) * sum(a ** (8 - j) * b ** j for j in range(9))
            fac_err = max(fac_err, abs(fac - d9) / max(abs(d9), 1e-300))
            lo = d9 - (9.0 / (8 * n)) * d8
            hi = (511.0 / (255 * n)) * d8 - d9
            min_lo, min_hi = min(min_lo, lo), min(min_hi, hi)
            ok = ok and lo >= -1e-14 and hi >= -1e-14
            ratios.append(n * d9 / d8)
        out.append({"family": "zeta_nine_eight_window", "n": n,
                    "method": "EXACT CLOSED FORM + RANDOM ALGEBRAIC DATA (HYPOTHETICAL lam)",
                    "min_lower_slack": float(min_lo), "min_upper_slack": float(min_hi),
                    "factor_rel_err": float(fac_err),
                    "n_ratio_range": [float(min(ratios)), float(max(ratios))],
                    "holds": bool(ok and fac_err < 1e-10)})
    return out


def zeta_ten_nine_window_checks(seed: int = 52):
    """Iteration 52: Lean `zetaExcess_ten_nine_window` / `commutator_zeta_ten_nine_window`:
    n/2 <= lam <= n => (10/(9n)) delta(9) <= delta(10) <= (1023/(511n)) delta(9). EXACT CLOSED
    FORM on a HYPOTHETICAL lam grid with RANDOM ALGEBRAIC mass data. Not a Yau test. Also
    checks the factorization delta(10) = (1/lam - 1/n) * sum_j lam^-(9-j) n^-j."""
    out = []
    rng = np.random.default_rng(seed)
    for n in range(2, 11):
        ok, min_lo, min_hi, fac_err = True, np.inf, np.inf, 0.0
        ratios = []
        for lam in np.linspace(n / 2.0, n, 41)[:-1]:
            mass = rng.uniform(0.1, 5.0)
            q = (lam * mass) / mass
            d9 = q ** -9 - float(n) ** -9
            d10 = q ** -10 - float(n) ** -10
            a, b = 1.0 / q, 1.0 / n
            fac = (a - b) * sum(a ** (9 - j) * b ** j for j in range(10))
            fac_err = max(fac_err, abs(fac - d10) / max(abs(d10), 1e-300))
            lo = d10 - (10.0 / (9 * n)) * d9
            hi = (1023.0 / (511 * n)) * d9 - d10
            min_lo, min_hi = min(min_lo, lo), min(min_hi, hi)
            ok = ok and lo >= -1e-14 and hi >= -1e-14
            ratios.append(n * d10 / d9)
        out.append({"family": "zeta_ten_nine_window", "n": n,
                    "method": "EXACT CLOSED FORM + RANDOM ALGEBRAIC DATA (HYPOTHETICAL lam)",
                    "min_lower_slack": float(min_lo), "min_upper_slack": float(min_hi),
                    "factor_rel_err": float(fac_err),
                    "n_ratio_range": [float(min(ratios)), float(max(ratios))],
                    "holds": bool(ok and fac_err < 1e-10)})
    return out


def zeta_eleven_ten_window_checks(seed: int = 53):
    """Iteration 53: Lean `zetaExcess_eleven_ten_window` / `commutator_zeta_eleven_ten_window`:
    n/2 <= lam <= n => (11/(10n)) delta(10) <= delta(11) <= (2047/(1023n)) delta(10). EXACT
    CLOSED FORM on a HYPOTHETICAL lam grid with RANDOM ALGEBRAIC mass data. Not a Yau test.
    Also checks delta(11) = (1/lam - 1/n) * sum_j lam^-(10-j) n^-j."""
    out = []
    rng = np.random.default_rng(seed)
    for n in range(2, 11):
        ok, min_lo, min_hi, fac_err = True, np.inf, np.inf, 0.0
        ratios = []
        for lam in np.linspace(n / 2.0, n, 41)[:-1]:
            mass = rng.uniform(0.1, 5.0)
            q = (lam * mass) / mass
            d10 = q ** -10 - float(n) ** -10
            d11 = q ** -11 - float(n) ** -11
            a, b = 1.0 / q, 1.0 / n
            fac = (a - b) * sum(a ** (10 - j) * b ** j for j in range(11))
            fac_err = max(fac_err, abs(fac - d11) / max(abs(d11), 1e-300))
            lo = d11 - (11.0 / (10 * n)) * d10
            hi = (2047.0 / (1023 * n)) * d10 - d11
            min_lo, min_hi = min(min_lo, lo), min(min_hi, hi)
            ok = ok and lo >= -1e-14 and hi >= -1e-14
            ratios.append(n * d11 / d10)
        out.append({"family": "zeta_eleven_ten_window", "n": n,
                    "method": "EXACT CLOSED FORM + RANDOM ALGEBRAIC DATA (HYPOTHETICAL lam)",
                    "min_lower_slack": float(min_lo), "min_upper_slack": float(min_hi),
                    "factor_rel_err": float(fac_err),
                    "n_ratio_range": [float(min(ratios)), float(max(ratios))],
                    "holds": bool(ok and fac_err < 1e-10)})
    return out


def zeta_succ_lower_window_checks(seed: int = 54):
    """Iteration 54: Lean `zetaExcess_succ_lower_window` / `commutator_zeta_succ_lower_window`:
    lam, n > 0, k >= 1 => ((k+1)/(k n)) delta(k) <= delta(k+1). EXACT CLOSED FORM on a
    HYPOTHETICAL lam grid in [0.2n, 3n] (beyond [n/2, n]; the lemma needs only positivity),
    k = 1..30, relative slack. Not a Yau test."""
    out = []
    rng = np.random.default_rng(seed)
    for n in range(2, 11):
        ok, min_rel = True, np.inf
        for k in range(1, 31):
            for lam in np.linspace(0.2 * n, 3.0 * n, 57):
                lam = lam * (1.0 + 1e-3 * rng.uniform(-1, 1))
                u = lam / n  # n^{k+1} * slack / lam^{-(k+1)} scale: k - (k+1)u + u^{k+1}
                bern = k - (k + 1) * u + u ** (k + 1)
                dk = lam ** -k - float(n) ** -k
                dk1 = lam ** -(k + 1) - float(n) ** -(k + 1)
                slack = dk1 - (k + 1.0) / (k * n) * dk
                scale = max(abs(dk1), abs(dk) / n, 1e-300)
                min_rel = min(min_rel, slack / scale)
                ok = ok and bern >= -1e-9 * max(1.0, u ** (k + 1)) and slack >= -1e-12 * scale
        out.append({"family": "zeta_succ_lower_window", "n": n, "k_range": [1, 30],
                    "lam_over_n_range": [0.2, 3.0],
                    "method": "EXACT CLOSED FORM (HYPOTHETICAL lam), BERNOULLI CHECK",
                    "min_rel_slack": float(min_rel), "holds": bool(ok)})
    return out


def zeta_abs_geom_bound_checks():
    """Iteration 487: Lean `zetaExcess_abs_geom_bound` / `commutator_zeta_geom_window`:
    n/2 <= lam <= n => 0 <= delta(k) <= k (2/n)^(k-1) / n. EXACT CLOSED FORM on a
    HYPOTHETICAL lam grid in [n/2, n], k = 0..25; reports max ratio delta(k)/bound.
    Not a Yau test."""
    out = []
    for n in range(2, 11):
        ok, max_ratio = True, 0.0
        for k in range(0, 26):
            bound = k * (2.0 / n) ** max(k - 1, 0) / n
            for lam in np.linspace(0.5 * n, float(n), 101):
                dk = lam ** -k - float(n) ** -k
                ok = ok and -1e-14 <= dk <= bound * (1 + 1e-12) + 1e-300
                if bound > 0:
                    max_ratio = max(max_ratio, dk / bound)
        out.append({"family": "zeta_abs_geom_bound", "n": n, "k_range": [0, 25],
                    "lam_over_n_range": [0.5, 1.0],
                    "method": "EXACT CLOSED FORM (HYPOTHETICAL lam)",
                    "max_ratio_to_bound": float(max_ratio), "holds": bool(ok)})
    return out


def zeta_tsum_checks():
    """Iteration 489: Lean `zetaExcess_hasSum` / `commutator_zeta_hasSum`: for n > 2,
    n/2 <= lam <= n, sum_k delta(k) = 1/(lam-1) - 1/(n-1). Compares a TRUNCATED sum
    (k < 400) with the closed form on a HYPOTHETICAL lam grid. Not a Yau test."""
    out = []
    for n in range(3, 11):
        err = 0.0
        for lam in np.linspace(0.5 * n, float(n), 51):
            part = sum(lam ** -k - float(n) ** -k for k in range(400))
            err = max(err, abs(part - (1 / (lam - 1) - 1 / (n - 1))))
        out.append({"family": "zeta_tsum", "n": n, "lam_over_n_range": [0.5, 1.0],
                    "method": "TRUNCATED SUM k<400 vs CLOSED FORM (HYPOTHETICAL lam)",
                    "max_abs_err": float(err), "holds": bool(err < 1e-9)})
    return out


def zeta_tsum_gap_checks():
    """Iteration 490: Lean `zetaExcess_tsum_gap_bounds` / `commutator_zeta_tsum_gap_bounds`:
    n > 2, n/2 <= lam <= n => (n-lam)/(n-1)^2 <= sum_k delta(k) <= 2(n-lam)/((n-2)(n-1)).
    EXACT CLOSED FORM on a HYPOTHETICAL lam grid; reports bound tightness. Not a Yau test."""
    out = []
    for n in range(3, 11):
        ok, lo_gap, hi_gap = True, np.inf, np.inf
        for lam in np.linspace(0.5 * n, float(n), 51):
            t = (n - lam) / ((lam - 1) * (n - 1))
            lo, hi = (n - lam) / (n - 1) ** 2, 2 * (n - lam) / ((n - 2) * (n - 1))
            ok = ok and lo <= t + 1e-15 and t <= hi + 1e-15
            if lam < n:
                lo_gap, hi_gap = min(lo_gap, t - lo), min(hi_gap, hi - t)
        out.append({"family": "zeta_tsum_gap", "n": n, "lam_over_n_range": [0.5, 1.0],
                    "method": "EXACT CLOSED FORM (HYPOTHETICAL lam)",
                    "min_lower_slack": float(lo_gap), "min_upper_slack": float(hi_gap),
                    "holds": bool(ok)})
    return out


def zeta_tsum_rigidity_checks():
    """Iteration 491: Lean `zetaExcess_tsum_eq_zero_iff` / `zetaExcess_tsum_strictAnti`:
    n > 2, lam >= n/2 => sum_k delta(k) = 0 iff lam = n, strictly decreasing in lam.
    EXACT CLOSED FORM on a HYPOTHETICAL lam grid (incl. lam > n). Not a Yau test."""
    out = []
    for n in range(3, 11):
        lams = np.linspace(0.5 * n, 1.5 * n, 101)
        t = 1.0 / (lams - 1) - 1.0 / (n - 1)
        zero_ok = all((abs(v) < 1e-14) == (abs(l - n) < 1e-12) for l, v in zip(lams, t))
        out.append({"family": "zeta_tsum_rigidity", "n": n, "lam_over_n_range": [0.5, 1.5],
                    "method": "EXACT CLOSED FORM (HYPOTHETICAL lam)",
                    "zero_iff_lam_eq_n": bool(zero_ok),
                    "strictly_decreasing": bool(np.all(np.diff(t) < 0)),
                    "holds": bool(zero_ok and np.all(np.diff(t) < 0))})
    return out


def zeta_tsum_cubic_rigidity_checks():
    """Iteration 500: Lean `zetaExcess_tsum_cubic_rigidity`: on lam >= n/2, the deficit
    g + g^2/(n-1) + g^3/(n-1)^2 - (n-1)^2 S = -g^4/((n-1)^2 (lam-1)) <= 0, zero iff lam = n.
    S from TRUNCATED SUM (K terms); HYPOTHETICAL lam grid. Not a Yau test."""
    out = []
    K = 4000
    k = np.arange(K, dtype=float)
    for n in range(3, 11):
        id_err, max_def, zero_only_at_n = 0.0, -np.inf, True
        for lam in np.linspace(0.5 * n, 1.5 * n, 41):
            S = float(np.sum(lam ** (-k) - float(n) ** (-k)))
            g = n - lam
            d = g + g ** 2 / (n - 1) + g ** 3 / (n - 1) ** 2 - (n - 1) ** 2 * S
            id_err = max(id_err, abs(d + g ** 4 / ((n - 1) ** 2 * (lam - 1))))
            max_def = max(max_def, d)
            if abs(g) > 1e-9 and d >= -1e-12:
                zero_only_at_n = False
        out.append({"family": "zeta_tsum_cubic_rigidity", "n": n,
                    "method": f"TRUNCATED SUM K={K} (HYPOTHETICAL lam)",
                    "deficit_identity_error": id_err, "max_deficit": max_def,
                    "holds": bool(id_err < 1e-8 and max_def <= 1e-9 and zero_only_at_n)})
    return out


def zeta_tsum_remainder_decay_checks():
    """Iteration 506: Lean `zetaExcess_tsum_remainder_geometric_decay`: on n/2 <= lam <= n,
    R_m <= (n-1)^2 S (n/(2(n-1)))^m with R_m the order-m remainder. S from TRUNCATED SUM
    (K terms); HYPOTHETICAL lam grid. Not a Yau test."""
    out = []
    K = 4000
    k = np.arange(K, dtype=float)
    for n in range(3, 11):
        max_ratio = 0.0
        rate = n / (2.0 * (n - 1))
        for lam in np.linspace(0.5 * n, n - 1e-3, 40):
            S = float(np.sum(lam ** (-k) - float(n) ** (-k)))
            g = n - lam
            for m in range(0, 9):
                part = sum(g ** (j + 1) / (n - 1.0) ** j for j in range(m))
                rem = (n - 1) ** 2 * S - part
                bound = (n - 1) ** 2 * S * rate ** m
                if bound > 1e-12:
                    max_ratio = max(max_ratio, rem / bound)
        out.append({"family": "zeta_tsum_remainder_decay", "n": n, "rate": rate,
                    "method": f"TRUNCATED SUM K={K}, m=0..8 (HYPOTHETICAL lam grid)",
                    "max_remainder_over_bound": max_ratio,
                    "holds": bool(max_ratio <= 1 + 1e-9)})
    return out


def zeta_tsum_remainder_step_checks():
    """Iteration 507: Lean `zetaExcess_tsum_remainder_step`: R_{m+1} = R_m (n-lam)/(n-1).
    S from TRUNCATED SUM (K terms); HYPOTHETICAL lam grid. Not a Yau test."""
    out = []
    K = 4000
    k = np.arange(K, dtype=float)
    for n in range(3, 11):
        max_err = 0.0
        for lam in np.linspace(0.5 * n, n - 1e-3, 40):
            S = float(np.sum(lam ** (-k) - float(n) ** (-k)))
            g = n - lam
            rem = [(n - 1) ** 2 * S - sum(g ** (j + 1) / (n - 1.0) ** j for j in range(m))
                   for m in range(0, 9)]
            for m in range(8):
                scale = max(abs(rem[0]), 1e-300)
                max_err = max(max_err, abs(rem[m + 1] - rem[m] * g / (n - 1)) / scale)
        out.append({"family": "zeta_tsum_remainder_step", "n": n,
                    "method": f"TRUNCATED SUM K={K}, m=0..7 (HYPOTHETICAL lam grid)",
                    "max_err_over_R0": max_err, "holds": bool(max_err <= 1e-10)})
    return out


def zeta_tsum_remainder_eq_lower_checks():
    """Iteration 515: Lean `zetaExcess_tsum_remainder_sub_lower` / `_eq_lower_iff`:
    (lam-1)(R_m - L_m) = (n-lam) L_m, L_m = g^(m+1)/(n-1)^m, so R_m = L_m iff lam = n.
    EXACT Fractions on a HYPOTHETICAL rational lam grid in [n/2, n], m = 0..12. Not a Yau test."""
    from fractions import Fraction as Fr
    out = []
    for n in range(3, 11):
        ok = True
        for i in range(21):
            lam = Fr(n, 2) + Fr(n, 2) * Fr(i, 20)
            g = n - lam
            for m in range(13):
                L = g ** (m + 1) / Fr(n - 1) ** m
                R = (n - 1) * L / (lam - 1)
                ok &= (lam - 1) * (R - L) == g * L
                ok &= (R == L) == (lam == n)
        out.append({"family": "zeta_tsum_remainder_eq_lower", "n": n,
                    "method": "EXACT rational closed-form remainder (HYPOTHETICAL lam grid)",
                    "holds": bool(ok)})
    return out


def zeta_tsum_remainder_ratio_checks():
    """Iteration 514: Lean `zetaExcess_tsum_remainder_ratio`: (lam-1) R_m = (n-1) g^(m+1)/(n-1)^m,
    i.e. R_m / lower = (n-1)/(lam-1) independent of m. EXACT Fractions on a HYPOTHETICAL
    rational lam grid in [n/2, n], m = 0..12. Not a Yau test."""
    from fractions import Fraction as Fr
    out = []
    for n in range(3, 11):
        ok = True
        for i in range(21):
            lam = Fr(n, 2) + Fr(n, 2) * Fr(i, 20)
            g = n - lam
            for m in range(13):
                R = (n - 1) * g ** (m + 1) / ((n - 1) ** m * (lam - 1))
                ok &= (lam - 1) * R == (n - 1) * (g ** (m + 1) / Fr(n - 1) ** m)
        out.append({"family": "zeta_tsum_remainder_ratio", "n": n,
                    "method": "EXACT rational closed-form remainder (HYPOTHETICAL lam grid)",
                    "ratio_at_half": float(Fr(n - 1) / (Fr(n, 2) - 1)), "holds": bool(ok)})
    return out


def zeta_tsum_remainder_lower_bound_checks():
    """Iteration 513: Lean `zetaExcess_tsum_remainder_lower_bound`: on n/2 <= lam <= n,
    g^(m+1)/(n-1)^m <= R_m. Closed form R_m in EXACT Fractions on a HYPOTHETICAL rational
    lam grid (incl. lam = n), m = 0..12; reports min R_m/lower over lam < n. Not a Yau test."""
    from fractions import Fraction as Fr
    out = []
    for n in range(3, 11):
        ok, best = True, None
        for i in range(21):
            lam = Fr(n, 2) + Fr(n, 2) * Fr(i, 20)
            g = n - lam
            for m in range(13):
                R = (n - 1) * g ** (m + 1) / ((n - 1) ** m * (lam - 1))
                L = g ** (m + 1) / Fr(n - 1) ** m
                ok &= L <= R
                if g > 0:
                    best = R / L if best is None else min(best, R / L)
        out.append({"family": "zeta_tsum_remainder_lower_bound", "n": n,
                    "method": "EXACT rational closed-form remainder (HYPOTHETICAL lam grid)",
                    "min_R_over_lower": float(best), "holds": bool(ok)})
    return out


def zeta_tsum_remainder_uniform_bound_checks():
    """Iteration 512: Lean `zetaExcess_tsum_remainder_uniform_bound`: on n/2 <= lam <= n,
    R_m <= 2(n-1) g^(m+1)/((n-1)^m (n-2)). Closed form R_m in EXACT Fractions on a
    HYPOTHETICAL rational lam grid, m = 0..12; reports max R_m/bound (1 at lam = n/2).
    Not a Yau test."""
    from fractions import Fraction as Fr
    out = []
    for n in range(3, 11):
        ok, worst = True, Fr(0)
        for i in range(20):
            lam = Fr(n, 2) + Fr(n, 2) * Fr(i, 20)
            g = n - lam
            for m in range(13):
                R = (n - 1) * g ** (m + 1) / ((n - 1) ** m * (lam - 1))
                B = 2 * (n - 1) * g ** (m + 1) / ((n - 1) ** m * (n - 2))
                ok &= R <= B
                worst = max(worst, R / B)
        out.append({"family": "zeta_tsum_remainder_uniform_bound", "n": n,
                    "method": "EXACT rational closed-form remainder (HYPOTHETICAL lam grid)",
                    "max_R_over_bound": float(worst), "holds": bool(ok)})
    return out


def zeta_tsum_remainder_eq_zero_iff_checks():
    """Iteration 511: Lean `zetaExcess_tsum_remainder_eq_zero_iff`: R_m = 0 <-> lam = n on
    n/2 <= lam <= n. Closed form R_m = (n-1) g^(m+1)/((n-1)^m (lam-1)) in EXACT Fractions on a
    HYPOTHETICAL rational lam grid incl. lam = n, m = 0..12. Not a Yau test."""
    from fractions import Fraction as Fr
    out = []
    for n in range(3, 11):
        ok, cnt = True, 0
        for i in range(21):
            lam = Fr(n, 2) + Fr(n, 2) * Fr(i, 20)
            g = n - lam
            for m in range(13):
                R = (n - 1) * g ** (m + 1) / ((n - 1) ** m * (lam - 1))
                ok &= ((R == 0) == (lam == n))
                cnt += 1
        out.append({"family": "zeta_tsum_remainder_eq_zero_iff", "n": n,
                    "method": "EXACT rational closed-form remainder (HYPOTHETICAL lam grid)",
                    "cases": cnt, "holds": bool(ok)})
    return out


def zeta_tsum_remainder_tendsto_zero_checks():
    """Iteration 510: Lean `zetaExcess_tsum_remainder_tendsto_zero`: R_m -> 0 on
    n/2 <= lam <= n. R_m = (n-1)^2 T - sum_{j<m} g^(j+1)/(n-1)^j computed by DIRECT partial
    sums, with T = g/((lam-1)(n-1)) the closed-form tsum; HYPOTHETICAL lam grid incl. lam = n.
    Reports max |R_80|/R_0 (expected <= (n/(2(n-1)))^80). Not a Yau test."""
    out = []
    for n in range(3, 11):
        worst = 0.0
        for lam in np.linspace(0.5 * n, n, 41):
            g = n - lam
            T = g / ((lam - 1) * (n - 1))
            R0 = (n - 1) ** 2 * T
            part = sum(g ** (j + 1) / (n - 1.0) ** j for j in range(80))
            if R0 > 0:
                worst = max(worst, abs(R0 - part) / R0)
        out.append({"family": "zeta_tsum_remainder_tendsto_zero", "n": n,
                    "method": "DIRECT partial sums to m = 80 vs closed-form tsum "
                              "(HYPOTHETICAL lam grid, float64)",
                    "max_rel_R80": worst, "holds": bool(worst < 1e-9)})
    return out


def zeta_tsum_remainder_strictAnti_checks():
    """Iteration 509: Lean `zetaExcess_tsum_remainder_strictAnti`: m -> R_m strictly antitone
    on n/2 <= lam < n. Checks R_m' < R_m for ALL pairs m < m' in 0..20, using the CLOSED FORM
    (n-1) g^(m+1) / ((n-1)^m (lam-1)); HYPOTHETICAL lam grid. Not a Yau test."""
    out = []
    for n in range(3, 11):
        ok, pairs = True, 0
        for lam in np.linspace(0.5 * n, n - 1e-3, 40):
            g = n - lam
            rem = [(n - 1) * g ** (m + 1) / ((n - 1.0) ** m * (lam - 1)) for m in range(21)]
            for m in range(21):
                for mp in range(m + 1, 21):
                    pairs += 1
                    ok = ok and rem[mp] < rem[m]
        out.append({"family": "zeta_tsum_remainder_strictAnti", "n": n,
                    "method": "CLOSED FORM remainder, all pairs m<m' in 0..20 "
                              "(HYPOTHETICAL lam grid)",
                    "pairs_checked": pairs, "holds": bool(ok)})
    return out


def zeta_tsum_remainder_strict_decrease_checks():
    """Iteration 508: Lean `zetaExcess_tsum_remainder_strict_decrease`: R_(m+1) < R_m on
    n/2 <= lam < n. Remainders from the CLOSED FORM (n-1) g^(m+1) / ((n-1)^m (lam-1)) of
    `zetaExcess_tsum_allorder_remainder` (avoids truncation cancellation); HYPOTHETICAL lam
    grid. Not a Yau test."""
    out = []
    for n in range(3, 11):
        max_ratio = 0.0
        for lam in np.linspace(0.5 * n, n - 1e-3, 40):
            g = n - lam
            rem = [(n - 1) * g ** (m + 1) / ((n - 1.0) ** m * (lam - 1)) for m in range(10)]
            for m in range(9):
                max_ratio = max(max_ratio, rem[m + 1] / rem[m])
        out.append({"family": "zeta_tsum_remainder_strict_decrease", "n": n,
                    "method": "CLOSED FORM remainder, m=0..9 (HYPOTHETICAL lam grid)",
                    "max_ratio_R_next_over_R": max_ratio, "holds": bool(max_ratio < 1.0)})
    return out


def zeta_tsum_allorder_rigidity_checks():
    """Iteration 505: Lean `zetaExcess_tsum_allorder_rigidity`: on n/2 <= lam <= n the
    order-m remainder (n-1)^2 S - sum_{j<m} g^{j+1}/(n-1)^j is > 0 for lam < n, so saturation
    forces lam = n. S from TRUNCATED SUM (K terms); HYPOTHETICAL lam grid. Not a Yau test."""
    out = []
    K = 4000
    k = np.arange(K, dtype=float)
    for n in range(3, 11):
        min_rem, max_err = np.inf, 0.0
        for lam in np.linspace(0.5 * n, n - 1e-3, 40):
            S = float(np.sum(lam ** (-k) - float(n) ** (-k)))
            g = n - lam
            for m in range(0, 9):
                part = sum(g ** (j + 1) / (n - 1.0) ** j for j in range(m))
                exact = (n - 1) * g ** (m + 1) / ((n - 1.0) ** m * (lam - 1))
                min_rem = min(min_rem, exact)
                err = abs((n - 1) ** 2 * S - part - exact) / max(1.0, (n - 1) ** 2 * S)
                max_err = max(max_err, err)
        out.append({"family": "zeta_tsum_allorder_rigidity", "n": n,
                    "method": f"TRUNCATED SUM K={K}, m=0..8 (HYPOTHETICAL lam < n); "
                              "sign from exact closed-form remainder",
                    "min_remainder_lam_lt_n": float(min_rem), "max_rel_error": max_err,
                    "holds": bool(min_rem > 0 and max_err < 1e-10)})
    return out


def zeta_tsum_geometric_hasSum_checks():
    """Iteration 504: Lean `zetaExcess_tsum_geometric_hasSum`: on n/2 <= lam <= n,
    sum_{j>=0} g^{j+1}/(n-1)^j = (n-1)^2 S, g = n-lam. Series truncated at J = 400 terms;
    S from TRUNCATED SUM (K terms); HYPOTHETICAL lam grid. Not a Yau test."""
    out = []
    K, J = 4000, 400
    k = np.arange(K, dtype=float)
    j = np.arange(J, dtype=float)
    for n in range(3, 11):
        max_err = 0.0
        for lam in np.linspace(0.5 * n, float(n), 41):
            S = float(np.sum(lam ** (-k) - float(n) ** (-k)))
            g = n - lam
            series = float(np.sum(g * (g / (n - 1.0)) ** j))
            target = (n - 1) ** 2 * S
            max_err = max(max_err, abs(series - target) / max(1.0, abs(target)))
        out.append({"family": "zeta_tsum_geometric_hasSum", "n": n,
                    "method": f"TRUNCATED SERIES J={J}, TRUNCATED SUM K={K} (HYPOTHETICAL lam)",
                    "max_rel_error": max_err, "holds": bool(max_err < 1e-8)})
    return out


def zeta_tsum_allorder_lower_checks():
    """Iteration 503: Lean `zetaExcess_tsum_allorder_remainder` / `_allorder_lower`:
    (n-1)^2 S - sum_{j<m} g^{j+1}/(n-1)^j = (n-1) g^{m+1}/((n-1)^m (lam-1)), g = n-lam,
    lam >= n/2, every m; on n/2 <= lam <= n the remainder is >= 0. m = 0..12 tested.
    S from TRUNCATED SUM (K terms); HYPOTHETICAL lam grid. Not a Yau test."""
    out = []
    K = 4000
    k = np.arange(K, dtype=float)
    for n in range(3, 11):
        id_err, min_rem = 0.0, np.inf
        for lam in np.linspace(0.5 * n, 1.5 * n, 41):
            S = float(np.sum(lam ** (-k) - float(n) ** (-k)))
            g = n - lam
            for m in range(13):
                part = sum(g ** (j + 1) / (n - 1) ** j for j in range(m))
                rem = (n - 1) ** 2 * S - part
                exact = (n - 1) * g ** (m + 1) / ((n - 1) ** m * (lam - 1))
                id_err = max(id_err, abs(rem - exact) / max(1.0, abs(exact)))
                if lam <= n + 1e-12:
                    min_rem = min(min_rem, rem)
        out.append({"family": "zeta_tsum_allorder_lower", "n": n, "orders": "m=0..12",
                    "method": f"TRUNCATED SUM K={K} (HYPOTHETICAL lam)",
                    "remainder_identity_rel_error": id_err, "min_remainder": min_rem,
                    "holds": bool(id_err < 1e-8 and min_rem >= -1e-9)})
    return out


def zeta_tsum_quintic_lower_checks():
    """Iteration 502: Lean `zetaExcess_tsum_quintic_remainder` / `_quintic_lower`:
    (n-1)^2 S - g - g^2/(n-1) - g^3/(n-1)^2 - g^4/(n-1)^3 = g^5/((n-1)^3(lam-1)),
    g = n-lam, lam >= n/2; on n/2 <= lam <= n the remainder is >= g^5/(n-1)^4.
    S from TRUNCATED SUM (K terms); HYPOTHETICAL lam grid. Not a Yau test."""
    out = []
    K = 4000
    k = np.arange(K, dtype=float)
    for n in range(3, 11):
        id_err, min_slack = 0.0, np.inf
        for lam in np.linspace(0.5 * n, 1.5 * n, 41):
            S = float(np.sum(lam ** (-k) - float(n) ** (-k)))
            g = n - lam
            rem = ((n - 1) ** 2 * S - g - g ** 2 / (n - 1) - g ** 3 / (n - 1) ** 2
                   - g ** 4 / (n - 1) ** 3)
            id_err = max(id_err, abs(rem - g ** 5 / ((n - 1) ** 3 * (lam - 1))))
            if lam <= n + 1e-12:
                min_slack = min(min_slack, rem - g ** 5 / (n - 1) ** 4)
        out.append({"family": "zeta_tsum_quintic_lower", "n": n,
                    "method": f"TRUNCATED SUM K={K} (HYPOTHETICAL lam)",
                    "remainder_identity_error": id_err, "min_slack": min_slack,
                    "holds": bool(id_err < 1e-8 and min_slack >= -1e-9)})
    return out


def zeta_tsum_quartic_lower_checks():
    """Iteration 501: Lean `zetaExcess_tsum_quartic_remainder` / `_quartic_lower`:
    (n-1)^2 S - g - g^2/(n-1) - g^3/(n-1)^2 = g^4/((n-1)^2(lam-1)), g = n-lam, lam >= n/2,
    and on n/2 <= lam <= n the remainder is >= g^4/(n-1)^3. S from TRUNCATED SUM (K terms);
    HYPOTHETICAL lam grid. Not a Yau test."""
    out = []
    K = 4000
    k = np.arange(K, dtype=float)
    for n in range(3, 11):
        id_err, min_slack = 0.0, np.inf
        for lam in np.linspace(0.5 * n, 1.5 * n, 41):
            S = float(np.sum(lam ** (-k) - float(n) ** (-k)))
            g = n - lam
            rem = (n - 1) ** 2 * S - g - g ** 2 / (n - 1) - g ** 3 / (n - 1) ** 2
            id_err = max(id_err, abs(rem - g ** 4 / ((n - 1) ** 2 * (lam - 1))))
            if lam <= n + 1e-12:
                min_slack = min(min_slack, rem - g ** 4 / (n - 1) ** 3)
        out.append({"family": "zeta_tsum_quartic_lower", "n": n,
                    "method": f"TRUNCATED SUM K={K} (HYPOTHETICAL lam)",
                    "remainder_identity_error": id_err, "min_slack": min_slack,
                    "holds": bool(id_err < 1e-8 and min_slack >= -1e-9)})
    return out


def zeta_tsum_cubic_lower_checks():
    """Iteration 499: Lean `zetaExcess_tsum_cubic_remainder` / `_cubic_lower`:
    (n-1)^2 S - g - g^2/(n-1) = g^3/((n-1)(lam-1)), g = n-lam, lam >= n/2, and on
    n/2 <= lam <= n: g + g^2/(n-1) + g^3/(n-1)^2 <= (n-1)^2 S. S from TRUNCATED SUM
    (K terms); HYPOTHETICAL lam grid. Not a Yau test."""
    out = []
    K = 4000
    k = np.arange(K, dtype=float)
    for n in range(3, 11):
        id_err, min_slack = 0.0, np.inf
        for lam in np.linspace(0.5 * n, 1.5 * n, 41):
            S = float(np.sum(lam ** (-k) - float(n) ** (-k)))
            g = n - lam
            rem = (n - 1) ** 2 * S - g - g ** 2 / (n - 1)
            id_err = max(id_err, abs(rem - g ** 3 / ((n - 1) * (lam - 1))))
            if lam <= n + 1e-12:
                min_slack = min(min_slack, rem - g ** 3 / (n - 1) ** 2)
        out.append({"family": "zeta_tsum_cubic_lower", "n": n,
                    "method": f"TRUNCATED SUM K={K} (HYPOTHETICAL lam)",
                    "remainder_identity_error": id_err, "min_slack": min_slack,
                    "holds": bool(id_err < 1e-8 and min_slack >= -1e-9)})
    return out


def zeta_tsum_quadratic_lower_checks():
    """Iteration 498: Lean `zetaExcess_tsum_quadratic_remainder` / `_quadratic_lower`:
    (n-1)^2 S - (n-lam) = (n-lam)^2/(lam-1) for lam >= n/2, and on n/2 <= lam <= n
    (n-lam) + (n-lam)^2/(n-1) <= (n-1)^2 S. S from TRUNCATED SUM (K terms);
    HYPOTHETICAL lam grid. Not a Yau test."""
    out = []
    K = 4000
    k = np.arange(K, dtype=float)
    for n in range(3, 11):
        id_err, min_slack = 0.0, np.inf
        for lam in np.linspace(0.5 * n, 1.5 * n, 41):
            S = float(np.sum(lam ** (-k) - float(n) ** (-k)))
            rem = (n - 1) ** 2 * S - (n - lam)
            id_err = max(id_err, abs(rem - (n - lam) ** 2 / (lam - 1)))
            if lam <= n + 1e-12:
                min_slack = min(min_slack, rem - (n - lam) ** 2 / (n - 1))
        out.append({"family": "zeta_tsum_quadratic_lower", "n": n,
                    "method": f"TRUNCATED SUM K={K} (HYPOTHETICAL lam)",
                    "remainder_identity_error": id_err, "min_slack": min_slack,
                    "holds": bool(id_err < 1e-8 and min_slack >= -1e-9)})
    return out


def zeta_tsum_quadratic_rigidity_checks():
    """Iteration 497: Lean `zetaExcess_tsum_quadratic_rigidity`: n > 2, lam > n/2, quadratic
    bound saturated => lam = n. Checks the saturation defect
    (n-lam) + 2(n-lam)^2/(n-2) - (n-1)^2 S vanishes on (n/2, 1.5n] only at lam = n.
    S from TRUNCATED SUM (K terms); HYPOTHETICAL lam grid. Not a Yau test."""
    out = []
    K = 4000
    k = np.arange(K, dtype=float)
    for n in range(3, 11):
        zeros = []
        for lam in np.linspace(0.5 * n, 1.5 * n, 41)[1:]:
            S = float(np.sum(lam ** (-k) - float(n) ** (-k)))
            defect = (n - lam) + 2 * (n - lam) ** 2 / (n - 2) - (n - 1) ** 2 * S
            if abs(defect) < 1e-9:
                zeros.append(float(lam))
        out.append({"family": "zeta_tsum_quadratic_rigidity", "n": n,
                    "method": f"TRUNCATED SUM K={K} (HYPOTHETICAL lam)",
                    "saturation_points": zeros,
                    "holds": bool(all(abs(z - n) < 1e-9 for z in zeros))})
    return out


def zeta_tsum_quadratic_upper_checks():
    """Iteration 496: Lean `zetaExcess_tsum_quadratic_upper`: n > 2, lam >= n/2 =>
    (n-1)^2 S <= (n-lam) + 2(n-lam)^2/(n-2), equality at lam = n/2 (and lam = n).
    S from TRUNCATED SUM (K terms); HYPOTHETICAL lam grid. Not a Yau test."""
    out = []
    K = 4000
    k = np.arange(K, dtype=float)
    for n in range(3, 11):
        min_slack, eq_err = np.inf, 0.0
        for lam in np.linspace(0.5 * n, 1.5 * n, 41):
            S = float(np.sum(lam ** (-k) - float(n) ** (-k)))
            slack = (n - lam) + 2 * (n - lam) ** 2 / (n - 2) - (n - 1) ** 2 * S
            min_slack = min(min_slack, slack)
            if abs(lam - 0.5 * n) < 1e-12:
                eq_err = abs(slack)
        out.append({"family": "zeta_tsum_quadratic_upper", "n": n,
                    "method": f"TRUNCATED SUM K={K} (HYPOTHETICAL lam)",
                    "min_slack": min_slack, "equality_error_half": eq_err,
                    "holds": bool(min_slack >= -1e-9)})
    return out


def zeta_tsum_linear_gap_checks():
    """Iteration 495: Lean `zetaExcess_tsum_linear_gap`: n > 2, lam >= n/2 =>
    n - lam <= (n-1)^2 S, slack (n-lam)^2/(lam-1). S from TRUNCATED SUM (K terms);
    HYPOTHETICAL lam grid. Not a Yau test."""
    out = []
    K = 4000
    k = np.arange(K, dtype=float)
    for n in range(3, 11):
        min_slack, max_err = np.inf, 0.0
        for lam in np.linspace(0.5 * n, 1.5 * n, 41):
            S = float(np.sum(lam ** (-k) - float(n) ** (-k)))
            slack = (n - 1) ** 2 * S - (n - lam)
            min_slack = min(min_slack, slack)
            max_err = max(max_err, abs(slack - (n - lam) ** 2 / (lam - 1)))
        out.append({"family": "zeta_tsum_linear_gap", "n": n,
                    "method": f"TRUNCATED SUM K={K} (HYPOTHETICAL lam)",
                    "min_slack": min_slack, "max_slack_identity_error": max_err,
                    "holds": bool(min_slack >= -1e-9)})
    return out


def zeta_tsum_le_half_window_checks():
    """Iteration 494: Lean `zetaExcess_tsum_le_half_window`: n > 2, lam >= n/2 =>
    S = sum_k delta(k) <= n/((n-2)(n-1)), equality at lam = n/2. S from TRUNCATED SUM (K terms);
    HYPOTHETICAL lam grid. Not a Yau test."""
    out = []
    K = 4000
    k = np.arange(K, dtype=float)
    for n in range(3, 11):
        bound = n / ((n - 2) * (n - 1))
        Ss = [float(np.sum(lam ** (-k) - float(n) ** (-k)))
              for lam in np.linspace(0.5 * n, 1.5 * n, 41)]
        out.append({"family": "zeta_tsum_le_half_window", "n": n, "bound": bound,
                    "method": f"TRUNCATED SUM K={K} (HYPOTHETICAL lam)",
                    "max_S": max(Ss), "equality_error": abs(Ss[0] - bound),
                    "holds": bool(max(Ss) <= bound + 1e-9)})
    return out


def zeta_tsum_gap_formula_checks():
    """Iteration 493: Lean `zetaExcess_tsum_gap_formula`: n > 2, lam >= n/2, S = sum_k delta(k)
    => n - lam = (n-1)^2 S / (1 + (n-1) S). S from TRUNCATED SUM (K terms);
    HYPOTHETICAL lam grid. Not a Yau test."""
    out = []
    K = 4000
    k = np.arange(K, dtype=float)
    for n in range(3, 11):
        errs = []
        for lam in np.linspace(0.5 * n, 1.5 * n, 41):
            S = float(np.sum(lam ** (-k) - float(n) ** (-k)))
            errs.append(abs((n - 1) ** 2 * S / (1.0 + (n - 1) * S) - (n - lam)))
        out.append({"family": "zeta_tsum_gap_formula", "n": n, "lam_over_n_range": [0.5, 1.5],
                    "method": f"TRUNCATED SUM K={K} (HYPOTHETICAL lam)",
                    "max_gap_error": max(errs), "holds": bool(max(errs) < 1e-9)})
    return out


def zeta_tsum_inversion_checks():
    """Iteration 492: Lean `zetaExcess_tsum_inversion`: n > 2, lam >= n/2, S = sum_k delta(k)
    => lam = 1 + (n-1)/(1 + (n-1) S). S from TRUNCATED SUM (K terms) + exact tail check;
    HYPOTHETICAL lam grid. Not a Yau test."""
    out = []
    K = 4000
    for n in range(3, 11):
        lams = np.linspace(0.5 * n, 1.5 * n, 41)
        k = np.arange(K, dtype=float)
        errs = []
        for lam in lams:
            S_trunc = float(np.sum(lam ** (-k) - float(n) ** (-k)))
            rec = 1.0 + (n - 1) / (1.0 + (n - 1) * S_trunc)
            errs.append(abs(rec - lam))
        out.append({"family": "zeta_tsum_inversion", "n": n, "lam_over_n_range": [0.5, 1.5],
                    "method": f"TRUNCATED SUM K={K} (HYPOTHETICAL lam)",
                    "max_recovery_error": max(errs), "holds": bool(max(errs) < 1e-9)})
    return out


def zeta_decay_checks():
    """Iteration 488: Lean `zetaExcess_tendsto_zero` / `commutator_zeta_tendsto_zero`:
    n > 2, n/2 <= lam <= n => delta(k) -> 0. EXACT CLOSED FORM on a HYPOTHETICAL lam grid;
    reports max_lam delta(k) at k = 10, 40, 80 (n = 2 excluded: lam = 1 gives delta -> 1).
    Not a Yau test."""
    out = []
    for n in range(3, 11):
        lams = np.linspace(0.5 * n, float(n), 101)
        sup = {k: float(max(lam ** -k - float(n) ** -k for lam in lams)) for k in (10, 40, 80)}
        ok = sup[80] <= 80 * (2.0 / n) ** 79 / n * (1 + 1e-12) and sup[80] < sup[10]
        out.append({"family": "zeta_decay", "n": n, "lam_over_n_range": [0.5, 1.0],
                    "method": "EXACT CLOSED FORM (HYPOTHETICAL lam)",
                    "sup_delta": {str(k): v for k, v in sup.items()}, "holds": bool(ok)})
    return out


def zeta_tsum_remainder_eq_uniform_checks():
    """Iteration 516: Lean `zetaExcess_tsum_remainder_eq_uniform_iff`: with
    U_m = 2(n-1) g^(m+1)/((n-1)^m (n-2)), R_m = U_m iff lam = n/2 or lam = n.
    EXACT Fractions on a HYPOTHETICAL rational lam grid in [n/2, n], m = 0..12. Not a Yau test."""
    from fractions import Fraction as Fr
    out = []
    for n in range(3, 11):
        ok = True
        for i in range(21):
            lam = Fr(n, 2) + Fr(n, 2) * Fr(i, 20)
            g = n - lam
            for m in range(13):
                R = (n - 1) * g ** (m + 1) / (Fr(n - 1) ** m * (lam - 1))
                U = 2 * (n - 1) * g ** (m + 1) / (Fr(n - 1) ** m * (n - 2))
                ok &= R <= U
                ok &= (R == U) == (lam == Fr(n, 2) or lam == n)
        out.append({"family": "zeta_tsum_remainder_eq_uniform", "n": n,
                    "method": "EXACT rational closed-form remainder (HYPOTHETICAL lam grid)",
                    "holds": bool(ok)})
    return out


def zeta_tsum_remainder_antitone_checks():
    """Iteration 517: Lean `zetaExcess_tsum_remainder_antitone`: R_m(mu) <= R_m(lam) for
    n/2 <= lam <= mu <= n. EXACT Fractions on a HYPOTHETICAL rational grid, m = 0..12.
    Not a Yau test."""
    from fractions import Fraction as Fr
    out = []
    for n in range(3, 11):
        ok = True
        grid = [Fr(n, 2) + Fr(n, 2) * Fr(i, 20) for i in range(21)]
        for m in range(13):
            R = [(n - 1) * (n - x) ** (m + 1) / (Fr(n - 1) ** m * (x - 1)) for x in grid]
            ok &= all(R[i + 1] <= R[i] for i in range(20))
        out.append({"family": "zeta_tsum_remainder_antitone", "n": n,
                    "method": "EXACT rational closed-form remainder (HYPOTHETICAL lam grid)",
                    "holds": bool(ok)})
    return out


def zeta_tsum_remainder_strict_antitone_checks():
    """Iteration 518: Lean `zetaExcess_tsum_remainder_strictAnti_lam`: R_m(mu) < R_m(lam) for
    n/2 <= lam < mu <= n. EXACT Fractions on a HYPOTHETICAL rational grid, m = 0..12.
    Not a Yau test."""
    from fractions import Fraction as Fr
    out = []
    for n in range(3, 11):
        ok = True
        grid = [Fr(n, 2) + Fr(n, 2) * Fr(i, 20) for i in range(21)]
        for m in range(13):
            R = [(n - 1) * (n - x) ** (m + 1) / (Fr(n - 1) ** m * (x - 1)) for x in grid]
            ok &= all(R[j] < R[i] for i in range(21) for j in range(i + 1, 21))
        out.append({"family": "zeta_tsum_remainder_strict_antitone", "n": n,
                    "method": "EXACT rational closed-form remainder (HYPOTHETICAL lam grid)",
                    "holds": bool(ok)})
    return out


def zeta_tsum_remainder_lt_iff_checks():
    """Iteration 520: Lean `zetaExcess_tsum_remainder_lt_iff`: on [n/2, n],
    R_m(lam) < R_m(mu) <=> mu < lam. EXACT Fractions over all grid pairs, m = 0..12.
    HYPOTHETICAL rational lam grid. Not a Yau test."""
    from fractions import Fraction as Fr
    out = []
    for n in range(3, 11):
        ok = True
        grid = [Fr(n, 2) + Fr(n, 2) * Fr(i, 20) for i in range(21)]
        for m in range(13):
            R = [(n - 1) * (n - x) ** (m + 1) / (Fr(n - 1) ** m * (x - 1)) for x in grid]
            for i, a in enumerate(grid):
                for j, b in enumerate(grid):
                    ok &= (R[i] < R[j]) == (b < a)
        out.append({"family": "zeta_tsum_remainder_lt_iff", "n": n,
                    "method": "EXACT rational closed-form remainder (HYPOTHETICAL lam grid)",
                    "holds": bool(ok)})
    return out


def zeta_tsum_remainder_le_iff_checks():
    """Iteration 521: Lean `zetaExcess_tsum_remainder_le_iff` and
    `commutator_zeta_remainder_lt_iff`: on [n/2, n], R_m(lam) <= R_m(mu) <=> mu <= lam.
    EXACT Fractions over all grid pairs (incl. diagonal), m = 0..12.
    HYPOTHETICAL rational lam grid. Not a Yau test."""
    from fractions import Fraction as Fr
    out = []
    for n in range(3, 11):
        ok = True
        grid = [Fr(n, 2) + Fr(n, 2) * Fr(i, 20) for i in range(21)]
        for m in range(13):
            R = [(n - 1) * (n - x) ** (m + 1) / (Fr(n - 1) ** m * (x - 1)) for x in grid]
            for i, a in enumerate(grid):
                for j, b in enumerate(grid):
                    ok &= (R[i] <= R[j]) == (b <= a)
        out.append({"family": "zeta_tsum_remainder_le_iff", "n": n,
                    "method": "EXACT rational closed-form remainder (HYPOTHETICAL lam grid)",
                    "holds": bool(ok)})
    return out


def zeta_tsum_remainder_connes_le_iff_checks():
    """Iteration 522: Lean `commutator_zeta_remainder_le_iff` and
    `zetaExcess_tsum_remainder_injOn`. HYPOTHETICAL eigendata: mass M_i > 0 and commutator
    energy C_i = lam_i * M_i (Rayleigh identity assumed), lam on a 41-point rational grid in
    [n/2, n]. EXACT Fractions, m = 0..12: R_m(C_E/M_E) <= R_m(C_F/M_F) <=> lam_F <= lam_E,
    and distinct lam give distinct R_m. Not a Yau test."""
    from fractions import Fraction as Fr
    out = []
    for n in range(3, 11):
        ok = True
        grid = [Fr(n, 2) + Fr(n, 2) * Fr(i, 40) for i in range(41)]
        mass = [Fr(3 + (7 * i) % 11, 5) for i in range(41)]
        energy = [x * M for x, M in zip(grid, mass)]
        for m in range(13):
            q = [C / M for C, M in zip(energy, mass)]
            R = [(n - 1) * (n - x) ** (m + 1) / (Fr(n - 1) ** m * (x - 1)) for x in q]
            ok &= len(set(R)) == len(grid)
            for i, a in enumerate(grid):
                for j, b in enumerate(grid):
                    ok &= (R[i] <= R[j]) == (b <= a)
        out.append({"family": "zeta_tsum_remainder_connes_le_iff", "n": n,
                    "method": "EXACT rational closed form (HYPOTHETICAL eigendata, 41-pt grid)",
                    "holds": bool(ok)})
    return out


def zeta_tsum_remainder_le_half_checks():
    """Iteration 523: Lean `zetaExcess_tsum_remainder_le_half` and
    `commutator_zeta_remainder_le_half`. EXACT Fractions on a HYPOTHETICAL 41-point rational
    lam grid in [n/2, n], m = 0..12: R_m(lam) <= R_m(n/2), equality only at lam = n/2.
    Not a Yau test."""
    from fractions import Fraction as Fr
    out = []
    for n in range(3, 11):
        ok = True
        grid = [Fr(n, 2) + Fr(n, 2) * Fr(i, 40) for i in range(41)]
        for m in range(13):
            R = [(n - 1) * (n - x) ** (m + 1) / (Fr(n - 1) ** m * (x - 1)) for x in grid]
            ok &= all(r <= R[0] for r in R) and all(r < R[0] for r in R[1:])
        out.append({"family": "zeta_tsum_remainder_le_half", "n": n,
                    "method": "EXACT rational closed form (HYPOTHETICAL lam grid)",
                    "holds": bool(ok)})
    return out


def zeta_tsum_remainder_lt_half_checks():
    """Iteration 524: Lean `zetaExcess_tsum_remainder_lt_half` and
    `commutator_zeta_remainder_lt_half`. EXACT Fractions on a HYPOTHETICAL 40-point rational
    lam grid in (n/2, n], m = 0..12: R_m(lam) < R_m(n/2) strictly. Not a Yau test."""
    from fractions import Fraction as Fr
    out = []
    for n in range(3, 11):
        ok = True
        half = Fr(n, 2)
        grid = [half + half * Fr(i, 40) for i in range(1, 41)]
        for m in range(13):
            def R(x):
                return (n - 1) * (n - x) ** (m + 1) / (Fr(n - 1) ** m * (x - 1))
            ok &= all(R(x) < R(half) for x in grid)
        out.append({"family": "zeta_tsum_remainder_lt_half", "n": n,
                    "method": "EXACT rational closed form (HYPOTHETICAL lam grid)",
                    "holds": bool(ok)})
    return out


def zeta_tsum_remainder_sq_eq_mul_checks():
    """Iteration 537: Lean `zetaExcess_tsum_remainder_sq_eq_mul` and
    `commutator_zeta_remainder_sq_eq_mul`. EXACT Fractions on a HYPOTHETICAL 40-point rational
    lam grid in (n/2, n], m = 0..12: R_{m+1}^2 = R_m R_{m+2}. Not a Yau test."""
    from fractions import Fraction as Fr
    out = []
    for n in range(3, 11):
        ok = True
        half = Fr(n, 2)
        grid = [half + half * Fr(i, 40) for i in range(0, 41)]

        def R(x, m):
            return (n - 1) * (n - x) ** (m + 1) / (Fr(n - 1) ** m * (x - 1))
        for m in range(13):
            ok &= all(R(x, m + 1) ** 2 == R(x, m) * R(x, m + 2) for x in grid)
        out.append({"family": "zeta_tsum_remainder_sq_eq_mul", "n": n,
                    "method": "EXACT rational closed form (HYPOTHETICAL lam grid)",
                    "holds": bool(ok)})
    return out


def zeta_tsum_remainder_shift_checks():
    """Iteration 538: Lean `zetaExcess_tsum_remainder_shift` and
    `commutator_zeta_remainder_shift`. EXACT Fractions on a HYPOTHETICAL 40-point rational
    lam grid in [n/2, n], m, k = 0..8: (n-1)^k R_{m+k} = (n-lam)^k R_m. Not a Yau test."""
    from fractions import Fraction as Fr
    out = []
    for n in range(3, 11):
        half = Fr(n, 2)
        grid = [half + half * Fr(i, 40) for i in range(0, 41)]

        def R(x, m):
            return (n - 1) * (n - x) ** (m + 1) / (Fr(n - 1) ** m * (x - 1))
        ok = all(Fr(n - 1) ** k * R(x, m + k) == (n - x) ** k * R(x, m)
                 for x in grid for m in range(9) for k in range(9))
        out.append({"family": "zeta_tsum_remainder_shift", "n": n,
                    "method": "EXACT rational closed form (HYPOTHETICAL lam grid)",
                    "holds": bool(ok)})
    return out


def zeta_tsum_remainder_mul_eq_of_add_eq_checks():
    """Iteration 539: Lean `zetaExcess_tsum_remainder_mul_eq_of_add_eq` and
    `commutator_zeta_remainder_mul_eq_of_add_eq`. EXACT Fractions on a HYPOTHETICAL 41-point
    rational lam grid in [n/2, n], a,b,c in 0..6: a+b=c+d => R_a R_b = R_c R_d. Not a Yau test."""
    from fractions import Fraction as Fr
    out = []
    for n in range(3, 11):
        half = Fr(n, 2)
        grid = [half + half * Fr(i, 40) for i in range(0, 41)]

        def R(x, m):
            return (n - 1) * (n - x) ** (m + 1) / (Fr(n - 1) ** m * (x - 1))
        ok = all(R(x, a) * R(x, b) == R(x, c) * R(x, a + b - c)
                 for x in grid for a in range(7) for b in range(7) for c in range(a + b + 1))
        out.append({"family": "zeta_tsum_remainder_mul_eq_of_add_eq", "n": n,
                    "method": "EXACT rational closed form (HYPOTHETICAL lam grid)",
                    "holds": bool(ok)})
    return out


def zeta_tsum_remainder_inj_checks():
    """Iteration 519: Lean `zetaExcess_tsum_remainder_inj_lam`: R_m(lam) = R_m(mu) on [n/2, n]
    forces lam = mu. EXACT Fractions: distinct grid points give distinct remainders, m = 0..12.
    HYPOTHETICAL rational lam grid. Not a Yau test."""
    from fractions import Fraction as Fr
    out = []
    for n in range(3, 11):
        ok = True
        grid = [Fr(n, 2) + Fr(n, 2) * Fr(i, 20) for i in range(21)]
        for m in range(13):
            R = [(n - 1) * (n - x) ** (m + 1) / (Fr(n - 1) ** m * (x - 1)) for x in grid]
            ok &= len(set(R)) == len(grid)
        out.append({"family": "zeta_tsum_remainder_inj_lam", "n": n,
                    "method": "EXACT rational closed-form remainder (HYPOTHETICAL lam grid)",
                    "holds": bool(ok)})
    return out


def zeta_tsum_remainder_hasSum_checks():
    """Iteration 540: Lean `zetaExcess_tsum_remainder_hasSum` and
    `commutator_zeta_remainder_hasSum`. EXACT Fractions on a HYPOTHETICAL 41-point rational
    lam grid in [n/2, n]: partial sums of R_m match the closed geometric partial sum, and the
    tail to (n-1)^2 (n-lam)/(lam-1)^2 equals R_0 q^M/(1-q) exactly. Not a Yau test."""
    from fractions import Fraction as Fr
    out = []
    for n in range(3, 11):
        half = Fr(n, 2)
        grid = [half + half * Fr(i, 40) for i in range(0, 41)]
        ok, worst = True, 0.0
        for x in grid:
            q = (n - x) / Fr(n - 1)
            total = Fr(n - 1) ** 2 * (n - x) / (x - 1) ** 2
            r, ps = Fr(n - 1) * (n - x) / (x - 1), Fr(0)
            for M in range(1, 31):
                ps += r * q ** (M - 1)
                tail = r * q ** M / (1 - q)
                ok &= (total - ps == tail) and tail >= 0
            worst = max(worst, float(total - ps))
        out.append({"family": "zeta_tsum_remainder_hasSum", "n": n,
                    "method": "EXACT rational closed form (HYPOTHETICAL lam grid)",
                    "max_tail_after_30_terms": worst, "holds": bool(ok)})
    return out


def zeta_tsum_remainder_tsum_zero_iff_checks():
    """Iteration 541: Lean `zetaExcess_tsum_remainder_tsum_eq_zero_iff` and
    `commutator_zeta_remainder_tsum_eq_zero_iff`. EXACT Fractions on a HYPOTHETICAL 41-point
    rational lam grid in [n/2, n]: total (n-1)^2 (n-lam)/(lam-1)^2 is 0 iff lam = n, and > 0
    otherwise. Not a Yau test."""
    from fractions import Fraction as Fr
    out = []
    for n in range(3, 11):
        half = Fr(n, 2)
        grid = [half + half * Fr(i, 40) for i in range(0, 41)]
        ok, zeros = True, 0
        for x in grid:
            total = Fr(n - 1) ** 2 * (n - x) / (x - 1) ** 2
            ok &= (total == 0) == (x == n) and total >= 0
            zeros += total == 0
        out.append({"family": "zeta_tsum_remainder_tsum_zero_iff", "n": n,
                    "method": "EXACT rational closed form (HYPOTHETICAL lam grid)",
                    "zero_count": zeros, "holds": bool(ok and zeros == 1)})
    return out


def zeta_total_remainder_quartic_lower_checks():
    """Iteration 557: Lean `zetaExcess_tsum_remainder_tsum_ge_quartic` and
    `commutator_zeta_remainder_tsum_ge_quartic`. EXACT Fractions on a HYPOTHETICAL 21-point
    rational lam grid in [n/2, n]: d + 2d^2/a + 3d^3/a^2 + 4d^4/a^3 <= T(lam), a = n-1,
    d = n-lam, and the exact gap times a^3 (lam-1)^2 equals d^5 (5a - 4d). Not a Yau test."""
    from fractions import Fraction as Fr
    out = []
    for n in range(3, 11):
        half = Fr(n, 2)
        grid = [half + half * Fr(i, 20) for i in range(0, 21)]
        ok_holds, ok_identity = True, True
        for x in grid:
            d, a = n - x, Fr(n - 1)
            part = d + 2 * d ** 2 / a + 3 * d ** 3 / a ** 2 + 4 * d ** 4 / a ** 3
            gap = a ** 2 * d / (x - 1) ** 2 - part
            ok_holds &= gap >= 0
            ok_identity &= gap * a ** 3 * (x - 1) ** 2 == d ** 5 * (5 * a - 4 * d)
        out.append({"family": "zeta_total_remainder_quartic_lower", "n": n,
                    "method": "EXACT rational closed form (HYPOTHETICAL lam grid)",
                    "holds": ok_holds, "quintic_identity": ok_identity})
    return out


def zeta_total_remainder_strict_quartic_checks():
    """Iteration 558: Lean `zetaExcess_tsum_remainder_tsum_gt_quartic` and
    `commutator_zeta_remainder_tsum_gt_quartic`. EXACT Fractions on a HYPOTHETICAL 21-point
    rational lam grid in [n/2, n]: the quartic gap is > 0 for lam < n and = 0 at lam = n.
    Not a Yau test."""
    from fractions import Fraction as Fr
    out = []
    for n in range(3, 11):
        half = Fr(n, 2)
        grid = [half + half * Fr(i, 20) for i in range(0, 21)]
        ok_strict, ok_eq = True, True
        min_gap = None
        for x in grid:
            d, a = n - x, Fr(n - 1)
            part = d + 2 * d ** 2 / a + 3 * d ** 3 / a ** 2 + 4 * d ** 4 / a ** 3
            gap = a ** 2 * d / (x - 1) ** 2 - part
            if x < n:
                ok_strict &= gap > 0
                min_gap = gap if min_gap is None else min(min_gap, gap)
            else:
                ok_eq &= gap == 0
        out.append({"family": "zeta_total_remainder_strict_quartic", "n": n,
                    "method": "EXACT rational closed form (HYPOTHETICAL lam grid)",
                    "strict_below_n": ok_strict, "equality_at_n": ok_eq,
                    "min_gap_below_n": float(min_gap)})
    return out


def zeta_total_remainder_strict_quintic_checks():
    """Iteration 559: Lean `zetaExcess_tsum_remainder_tsum_gt_quintic` and
    `commutator_zeta_remainder_tsum_gt_quintic`. EXACT Fractions on a HYPOTHETICAL 21-point
    rational lam grid in [n/2, n]: quintic gap > 0 for lam < n, = 0 at lam = n, and
    gap * a^4 (lam-1)^2 == d^6 (6a - 5d). Not a Yau test."""
    from fractions import Fraction as Fr
    out = []
    for n in range(3, 11):
        half = Fr(n, 2)
        grid = [half + half * Fr(i, 20) for i in range(0, 21)]
        ok_strict, ok_eq, ok_id = True, True, True
        min_gap = None
        for x in grid:
            d, a = n - x, Fr(n - 1)
            part = sum(k * d ** k / a ** (k - 1) for k in range(1, 6))
            gap = a ** 2 * d / (x - 1) ** 2 - part
            ok_id &= gap * a ** 4 * (x - 1) ** 2 == d ** 6 * (6 * a - 5 * d)
            if x < n:
                ok_strict &= gap > 0
                min_gap = gap if min_gap is None else min(min_gap, gap)
            else:
                ok_eq &= gap == 0
        out.append({"family": "zeta_total_remainder_strict_quintic", "n": n,
                    "method": "EXACT rational closed form (HYPOTHETICAL lam grid)",
                    "strict_below_n": ok_strict, "equality_at_n": ok_eq,
                    "sextic_identity": ok_id, "min_gap_below_n": float(min_gap)})
    return out


def zeta_total_remainder_partial_sum_checks():
    """Iteration 560: Lean `zetaExcess_tsum_remainder_tsum_gt_partial` and
    `commutator_zeta_remainder_tsum_gt_partial`. EXACT Fractions on a HYPOTHETICAL 21-point
    rational lam grid in [n/2, n], orders K = 0..12: T(lam) - sum_{k<K} (k+1) d^(k+1)/a^k > 0
    for lam < n, = 0 at lam = n, and gaps decrease in K. Not a Yau test."""
    from fractions import Fraction as Fr
    out = []
    for n in range(3, 11):
        half, a = Fr(n, 2), Fr(n - 1)
        ok_strict, ok_eq, ok_mono, min_gap = True, True, True, None
        for x in [half + half * Fr(i, 20) for i in range(0, 21)]:
            d = n - x
            total = a ** 2 * d / (x - 1) ** 2
            prev = None
            for K in range(0, 13):
                gap = total - sum((k + 1) * d ** (k + 1) / a ** k for k in range(K))
                if prev is not None:
                    ok_mono &= gap <= prev
                prev = gap
                if x < n:
                    ok_strict &= gap > 0
                    min_gap = gap if min_gap is None else min(min_gap, gap)
                else:
                    ok_eq &= gap == 0
        out.append({"family": "zeta_total_remainder_partial_sum", "n": n, "K_max": 12,
                    "method": "EXACT rational closed form (HYPOTHETICAL lam grid)",
                    "strict_below_n": ok_strict, "equality_at_n": ok_eq,
                    "monotone_in_K": ok_mono, "min_gap_below_n": float(min_gap)})
    return out


def zeta_total_remainder_cubic_lower_checks():
    """Iteration 556: Lean `zetaExcess_tsum_remainder_tsum_ge_cubic` and
    `commutator_zeta_remainder_tsum_ge_cubic`. EXACT Fractions on a HYPOTHETICAL 21-point
    rational lam grid in [n/2, n]: d + 2d^2/a + 3d^3/a^2 <= T(lam), a = n-1, d = n-lam, and the
    exact gap times a^2 (lam-1)^2 equals d^4 (4a - 3d). Not a Yau test."""
    from fractions import Fraction as Fr
    out = []
    for n in range(3, 11):
        half = Fr(n, 2)
        grid = [half + half * Fr(i, 20) for i in range(0, 21)]
        ok_holds, ok_identity = True, True
        for x in grid:
            d, a = n - x, Fr(n - 1)
            gap = a ** 2 * d / (x - 1) ** 2 - (d + 2 * d ** 2 / a + 3 * d ** 3 / a ** 2)
            ok_holds &= gap >= 0
            ok_identity &= gap * a ** 2 * (x - 1) ** 2 == d ** 4 * (4 * a - 3 * d)
        out.append({"family": "zeta_total_remainder_cubic_lower", "n": n,
                    "method": "EXACT rational closed form (HYPOTHETICAL lam grid)",
                    "holds": ok_holds, "quartic_identity": ok_identity})
    return out


def zeta_total_remainder_strict_quadratic_checks():
    """Iteration 555: Lean `zetaExcess_tsum_remainder_tsum_gt_quadratic` and
    `commutator_zeta_remainder_tsum_gt_quadratic`. EXACT Fractions on a HYPOTHETICAL 21-point
    rational lam grid in [n/2, n): (n-lam) + 2(n-lam)^2/(n-1) < T(lam), and the exact gap
    times (lam-1)^2 (n-1) equals d^3 (3(n-1) - 2d), d = n-lam. Not a Yau test."""
    from fractions import Fraction as Fr
    out = []
    for n in range(3, 11):
        half = Fr(n, 2)
        grid = [half + half * Fr(i, 20) for i in range(0, 20)]
        ok_strict, ok_identity = True, True
        for x in grid:
            d, a = n - x, Fr(n - 1)
            gap = a ** 2 * d / (x - 1) ** 2 - (d + 2 * d ** 2 / a)
            ok_strict &= gap > 0
            ok_identity &= gap * (x - 1) ** 2 * a == d ** 3 * (3 * a - 2 * d)
        out.append({"family": "zeta_total_remainder_strict_quadratic", "n": n,
                    "method": "EXACT rational closed form (HYPOTHETICAL lam grid)",
                    "strict_holds": ok_strict, "cubic_identity": ok_identity})
    return out


def zeta_total_remainder_quadratic_lower_checks():
    """Iteration 554: Lean `zetaExcess_tsum_remainder_tsum_ge_quadratic` and
    `commutator_zeta_remainder_tsum_ge_quadratic`. EXACT Fractions on a HYPOTHETICAL 21-point
    rational lam grid in [n/2, n]: (n-lam) + 2(n-lam)^2/(n-1) <= T(lam),
    T(x) = (n-1)^2 (n-x)/(x-1)^2, equality only at lam = n. Not a Yau test."""
    from fractions import Fraction as Fr
    out = []
    for n in range(3, 11):
        half = Fr(n, 2)
        grid = [half + half * Fr(i, 20) for i in range(0, 21)]
        gaps = [Fr(n - 1) ** 2 * (n - x) / (x - 1) ** 2
                - ((n - x) + 2 * (n - x) ** 2 / Fr(n - 1)) for x in grid]
        out.append({"family": "zeta_total_remainder_quadratic_lower", "n": n,
                    "method": "EXACT rational closed form (HYPOTHETICAL lam grid)",
                    "min_interior_gap": float(min(gaps[:-1])),
                    "equality_at_n": gaps[-1] == 0,
                    "holds": all(g >= 0 for g in gaps)
                    and all(g > 0 for g in gaps[:-1])})
    return out


def zeta_total_remainder_strict_chord_checks():
    """Iteration 553: Lean `zetaExcess_tsum_remainder_tsum_lt_chord` and
    `commutator_zeta_remainder_tsum_lt_chord`. EXACT Fractions on a HYPOTHETICAL 21-point rational
    lam grid in [n/2, n]: T(lam) < 4(n-1)^2(n-lam)/(n-2)^2 strictly for n/2 < lam < n,
    T(x) = (n-1)^2 (n-x)/(x-1)^2, equality at both endpoints. Not a Yau test."""
    from fractions import Fraction as Fr
    out = []
    for n in range(3, 11):
        half = Fr(n, 2)
        grid = [half + half * Fr(i, 20) for i in range(0, 21)]
        gaps = [4 * Fr(n - 1) ** 2 * (n - x) / Fr(n - 2) ** 2
                - Fr(n - 1) ** 2 * (n - x) / (x - 1) ** 2 for x in grid]
        out.append({"family": "zeta_total_remainder_strict_chord", "n": n,
                    "method": "EXACT rational closed form (HYPOTHETICAL lam grid)",
                    "min_interior_gap": float(min(gaps[1:-1])),
                    "endpoint_equality": gaps[0] == 0 and gaps[-1] == 0,
                    "holds": all(g > 0 for g in gaps[1:-1])})
    return out


def zeta_total_remainder_gap_lower_checks():
    """Iteration 552: Lean `zetaExcess_tsum_remainder_tsum_gt_gap` and
    `commutator_zeta_remainder_tsum_gt_gap`. EXACT Fractions on a HYPOTHETICAL 21-point rational
    lam grid in [n/2, n]: n - lam < T(lam) for lam < n, T(x) = (n-1)^2 (n-x)/(x-1)^2,
    equality at lam = n. Not a Yau test."""
    from fractions import Fraction as Fr
    out = []
    for n in range(3, 11):
        half = Fr(n, 2)
        grid = [half + half * Fr(i, 20) for i in range(0, 21)]
        gaps = [Fr(n - 1) ** 2 * (n - x) / (x - 1) ** 2 - (n - x) for x in grid]
        out.append({"family": "zeta_total_remainder_gap_lower", "n": n,
                    "method": "EXACT rational closed form (HYPOTHETICAL lam grid)",
                    "min_gap": float(min(gaps)), "equality_at_n": gaps[-1] == 0,
                    "holds": all(g > 0 for g in gaps[:-1])})
    return out


def zeta_total_remainder_chord_checks():
    """Iteration 551: Lean `zetaExcess_tsum_remainder_tsum_le_chord` and
    `commutator_zeta_remainder_tsum_le_chord`. EXACT Fractions on a HYPOTHETICAL 21-point rational
    lam grid in [n/2, n]: T(lam) <= 4(n-1)^2 (n-lam)/(n-2)^2, T(x) = (n-1)^2 (n-x)/(x-1)^2,
    with equality at both endpoints. Not a Yau test."""
    from fractions import Fraction as Fr
    out = []
    for n in range(3, 11):
        half = Fr(n, 2)
        grid = [half + half * Fr(i, 20) for i in range(0, 21)]
        gaps = [4 * Fr(n - 1) ** 2 * (n - x) / Fr(n - 2) ** 2
                - Fr(n - 1) ** 2 * (n - x) / (x - 1) ** 2 for x in grid]
        out.append({"family": "zeta_total_remainder_chord", "n": n,
                    "method": "EXACT rational closed form (HYPOTHETICAL lam grid)",
                    "min_chord_gap": float(min(gaps)), "endpoint_gap_zero":
                    gaps[0] == 0 and gaps[-1] == 0, "holds": all(g >= 0 for g in gaps)})
    return out


def zeta_total_remainder_convex_checks():
    """Iteration 550: Lean `zetaExcess_tsum_remainder_tsum_convex` and
    `commutator_zeta_remainder_tsum_convex`. EXACT Fractions on a HYPOTHETICAL 11-point rational
    lam grid in [n/2, n] and t in {0, 1/10, ..., 1}: T(t a + (1-t) b) <= t T(a) + (1-t) T(b),
    T(x) = (n-1)^2 (n-x)/(x-1)^2. Not a Yau test."""
    from fractions import Fraction as Fr
    out = []
    for n in range(3, 11):
        half = Fr(n, 2)
        grid = [half + half * Fr(i, 10) for i in range(0, 11)]
        ts = [Fr(k, 10) for k in range(0, 11)]

        def T(x):
            return Fr(n - 1) ** 2 * (n - x) / (x - 1) ** 2
        gaps = [t * T(a) + (1 - t) * T(b) - T(t * a + (1 - t) * b)
                for a in grid for b in grid for t in ts]
        out.append({"family": "zeta_total_remainder_convex", "n": n,
                    "method": "EXACT rational closed form (HYPOTHETICAL lam, t grid)",
                    "min_jensen_gap": float(min(gaps)), "holds": all(g >= 0 for g in gaps)})
    return out


def zeta_total_remainder_midpoint_convex_checks():
    """Iteration 549: Lean `zetaExcess_tsum_remainder_tsum_midpoint_convex` and
    `commutator_zeta_remainder_tsum_midpoint_convex`. EXACT Fractions on a HYPOTHETICAL 21-point
    rational lam grid in [n/2, n]: T((lam+mu)/2) <= (T(lam)+T(mu))/2 for all grid pairs,
    T(x) = (n-1)^2 (n-x)/(x-1)^2. Not a Yau test."""
    from fractions import Fraction as Fr
    out = []
    for n in range(3, 11):
        half = Fr(n, 2)
        grid = [half + half * Fr(i, 20) for i in range(0, 21)]

        def T(x):
            return Fr(n - 1) ** 2 * (n - x) / (x - 1) ** 2
        gaps = [(T(a) + T(b)) / 2 - T((a + b) / 2) for a in grid for b in grid]
        out.append({"family": "zeta_total_remainder_midpoint_convex", "n": n,
                    "method": "EXACT rational closed form (HYPOTHETICAL lam grid)",
                    "min_jensen_gap": float(min(gaps)), "holds": all(g >= 0 for g in gaps)})
    return out


def zeta_total_remainder_sub_le_checks():
    """Iteration 548: Lean `zetaExcess_tsum_remainder_tsum_sub_le` and
    `commutator_zeta_remainder_tsum_sub_le`. EXACT Fractions on a HYPOTHETICAL 21-point
    rational lam grid in [n/2, n]: T(lam) - T(mu) <= L (mu - lam) for grid pairs lam <= mu,
    T(x) = (n-1)^2 (n-x)/(x-1)^2, L = 4(n-1)^2(3n-2)/(n-2)^3. Not a Yau test."""
    from fractions import Fraction as Fr
    out = []
    for n in range(3, 11):
        half = Fr(n, 2)
        grid = [half + half * Fr(i, 20) for i in range(0, 21)]
        T = [Fr(n - 1) ** 2 * (n - x) / (x - 1) ** 2 for x in grid]
        L = Fr(4 * (n - 1) ** 2 * (3 * n - 2), (n - 2) ** 3)
        ok = all(T[i] - T[j] <= L * (grid[j] - grid[i])
                 for i in range(21) for j in range(i, 21))
        ratio = max((T[i] - T[j]) / (grid[j] - grid[i])
                    for i in range(21) for j in range(i + 1, 21)) / L
        out.append({"family": "zeta_total_remainder_sub_le", "n": n,
                    "method": "EXACT rational closed form (HYPOTHETICAL lam grid)",
                    "max_slope_over_L": float(ratio), "holds": bool(ok)})
    return out


def zeta_total_remainder_sub_ge_checks():
    """Iteration 547: Lean `zetaExcess_tsum_remainder_tsum_sub_ge` and
    `commutator_zeta_remainder_tsum_sub_ge`. EXACT Fractions on a HYPOTHETICAL 21-point
    rational lam grid in [n/2, n]: T(lam) - T(mu) >= mu - lam for all grid pairs lam <= mu,
    T(x) = (n-1)^2 (n-x)/(x-1)^2. Not a Yau test."""
    from fractions import Fraction as Fr
    out = []
    for n in range(3, 11):
        half = Fr(n, 2)
        grid = [half + half * Fr(i, 20) for i in range(0, 21)]
        T = [Fr(n - 1) ** 2 * (n - x) / (x - 1) ** 2 for x in grid]
        ok = all(T[i] - T[j] >= grid[j] - grid[i]
                 for i in range(21) for j in range(i, 21))
        ratio = min((T[i] - T[j]) / (grid[j] - grid[i])
                    for i in range(21) for j in range(i + 1, 21))
        out.append({"family": "zeta_total_remainder_sub_ge", "n": n,
                    "method": "EXACT rational closed form (HYPOTHETICAL lam grid)",
                    "min_slope_ratio": float(ratio), "holds": bool(ok)})
    return out


def zeta_total_remainder_strict_anti_checks():
    """Iteration 546: Lean `zetaExcess_tsum_remainder_tsum_strictAnti`, `..._injective` and
    `commutator_zeta_remainder_tsum_injective`. EXACT Fractions on a HYPOTHETICAL 41-point
    rational lam grid in [n/2, n]: T(lam) = (n-1)^2 (n-lam)/(lam-1)^2 strictly decreasing,
    so all 41 values are distinct. Not a Yau test."""
    from fractions import Fraction as Fr
    out = []
    for n in range(3, 11):
        half = Fr(n, 2)
        grid = [half + half * Fr(i, 40) for i in range(0, 41)]
        vals = [Fr(n - 1) ** 2 * (n - x) / (x - 1) ** 2 for x in grid]
        ok = all(a > b for a, b in zip(vals, vals[1:])) and len(set(vals)) == len(vals)
        out.append({"family": "zeta_total_remainder_strict_anti", "n": n,
                    "method": "EXACT rational closed form (HYPOTHETICAL lam grid)",
                    "T_at_half": float(vals[0]), "holds": bool(ok)})
    return out


def zeta_total_remainder_le_gap_checks():
    """Iteration 545: Lean `zetaExcess_tsum_remainder_tsum_le_gap` and
    `commutator_zeta_remainder_tsum_le_gap`. EXACT Fractions on a HYPOTHETICAL 41-point
    rational lam grid in [n/2, n]: (n-1)^2 (n-lam)/(lam-1)^2 <= 4 (n-1)^2 (n-lam)/(n-2)^2,
    equality at lam = n/2 and lam = n. Not a Yau test."""
    from fractions import Fraction as Fr
    out = []
    for n in range(3, 11):
        half = Fr(n, 2)
        grid = [half + half * Fr(i, 40) for i in range(0, 41)]
        c = 4 * Fr(n - 1) ** 2 / Fr(n - 2) ** 2
        ok = all(Fr(n - 1) ** 2 * (n - x) / (x - 1) ** 2 <= c * (n - x) for x in grid)
        tight = Fr(n - 1) ** 2 * (n - half) / (half - 1) ** 2 == c * (n - half)
        out.append({"family": "zeta_total_remainder_le_gap", "n": n,
                    "method": "EXACT rational closed form (HYPOTHETICAL lam grid)",
                    "gap_constant": float(c), "holds": bool(ok and tight)})
    return out


def zeta_total_remainder_ge_gap_checks():
    """Iteration 544: Lean `zetaExcess_tsum_remainder_tsum_ge_gap` and
    `commutator_zeta_remainder_tsum_ge_gap`. EXACT Fractions on a HYPOTHETICAL 41-point
    rational lam grid in [n/2, n]: n - lam <= (n-1)^2 (n-lam)/(lam-1)^2, equality at lam = n.
    Not a Yau test."""
    from fractions import Fraction as Fr
    out = []
    for n in range(3, 11):
        half = Fr(n, 2)
        grid = [half + half * Fr(i, 40) for i in range(0, 41)]
        ok = all(n - x <= Fr(n - 1) ** 2 * (n - x) / (x - 1) ** 2 for x in grid)
        tight = grid[-1] == n and Fr(n - 1) ** 2 * (n - grid[-1]) / (grid[-1] - 1) ** 2 == 0
        out.append({"family": "zeta_total_remainder_ge_gap", "n": n,
                    "method": "EXACT rational closed form (HYPOTHETICAL lam grid)",
                    "ratio_at_half": float(Fr(n - 1) ** 2 / (half - 1) ** 2),
                    "holds": bool(ok and tight)})
    return out


def zeta_total_remainder_antitone_checks():
    """Iteration 543: Lean `zetaExcess_tsum_remainder_tsum_antitone` and
    `commutator_zeta_remainder_tsum_antitone`. EXACT Fractions on a HYPOTHETICAL 41-point
    rational lam grid in [n/2, n]: total (n-1)^2 (n-lam)/(lam-1)^2 is non-increasing in lam.
    Not a Yau test."""
    from fractions import Fraction as Fr
    out = []
    for n in range(3, 11):
        half = Fr(n, 2)
        grid = [half + half * Fr(i, 40) for i in range(0, 41)]
        totals = [Fr(n - 1) ** 2 * (n - x) / (x - 1) ** 2 for x in grid]
        ok = all(a >= b for a, b in zip(totals, totals[1:])) and totals[-1] == 0
        out.append({"family": "zeta_total_remainder_antitone", "n": n,
                    "method": "EXACT rational closed form (HYPOTHETICAL lam grid)",
                    "total_at_half": float(totals[0]), "total_at_n": float(totals[-1]),
                    "holds": bool(ok)})
    return out


def zeta_tsum_remainder_tsum_le_checks():
    """Iteration 542: Lean `zetaExcess_tsum_remainder_tsum_le` and
    `commutator_zeta_remainder_tsum_le`. EXACT Fractions on a HYPOTHETICAL 41-point rational
    lam grid in [n/2, n]: total (n-1)^2 (n-lam)/(lam-1)^2 <= 2n(n-1)^2/(n-2)^2, with equality
    at lam = n/2. Not a Yau test."""
    from fractions import Fraction as Fr
    out = []
    for n in range(3, 11):
        half = Fr(n, 2)
        bound = Fr(2 * n * (n - 1) ** 2, (n - 2) ** 2)
        grid = [half + half * Fr(i, 40) for i in range(0, 41)]
        totals = [Fr(n - 1) ** 2 * (n - x) / (x - 1) ** 2 for x in grid]
        ok = all(t <= bound for t in totals) and totals[0] == bound
        out.append({"family": "zeta_tsum_remainder_tsum_le", "n": n,
                    "method": "EXACT rational closed form (HYPOTHETICAL lam grid)",
                    "bound": float(bound), "max_total": float(max(totals)),
                    "holds": bool(ok)})
    return out


def main():
    BENCH.mkdir(exist_ok=True)
    RESULTS.mkdir(exist_ok=True)
    jobs = [(n, k) for n in range(2, 11) for k in range(1, n // 2 + 1)]
    with Pool(WORKERS) as pool:
        cliff = pool.map(clifford_case, jobs)
    lawson, c_area = lawson_records()
    cm = cartan_munzner_records()
    fin = finite_logdet_checks()
    exl = excess_logdet_checks()
    sw = sandwich_checks()
    rec5 = excess_recovery_checks()
    hw6 = half_window_checks()
    w7 = window_logdet_comm_checks()
    h8 = heat_excess_checks()
    h9 = heat_tangent_checks()
    r10 = logdet_recovery_pinch_checks()
    r11 = relative_logdet_stability_checks()
    r12 = logdet_sandwich_near_pinch_checks()
    r13 = two_relative_commutator_ratio_checks()
    r14 = window_linear_heat_commutator_checks()
    r15 = logdet_heat_commutator_heat_checks()
    r16 = logdet_heat_lower_checks()
    r17 = heat_anti_lam1_checks()
    r18 = zeta_anti_lam1_checks()
    r19 = n_mono_gap_detect_checks()
    r20 = cocycle_heat_gap_checks()
    r21 = antisymm_logdet_gap_checks()
    r22 = cocycle_anti_logdet_checks()
    r23 = inj_mono_n_logdet_checks()
    r25 = excess_vanishing_checks(cliff)
    r26 = zeta_window_checks()
    r27 = zeta_window_strict_checks()
    r28 = half_window_strict_heat_logdet_checks()
    r29 = zeta_one_deficit_checks()
    r30 = zeta_two_factor_checks()
    r31 = zeta_one_gap_sandwich_checks()
    r32 = logdet_zeta_one_window_checks()
    r33 = zeta_two_one_window_checks()
    r34 = zeta_two_logdet_window_checks()
    r35 = zeta_three_one_window_checks()
    r36 = zeta_three_two_window_checks()
    r37 = zeta_four_two_window_checks()
    r38 = zeta_four_three_window_checks()
    r39 = zeta_four_one_window_checks()
    r40 = zeta_five_four_window_checks()
    r41 = zeta_five_one_window_checks()
    r42 = zeta_five_two_window_checks()
    r43 = zeta_five_three_window_checks()
    r44 = zeta_six_five_window_checks()
    r45 = zeta_six_one_window_checks()
    r46 = zeta_six_two_window_checks()
    r47 = zeta_six_three_window_checks()
    r48 = zeta_six_four_window_checks()
    r49 = zeta_seven_six_window_checks()
    r50 = zeta_eight_seven_window_checks()
    r51 = zeta_nine_eight_window_checks()
    r52 = zeta_ten_nine_window_checks()
    r53 = zeta_eleven_ten_window_checks()
    r54 = zeta_succ_lower_window_checks()
    r487 = zeta_abs_geom_bound_checks()
    r488 = zeta_decay_checks()
    r489 = zeta_tsum_checks()
    r490 = zeta_tsum_gap_checks()
    r491 = zeta_tsum_rigidity_checks()
    r492 = zeta_tsum_inversion_checks()
    r493 = zeta_tsum_gap_formula_checks()
    r494 = zeta_tsum_le_half_window_checks()
    r495 = zeta_tsum_linear_gap_checks()
    r496 = zeta_tsum_quadratic_upper_checks()
    r497 = zeta_tsum_quadratic_rigidity_checks()
    r498 = zeta_tsum_quadratic_lower_checks()
    r499 = zeta_tsum_cubic_lower_checks()
    r500 = zeta_tsum_cubic_rigidity_checks()
    r501 = zeta_tsum_quartic_lower_checks()
    r502 = zeta_tsum_quintic_lower_checks()
    r503 = zeta_tsum_allorder_lower_checks()
    r504 = zeta_tsum_geometric_hasSum_checks()
    r505 = zeta_tsum_allorder_rigidity_checks()
    r506 = zeta_tsum_remainder_decay_checks()
    r507 = zeta_tsum_remainder_step_checks()
    r508 = zeta_tsum_remainder_strict_decrease_checks()
    r509 = zeta_tsum_remainder_strictAnti_checks()
    r510 = zeta_tsum_remainder_tendsto_zero_checks()
    r511 = zeta_tsum_remainder_eq_zero_iff_checks()
    r512 = zeta_tsum_remainder_uniform_bound_checks()
    r513 = zeta_tsum_remainder_lower_bound_checks()
    r514 = zeta_tsum_remainder_ratio_checks()
    r515 = zeta_tsum_remainder_eq_lower_checks()
    r516 = zeta_tsum_remainder_eq_uniform_checks()
    r517 = zeta_tsum_remainder_antitone_checks()
    r518 = zeta_tsum_remainder_strict_antitone_checks()
    r519 = zeta_tsum_remainder_inj_checks()
    r520 = zeta_tsum_remainder_lt_iff_checks()
    r521 = zeta_tsum_remainder_le_iff_checks()
    r522 = zeta_tsum_remainder_connes_le_iff_checks()
    r523 = zeta_tsum_remainder_le_half_checks()
    r524 = zeta_tsum_remainder_lt_half_checks()
    r537 = zeta_tsum_remainder_sq_eq_mul_checks()
    r538 = zeta_tsum_remainder_shift_checks()
    r539 = zeta_tsum_remainder_mul_eq_of_add_eq_checks()
    r540 = zeta_tsum_remainder_hasSum_checks()
    r541 = zeta_tsum_remainder_tsum_zero_iff_checks()
    r542 = zeta_tsum_remainder_tsum_le_checks()
    r543 = zeta_total_remainder_antitone_checks()
    r544 = zeta_total_remainder_ge_gap_checks()
    r545 = zeta_total_remainder_le_gap_checks()
    r546 = zeta_total_remainder_strict_anti_checks()
    r547 = zeta_total_remainder_sub_ge_checks()
    r548 = zeta_total_remainder_sub_le_checks()
    r549 = zeta_total_remainder_midpoint_convex_checks()
    r550 = zeta_total_remainder_convex_checks()
    r551 = zeta_total_remainder_chord_checks()
    r552 = zeta_total_remainder_gap_lower_checks()
    r553 = zeta_total_remainder_strict_chord_checks()
    r554 = zeta_total_remainder_quadratic_lower_checks()
    r555 = zeta_total_remainder_strict_quadratic_checks()
    r556 = zeta_total_remainder_cubic_lower_checks()
    r557 = zeta_total_remainder_quartic_lower_checks()
    r558 = zeta_total_remainder_strict_quartic_checks()
    r559 = zeta_total_remainder_strict_quintic_checks()
    r560 = zeta_total_remainder_partial_sum_checks()
    recs = (cliff + lawson + cm + fin + exl + sw + rec5 + hw6 + w7 + h8 + h9 + r10 + r11
            + r12 + r13 + r14 + r15 + r16 + r17 + r18 + r19 + r20 + r21 + r22 + r23
            + r25 + r26 + r27 + r28 + r29 + r30 + r31 + r32 + r33 + r34 + r35
            + r36 + r37 + r38 + r39 + r40 + r41 + r42 + r43 + r44 + r45 + r46 + r47
            + r48 + r49 + r50 + r51 + r52 + r53 + r54 + r487 + r488 + r489
            + r490 + r491 + r492 + r493 + r494 + r495 + r496 + r497
            + r498 + r499 + r500 + r501 + r502 + r503 + r504 + r505 + r506 + r507
            + r508 + r509 + r510 + r511 + r512 + r513 + r514 + r515
            + r516 + r517 + r518 + r519 + r520 + r521 + r522 + r523 + r524 + r537
            + r538 + r539 + r540 + r541 + r542 + r543 + r544 + r545 + r546 + r547
            + r548 + r549 + r550 + r551 + r552 + r553 + r554 + r555 + r556
            + r557 + r558 + r559 + r560)
    with open(BENCH / "spectral_zeta_noncommutative_results.jsonl", "w") as f:
        for r in recs:
            f.write(json.dumps(r) + "\n")

    t2 = next(r for r in cliff if r["n"] == 2)
    ex = t2["exact_check"]
    tasks = [
        {"id": "zeta-1", "lean_module": "ZetaNoncommutative.SpectralZetaDeterminant",
         "goal": "Prove zetaTrunc strictly decreasing in lam1 when s > 0",
         "status": "done (iteration 3: zetaTrunc_strict_anti)"},
        {"id": "zeta-2", "lean_module": "ZetaNoncommutative.SpectralZetaDeterminant",
         "goal": "Finite-spectrum log det' as sum of logs; shift lemma for one eigenvalue",
         "status": "done (iteration 2: neg_zetaTrunc_deriv_zero, logdet_yau_rigidity)"},
        {"id": "zeta-3", "lean_module": "ZetaNoncommutative.SpectralZetaDeterminant",
         "goal": "Tangent bound delta(s) >= s n^{-s-1} (n - lam1) from convexity of x^{-s}",
         "status": "done (iteration 4: zetaExcess_ge_tangent)"},
        {"id": "ncg-1", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "Integrated commutator energy sum_a ||[D,x_a]||^2 = n Vol from pointwise data",
         "status": "open"},
        {"id": "ncg-2", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "Isoparametric specialisation |A|^2=(g-1)n => R = n(n-g)",
         "status": "done (iteration 3: isoparametric_scalar)"},
        {"id": "zeta-4", "lean_module": "ZetaNoncommutative.SpectralZetaDeterminant",
         "goal": "Excess-determinant bound delta(s) <= s log(n/lam1) lam1^{-s}",
         "status": "done (iteration 3: zetaExcess_le_logdet_shift)"},
        {"id": "zeta-5", "lean_module": "ZetaNoncommutative.SpectralZetaDeterminant",
         "goal": "Lower bound delta(s) >= s log(n/lam1) n^{-s}; conditional excess control",
         "status": "done (iteration 4: logdet_shift_le_zetaExcess, "
                   "logdet_shift_le_of_excess_le)"},
        {"id": "ncg-3", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "Commutator deficit n m - ||[D,u]||^2 = (n - lam1) m, zero iff lam1 = n",
         "status": "done (iteration 4: commutator_deficit_eq, commutator_deficit_zero_iff)"},
        {"id": "zeta-6", "lean_module": "ZetaNoncommutative.SpectralZetaDeterminant",
         "goal": "Explicit bound lam1 >= n exp(-eps n^s / s) from delta(s) <= eps",
         "status": "done (iteration 5: lam1_ge_of_excess_le)"},
        {"id": "ncg-4", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "Commutator energy window [n/2, n] m under hypothesis lam1 >= n/2",
         "status": "done (iteration 5: commutator_energy_window)"},
        {"id": "zeta-7", "lean_module": "ZetaNoncommutative.SpectralZetaDeterminant",
         "goal": "Uniform ceiling delta(s) <= (2^s - 1) n^-s under lam1 >= n/2",
         "status": "done (iteration 6: zetaExcess_le_half_window)"},
        {"id": "ncg-5", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n - eta <= lam1 <= n from deficit <= eta m",
         "status": "done (iteration 6: lam1_window_of_deficit_le)"},
        {"id": "zeta-8", "lean_module": "ZetaNoncommutative.SpectralZetaDeterminant",
         "goal": "0 <= log(n/lam1) <= log 2 under n/2 <= lam1 <= n",
         "status": "done (iteration 7: logdet_shift_window)"},
        {"id": "ncg-6", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "each ||[D,x_a]||^2 <= n given |grad^T x_a|^2 >= 0",
         "status": "done (iteration 7: commSq_le_dim)"},
        {"id": "zeta-9", "lean_module": "ZetaNoncommutative.SpectralZetaDeterminant",
         "goal": "heat excess e^{-t lam1}-e^{-t n} > 0 for lam1 < n; window ceiling",
         "status": "done (iteration 8: heatExcess_pos, heatExcess_le_half_window)"},
        {"id": "ncg-7", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "commutator Rayleigh quotient = lam1, in [n/2, n] under hypothesis",
         "status": "done (iteration 8: commutator_quotient_window)"},
        {"id": "zeta-10", "lean_module": "ZetaNoncommutative.SpectralZetaDeterminant",
         "goal": "tangent sandwich t(n-l)e^{-tn} <= heatExcess <= t(n-l)e^{-tl}; recovery",
         "status": "done (iteration 9: heatExcess_ge_tangent, heatExcess_le_tangent, "
                   "lam1_ge_of_heatExcess_le)"},
        {"id": "ncg-8", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "relative commutator deficit = 1 - lam1/n; (1-eps)n <= lam1 under hypothesis",
         "status": "done (iteration 9: commutator_relative_deficit, "
                   "lam1_window_of_relative_deficit)"},
        {"id": "zeta-11", "lean_module": "ZetaNoncommutative.SpectralZetaDeterminant",
         "goal": "n exp(-eps) <= lam1 from log det' shift log(n/lam1) <= eps",
         "status": "done (iteration 10: lam1_ge_of_logdet_shift_le)"},
        {"id": "ncg-9", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "equality D^2 = n(n-2)/4 under |A|^2 <= n forces |A|^2 = n, rough = 0",
         "status": "done (iteration 10: dirac_sq_pinched_eq)"},
        {"id": "zeta-12", "lean_module": "ZetaNoncommutative.SpectralZetaDeterminant",
         "goal": "log(n/lam1) <= (n - lam1)/lam1 unconditionally",
         "status": "done (iteration 11: logdet_shift_le_relative)"},
        {"id": "ncg-10", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "|A|^2 <= n + eps => D^2 >= n(n-2)/4 - eps/4",
         "status": "done (iteration 11: dirac_sq_pinched_stable)"},
        {"id": "zeta-13", "lean_module": "ZetaNoncommutative.SpectralZetaDeterminant",
         "goal": "(n - lam1)/n <= log(n/lam1) unconditionally (sandwich lower half)",
         "status": "done (iteration 12: relative_le_logdet_shift)"},
        {"id": "ncg-11", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "|A|^2 <= n, D^2 <= n(n-2)/4 + eta => rough <= eta, n - |A|^2 <= 4 eta",
         "status": "done (iteration 12: dirac_sq_near_pinched)"},
        {"id": "zeta-14", "lean_module": "ZetaNoncommutative.SpectralZetaDeterminant",
         "goal": "n/2 <= lam1 <= n => log(n/lam1) <= 2(n - lam1)/n",
         "status": "done (iteration 13: logdet_shift_le_two_relative)"},
        {"id": "ncg-12", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n|u|^2/|[D,u]|^2 = n/lam1 (commutator form of log det' shift)",
         "status": "done (iteration 13: commutator_logdet_ratio)"},
        {"id": "zeta-15", "lean_module": "ZetaNoncommutative.SpectralZetaDeterminant",
         "goal": "Heat excess linear in the gap on [n/2,n]: <= t(n-lam1)e^{-tn/2}",
         "status": "done (iteration 14: heatExcess_le_window_linear)"},
        {"id": "ncg-14", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "Commutator log det' window 0 <= log(n|u|^2/|[D,u]|^2) <= 2(n-lam1)/n",
         "status": "done (iteration 14: commutator_logdet_window)"},
        {"id": "zeta-16", "lean_module": "ZetaNoncommutative.SpectralZetaDeterminant",
         "goal": "n/2 <= lam1 <= n => heat excess <= t n log(n/lam1) e^{-tn/2}",
         "status": "done (iteration 15: heatExcess_le_logdet_shift_window)"},
        {"id": "ncg-15", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "0 <= heatExcess(q) <= t (n|u|^2-|[D,u]|^2)/|u|^2 e^{-tn/2}",
         "status": "done (iteration 15: commutator_heat_window)"},
        {"id": "zeta-17", "lean_module": "ZetaNoncommutative.SpectralZetaDeterminant",
         "goal": "n/2 <= lam1 <= n => t (n/2) log(n/lam1) e^{-tn} <= heat excess",
         "status": "done (iteration 16: logdet_shift_window_le_heatExcess)"},
        {"id": "ncg-16", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "t (n/2) log(n|u|^2/|[D,u]|^2) e^{-tn} <= heatExcess(q)",
         "status": "done (iteration 16: commutator_heat_logdet_lower)"},
        {"id": "zeta-18", "lean_module": "ZetaNoncommutative.SpectralZetaDeterminant",
         "goal": "t >= 0, lam <= mu => heatExcess mu <= heatExcess lam (strict for t > 0)",
         "status": "done (iteration 17: heatExcess_anti_lam1, heatExcess_strict_anti_lam1)"},
        {"id": "ncg-17", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "assumed c|u|^2 <= |[D,u]|^2 => heatExcess(q) <= heatExcess(c)",
         "status": "done (iteration 17: commutator_heat_le_of_comm_lower, _lt_)"},
        {"id": "zeta-19", "lean_module": "ZetaNoncommutative.SpectralZetaDeterminant",
         "goal": "s >= 0, 0 < lam <= mu => zetaExcess mu <= zetaExcess lam (strict s > 0)",
         "status": "done (iteration 18: zetaExcess_anti_lam1, zetaExcess_strict_anti_lam1)"},
        {"id": "ncg-18", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "assumed c|u|^2 <= |[D,u]|^2, c > 0 => zetaExcess(q) <= zetaExcess(c)",
         "status": "done (iteration 18: commutator_zeta_le_of_comm_lower, _nonpos_of_comm_n)"},
        {"id": "zeta-20", "lean_module": "ZetaNoncommutative.SpectralZetaDeterminant",
         "goal": "0 < n <= m => zetaExcess lam n s <= zetaExcess lam m s (s >= 0); heat analog",
         "status": "done (iteration 19: zetaExcess_mono_n, heatExcess_mono_n)"},
        {"id": "ncg-19", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "lam1 > 0, s > 0: zetaExcess(q) <= 0 <-> lam1 = n (restatement, not proof)",
         "status": "done (iteration 19: commutator_zeta_nonpos_iff)"},
        {"id": "zeta-21", "lean_module": "ZetaNoncommutative.SpectralZetaDeterminant",
         "goal": "cocycle: excess(lam,n) = excess(lam,m) + excess(m,n) (zeta and heat)",
         "status": "done (iteration 20: zetaExcess_cocycle, heatExcess_cocycle)"},
        {"id": "ncg-20", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "t > 0: heatExcess(q) <= 0 <-> lam1 = n (restatement, not proof)",
         "status": "done (iteration 20: commutator_heat_nonpos_iff)"},
        {"id": "zeta-22", "lean_module": "ZetaNoncommutative.SpectralZetaDeterminant",
         "goal": "antisymmetry of excesses; 0<lam1<=n: log(n/lam1) <= 0 <-> lam1 = n",
         "status": "done (iteration 21: zetaExcess_antisymm, heatExcess_antisymm, "
                   "logdet_shift_nonpos_iff)"},
        {"id": "ncg-21", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "lam1 > 0: log(n|u|^2/|[D,u]|^2) <= 0 <-> lam1 = n (restatement, not proof)",
         "status": "done (iteration 21: commutator_logdet_nonpos_iff)"},
        {"id": "zeta-23", "lean_module": "ZetaNoncommutative.SpectralZetaDeterminant",
         "goal": "log(n/lam) = log(n/m) + log(m/lam); lam < mu => log(n/mu) < log(n/lam)",
         "status": "done (iteration 22: logdet_shift_cocycle, logdet_shift_strict_anti)"},
        {"id": "ncg-22", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "commutator log det' shift: cocycle split and strict order in lam1",
         "status": "done (iteration 22: commutator_logdet_cocycle, "
                   "commutator_logdet_strict_anti)"},
        {"id": "zeta-24", "lean_module": "ZetaNoncommutative.SpectralZetaDeterminant",
         "goal": "log(n/lam) = log(n/mu) <-> lam = mu; n < n' => log(n/lam) < log(n'/lam)",
         "status": "done (iteration 23: logdet_shift_inj, logdet_shift_strict_mono_n)"},
        {"id": "ncg-23", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "equal commutator log det' shifts (lam1 > 0) => equal lam1",
         "status": "done (iteration 23: commutator_logdet_inj)"},
        {"id": "ncg-26", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n/2 <= lam1 => 0 <= zetaExcess(q) <= (2^s-1) n^-s (q = commutator quotient)",
         "status": "done (iteration 26: zetaExcess_nonneg, commutator_zeta_window)"},
        {"id": "ncg-27", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n/2 < lam1, s > 0 => zetaExcess(q) < (2^s-1) n^-s strictly",
         "status": "done (iteration 27: zetaExcess_lt_half_window, "
                   "commutator_zeta_window_strict)"},
        {"id": "ncg-28", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n/2 < lam1, t > 0 => heatExcess(q) < e^-tn/2 - e^-tn, log(n/q) < log 2",
         "status": "done (iteration 28: heatExcess_lt_half_window, logdet_shift_lt_log_two, "
                   "commutator_heat_logdet_strict)"},
        {"id": "ncg-29", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "lam1 > 0 => zetaExcess(q, n, 1) = (n|u|^2 - |[D,u]|^2)/(n |[D,u]|^2)",
         "status": "done (iteration 29: zetaExcess_one, commutator_zeta_one_deficit)"},
        {"id": "ncg-30", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "lam1 > 0 => zetaExcess(q,n,2) = zetaExcess(q,n,1) * (|u|^2/|[D,u]|^2 + 1/n)",
         "status": "done (iteration 30: zetaExcess_two_factor, commutator_zeta_two_factor)"},
        {"id": "ncg-31", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n/2 <= lam1 => n^2 delta(1)/2 <= n - |[D,u]|^2/|u|^2 <= n^2 delta(1)",
         "status": "done (iteration 31: zetaExcess_one_gap_sandwich, "
                   "commutator_gap_zeta_one_sandwich)"},
        {"id": "ncg-32", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n/2 <= lam1 => (n/2) delta(1) <= log(n|u|^2/|[D,u]|^2) <= n delta(1)",
         "status": "done (iteration 32: logdet_shift_zeta_one_sandwich, "
                   "commutator_logdet_zeta_one_window)"},
        {"id": "ncg-33", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n/2 <= lam1 => (2/n) delta(1) <= delta(2) <= (3/n) delta(1)",
         "status": "done (iteration 33: zetaExcess_two_one_window, "
                   "commutator_zeta_two_one_window)"},
        {"id": "ncg-34", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n/2 <= lam1 => (2/n^2) log(n/lam1) <= delta(2) <= (6/n^2) log(n/lam1)",
         "status": "done (iteration 34: zetaExcess_two_logdet_window, "
                   "commutator_zeta_two_logdet_window)"},
        {"id": "ncg-35", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n/2 <= lam1 => (3/n^2) delta(1) <= delta(3) <= (7/n^2) delta(1)",
         "status": "done (iteration 35: zetaExcess_three_factor, zetaExcess_three_one_window, "
                   "commutator_zeta_three_one_window)"},
        {"id": "ncg-36", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n/2 <= lam1 => (3/(2n)) delta(2) <= delta(3) <= (7/(3n)) delta(2)",
         "status": "done (iteration 36: zetaExcess_three_two_window, "
                   "commutator_zeta_three_two_window)"},
        {"id": "ncg-37", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n/2 <= lam1 => (2/n^2) delta(2) <= delta(4) <= (5/n^2) delta(2)",
         "status": "done (iteration 37: zetaExcess_four_factor, zetaExcess_four_two_window, "
                   "commutator_zeta_four_two_window)"},
        {"id": "ncg-38", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n/2 <= lam1 => (4/(3n)) delta(3) <= delta(4) <= (15/(7n)) delta(3)",
         "status": "done (iteration 38: zetaExcess_four_three_window, "
                   "commutator_zeta_four_three_window)"},
        {"id": "ncg-39", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n/2 <= lam1 => (4/n^3) delta(1) <= delta(4) <= (15/n^3) delta(1)",
         "status": "done (iteration 39: zetaExcess_four_one_window, "
                   "commutator_zeta_four_one_window)"},
        {"id": "ncg-40", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n/2 <= lam1 => (5/(4n)) delta(4) <= delta(5) <= (31/(15n)) delta(4)",
         "status": "done (iteration 40: zetaExcess_five_four_window, "
                   "commutator_zeta_five_four_window)"},
        {"id": "ncg-41", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n/2 <= lam1 => (5/n^4) delta(1) <= delta(5) <= (31/n^4) delta(1)",
         "status": "done (iteration 41: zetaExcess_five_one_window, "
                   "commutator_zeta_five_one_window)"},
        {"id": "ncg-42", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n/2 <= lam1 => (5/(2n^3)) delta(2) <= delta(5) <= (31/(3n^3)) delta(2)",
         "status": "done (iteration 42: zetaExcess_five_two_window, "
                   "commutator_zeta_five_two_window)"},
        {"id": "ncg-43", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n/2 <= lam1 => (5/(3n^2)) delta(3) <= delta(5) <= (31/(7n^2)) delta(3)",
         "status": "done (iteration 43: zetaExcess_five_three_window, "
                   "commutator_zeta_five_three_window)"},
        {"id": "ncg-44", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n/2 <= lam1 => (6/(5n)) delta(5) <= delta(6) <= (63/(31n)) delta(5)",
         "status": "done (iteration 44: zetaExcess_six_five_window, "
                   "commutator_zeta_six_five_window)"},
        {"id": "ncg-45", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n/2 <= lam1 => (6/n^5) delta(1) <= delta(6) <= (63/n^5) delta(1)",
         "status": "done (iteration 45: zetaExcess_six_one_window, "
                   "commutator_zeta_six_one_window)"},
        {"id": "ncg-46", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n/2 <= lam1 => (3/n^4) delta(2) <= delta(6) <= (21/n^4) delta(2)",
         "status": "done (iteration 46: zetaExcess_six_two_window, "
                   "commutator_zeta_six_two_window)"},
        {"id": "ncg-47", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n/2 <= lam1 => (2/n^3) delta(3) <= delta(6) <= (9/n^3) delta(3)",
         "status": "done (iteration 47: zetaExcess_six_three_window, "
                   "commutator_zeta_six_three_window)"},
        {"id": "ncg-48", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n/2 <= lam1 => (3/(2n^2)) delta(4) <= delta(6) <= (21/(5n^2)) delta(4)",
         "status": "done (iteration 48: zetaExcess_six_four_window, "
                   "commutator_zeta_six_four_window)"},
        {"id": "ncg-49", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n/2 <= lam1 => (7/(6n)) delta(6) <= delta(7) <= (127/(63n)) delta(6)",
         "status": "done (iteration 49: zetaExcess_seven_factor, zetaExcess_seven_six_window, "
                   "commutator_zeta_seven_six_window)"},
        {"id": "ncg-50", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n/2 <= lam1 => (8/(7n)) delta(7) <= delta(8) <= (255/(127n)) delta(7)",
         "status": "done (iteration 50: zetaExcess_eight_factor, "
                   "zetaExcess_eight_seven_window, commutator_zeta_eight_seven_window)"},
        {"id": "ncg-51", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n/2 <= lam1 => (9/(8n)) delta(8) <= delta(9) <= (511/(255n)) delta(8)",
         "status": "done (iteration 51: zetaExcess_nine_factor, "
                   "zetaExcess_nine_eight_window, commutator_zeta_nine_eight_window)"},
        {"id": "ncg-52", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n/2 <= lam1 => (10/(9n)) delta(9) <= delta(10) <= (1023/(511n)) delta(9)",
         "status": "done (iteration 52: zetaExcess_ten_factor, "
                   "zetaExcess_ten_nine_window, commutator_zeta_ten_nine_window)"},
        {"id": "ncg-53", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n/2 <= lam1 => (11/(10n)) delta(10) <= delta(11) <= (2047/(1023n)) delta(10)",
         "status": "done (iteration 53: zetaExcess_eleven_factor, "
                   "zetaExcess_eleven_ten_window, commutator_zeta_eleven_ten_window)"},
        {"id": "ncg-54", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "lam1, n > 0, k >= 1 => ((k+1)/(k n)) delta(k) <= delta(k+1)",
         "status": "done (iteration 54: zetaExcess_natCast, bernoulli_homogeneous, "
                   "zetaExcess_succ_lower_window, commutator_zeta_succ_lower_window)"},
        {"id": "ncg-487", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n/2 <= lam1 <= n => 0 <= delta(k) <= k (2/n)^(k-1) / n, all natural k",
         "status": "done (iteration 487: zetaExcess_one_le_inv, zetaExcess_abs_geom_bound, "
                   "commutator_zeta_geom_window)"},
        {"id": "ncg-488", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n > 2, n/2 <= lam1 <= n => delta(k) -> 0 as k -> infinity",
         "status": "done (iteration 488: zetaExcess_tendsto_zero, "
                   "commutator_zeta_tendsto_zero)"},
        {"id": "ncg-489", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n > 2, n/2 <= lam1 => sum_k delta(k) = 1/(lam1-1) - 1/(n-1); > 0 iff lam1 < n",
         "status": "done (iteration 489: zetaExcess_hasSum, zetaExcess_tsum_pos_iff, "
                   "commutator_zeta_hasSum)"},
        {"id": "ncg-490", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n > 2, n/2 <= lam1 <= n => (n-lam1)/(n-1)^2 <= sum_k delta(k) "
                 "<= 2(n-lam1)/((n-2)(n-1))",
         "status": "done (iteration 490: zetaExcess_tsum_eq_gap, zetaExcess_tsum_gap_bounds, "
                   "commutator_zeta_tsum_gap_bounds)"},
        {"id": "ncg-491", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n > 2, n/2 <= lam1 => (sum_k delta(k) = 0 iff lam1 = n); "
                 "sum strictly decreasing in lam1",
         "status": "done (iteration 491: zetaExcess_tsum_eq_zero_iff, "
                   "zetaExcess_tsum_strictAnti, commutator_zeta_tsum_zero_closes_gap)"},
        {"id": "ncg-492", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n > 2, n/2 <= lam1 => lam1 = 1 + (n-1)/(1 + (n-1) sum_k delta(k))",
         "status": "done (iteration 492: zetaExcess_tsum_inversion, "
                   "commutator_zeta_tsum_inversion)"},
        {"id": "ncg-493", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n > 2, n/2 <= lam1 => n - lam1 = (n-1)^2 S / (1 + (n-1) S)",
         "status": "done (iteration 493: zetaExcess_tsum_gap_formula, "
                   "commutator_zeta_tsum_gap_formula)"},
        {"id": "ncg-494", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n > 2, n/2 <= lam1 => sum_k delta(k) <= n/((n-2)(n-1))",
         "status": "done (iteration 494: zetaExcess_tsum_le_half_window, "
                   "commutator_zeta_tsum_le_half_window)"},
        {"id": "ncg-495", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n > 2, n/2 <= lam1 => n - lam1 <= (n-1)^2 sum_k delta(k)",
         "status": "done (iteration 495: zetaExcess_tsum_linear_gap, "
                   "commutator_zeta_tsum_linear_gap)"},
        {"id": "ncg-496", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n > 2, n/2 <= lam1 => (n-1)^2 sum_k delta(k) <= (n-lam1) + 2(n-lam1)^2/(n-2)",
         "status": "done (iteration 496: zetaExcess_tsum_quadratic_upper, "
                   "commutator_zeta_tsum_quadratic_upper)"},
        {"id": "ncg-497", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n > 2, n/2 < lam1, quadratic upper bound saturated (HYPOTHESIS) => lam1 = n",
         "status": "done (iteration 497: zetaExcess_tsum_quadratic_rigidity, "
                   "commutator_zeta_tsum_quadratic_rigidity)"},
        {"id": "ncg-498", "lean_module": "ZetaNoncommutative.SpectralZetaDeterminant",
         "goal": "n > 2, n/2 <= lam1 <= n => (n-lam1) + (n-lam1)^2/(n-1) <= (n-1)^2 sum delta",
         "status": "done (iteration 498: zetaExcess_tsum_quadratic_remainder, "
                   "zetaExcess_tsum_quadratic_lower)"},
        {"id": "ncg-499", "lean_module": "ZetaNoncommutative.SpectralZetaDeterminant",
         "goal": "n > 2, n/2 <= lam1 <= n => g + g^2/(n-1) + g^3/(n-1)^2 <= (n-1)^2 sum "
                 "delta, g = n-lam1",
         "status": "done (iteration 499: zetaExcess_tsum_cubic_remainder, "
                   "zetaExcess_tsum_cubic_lower)"},
        {"id": "ncg-500", "lean_module": "ZetaNoncommutative.SpectralZetaDeterminant",
         "goal": "n > 2, lam1 >= n/2, (n-1)^2 sum delta <= g + g^2/(n-1) + g^3/(n-1)^2 "
                 "(hypothesis) => lam1 = n",
         "status": "done (iteration 500: zetaExcess_tsum_cubic_rigidity, "
                   "commutator_zeta_tsum_cubic_lower, commutator_zeta_tsum_cubic_rigidity)"},
        {"id": "ncg-501", "lean_module": "ZetaNoncommutative.SpectralZetaDeterminant",
         "goal": "n > 2, n/2 <= lam1 <= n => g + g^2/(n-1) + g^3/(n-1)^2 + g^4/(n-1)^3 "
                 "<= (n-1)^2 sum delta, g = n-lam1",
         "status": "done (iteration 501: zetaExcess_tsum_quartic_remainder, "
                   "zetaExcess_tsum_quartic_lower, commutator_zeta_tsum_quartic_lower)"},
        {"id": "ncg-502", "lean_module": "ZetaNoncommutative.SpectralZetaDeterminant",
         "goal": "n > 2, n/2 <= lam1 <= n => g + ... + g^4/(n-1)^3 + g^5/(n-1)^4 "
                 "<= (n-1)^2 sum delta, g = n-lam1",
         "status": "done (iteration 502: zetaExcess_tsum_quintic_remainder, "
                   "zetaExcess_tsum_quintic_lower, commutator_zeta_tsum_quintic_lower)"},
        {"id": "ncg-503", "lean_module": "ZetaNoncommutative.SpectralZetaDeterminant",
         "goal": "n > 2, n/2 <= lam1 <= n, all m => sum_{j<m} g^{j+1}/(n-1)^j "
                 "<= (n-1)^2 sum delta, g = n-lam1",
         "status": "done (iteration 503: zetaExcess_tsum_allorder_remainder, "
                   "zetaExcess_tsum_allorder_lower, commutator_zeta_tsum_allorder_lower)"},
        {"id": "ncg-504", "lean_module": "ZetaNoncommutative.SpectralZetaDeterminant",
         "goal": "n > 2, n/2 <= lam1 <= n => HasSum (j => g^{j+1}/(n-1)^j) "
                 "((n-1)^2 sum delta), g = n-lam1",
         "status": "done (iteration 504: zetaExcess_tsum_geometric_hasSum, "
                   "commutator_zeta_geometric_hasSum)"},
        {"id": "ncg-505", "lean_module": "ZetaNoncommutative.SpectralZetaDeterminant",
         "goal": "n > 2, n/2 <= lam1 <= n, (n-1)^2 sum delta <= sum_{j<m} g^{j+1}/(n-1)^j "
                 "=> lam1 = n",
         "status": "done (iteration 505: zetaExcess_tsum_allorder_rigidity, "
                   "commutator_zeta_allorder_rigidity)"},
        {"id": "ncg-506", "lean_module": "ZetaNoncommutative.SpectralZetaDeterminant",
         "goal": "n > 2, n/2 <= lam1 <= n => R_m <= (n-1)^2 sum delta * (n/(2(n-1)))^m",
         "status": "done (iteration 506: zetaExcess_tsum_remainder_geometric_decay, "
                   "commutator_zeta_remainder_geometric_decay)"},
        {"id": "ncg-507", "lean_module": "ZetaNoncommutative.SpectralZetaDeterminant",
         "goal": "n > 2, n/2 <= lam1 => R_{m+1} = R_m * (n-lam1)/(n-1)",
         "status": "done (iteration 507: zetaExcess_tsum_remainder_step, "
                   "commutator_zeta_remainder_step)"},
        {"id": "ncg-508", "lean_module": "ZetaNoncommutative.SpectralZetaDeterminant",
         "goal": "n > 2, n/2 <= lam1 < n => R_{m+1} < R_m",
         "status": "done (iteration 508: zetaExcess_tsum_remainder_strict_decrease, "
                   "commutator_zeta_remainder_strict_decrease)"},
        {"id": "ncg-509", "lean_module": "ZetaNoncommutative.SpectralZetaDeterminant",
         "goal": "n > 2, n/2 <= lam1 < n => StrictAnti (m => R_m)",
         "status": "done (iteration 509: zetaExcess_tsum_remainder_strictAnti, "
                   "commutator_zeta_remainder_strictAnti)"},
        {"id": "ncg-510", "lean_module": "ZetaNoncommutative.SpectralZetaDeterminant",
         "goal": "n > 2, n/2 <= lam1 <= n => R_m -> 0",
         "status": "done (iteration 510: zetaExcess_tsum_remainder_tendsto_zero, "
                   "commutator_zeta_remainder_tendsto_zero)"},
        {"id": "ncg-511", "lean_module": "ZetaNoncommutative.SpectralZetaDeterminant",
         "goal": "n > 2, n/2 <= lam1 <= n => (R_m = 0 <-> lam1 = n)",
         "status": "done (iteration 511: zetaExcess_tsum_remainder_eq_zero_iff, "
                   "commutator_zeta_remainder_eq_zero_iff)"},
        {"id": "ncg-512", "lean_module": "ZetaNoncommutative.SpectralZetaDeterminant",
         "goal": "n > 2, n/2 <= lam1 <= n => R_m <= 2(n-1)(n-lam1)^(m+1)/((n-1)^m (n-2))",
         "status": "done (iteration 512: zetaExcess_tsum_remainder_uniform_bound, "
                   "commutator_zeta_remainder_uniform_bound)"},
        {"id": "ncg-513", "lean_module": "ZetaNoncommutative.SpectralZetaDeterminant",
         "goal": "n > 2, n/2 <= lam1 <= n => (n-lam1)^(m+1)/(n-1)^m <= R_m",
         "status": "done (iteration 513: zetaExcess_tsum_remainder_lower_bound, "
                   "commutator_zeta_remainder_lower_bound)"},
        {"id": "ncg-514", "lean_module": "ZetaNoncommutative.SpectralZetaDeterminant",
         "goal": "n > 2, lam1 >= n/2 => (lam1-1) R_m = (n-1)(n-lam1)^(m+1)/(n-1)^m",
         "status": "done (iteration 514: zetaExcess_tsum_remainder_ratio, "
                   "commutator_zeta_remainder_ratio)"},
        {"id": "ncg-515", "lean_module": "ZetaNoncommutative.SpectralZetaDeterminant",
         "goal": "n > 2, lam1 >= n/2 => (R_m = (n-lam1)^(m+1)/(n-1)^m <-> lam1 = n)",
         "status": "done (iteration 515: zetaExcess_tsum_remainder_eq_lower_iff, "
                   "commutator_zeta_remainder_eq_lower_iff)"},
        {"id": "ncg-516", "lean_module": "ZetaNoncommutative.SpectralZetaDeterminant",
         "goal": "n > 2, lam1 >= n/2 => (R_m = 2(n-1)g^(m+1)/((n-1)^m(n-2)) <-> "
                 "lam1 = n/2 or lam1 = n)",
         "status": "done (iteration 516: zetaExcess_tsum_remainder_eq_uniform_iff, "
                   "commutator_zeta_remainder_eq_uniform_iff)"},
        {"id": "ncg-517", "lean_module": "ZetaNoncommutative.SpectralZetaDeterminant",
         "goal": "n > 2, n/2 <= lam <= mu <= n => R_m(mu) <= R_m(lam)",
         "status": "done (iteration 517: zetaExcess_tsum_remainder_antitone, "
                   "commutator_zeta_remainder_antitone)"},
        {"id": "ncg-518", "lean_module": "ZetaNoncommutative.SpectralZetaDeterminant",
         "goal": "n > 2, n/2 <= lam < mu <= n => R_m(mu) < R_m(lam)",
         "status": "done (iteration 518: zetaExcess_tsum_remainder_strictAnti_lam, "
                   "commutator_zeta_remainder_strictAnti_lam)"},
        {"id": "ncg-519", "lean_module": "ZetaNoncommutative.SpectralZetaDeterminant",
         "goal": "n > 2, lam, mu in [n/2, n], R_m(lam) = R_m(mu) => lam = mu",
         "status": "done (iteration 519: zetaExcess_tsum_remainder_inj_lam, "
                   "commutator_zeta_remainder_inj_lam)"},
        {"id": "ncg-520", "lean_module": "ZetaNoncommutative.SpectralZetaDeterminant",
         "goal": "n > 2, on [n/2, n]: R_m StrictAntiOn; R_m(lam) < R_m(mu) <=> mu < lam",
         "status": "done (iteration 520: zetaExcess_tsum_remainder_strictAntiOn, "
                   "zetaExcess_tsum_remainder_lt_iff)"},
        {"id": "ncg-521", "lean_module": "ZetaNoncommutative.SpectralZetaDeterminant",
         "goal": "n > 2, on [n/2, n]: R_m(lam) <= R_m(mu) <=> mu <= lam; Connes lt_iff",
         "status": "done (iteration 521: zetaExcess_tsum_remainder_le_iff, "
                   "commutator_zeta_remainder_lt_iff)"},
        {"id": "ncg-522", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n > 2, on [n/2, n]: R_m InjOn; Connes R_m(q_E) <= R_m(q_F) <=> lam_F <= lam_E",
         "status": "done (iteration 522: zetaExcess_tsum_remainder_injOn, "
                   "commutator_zeta_remainder_le_iff)"},
        {"id": "ncg-523", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n > 2, lam in [n/2, n]: R_m(lam) <= R_m(n/2); Connes version for q_E",
         "status": "done (iteration 523: zetaExcess_tsum_remainder_le_half, "
                   "commutator_zeta_remainder_le_half)"},
        {"id": "ncg-524", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n > 2, lam in (n/2, n]: R_m(lam) < R_m(n/2); Connes version for q_E",
         "status": "done (iteration 524: zetaExcess_tsum_remainder_lt_half, "
                   "commutator_zeta_remainder_lt_half)"},
        {"id": "ncg-537", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n > 2, lam >= n/2: R_{m+1}^2 = R_m R_{m+2}; Connes version for q_E",
         "status": "done (iteration 537: zetaExcess_tsum_remainder_sq_eq_mul, "
                   "commutator_zeta_remainder_sq_eq_mul)"},
        {"id": "ncg-538", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n > 2, lam >= n/2: (n-1)^k R_{m+k} = (n-lam)^k R_m; Connes version for q_E",
         "status": "done (iteration 538: zetaExcess_tsum_remainder_shift, "
                   "commutator_zeta_remainder_shift)"},
        {"id": "ncg-539", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n > 2, lam >= n/2, a+b = c+d: R_a R_b = R_c R_d; Connes version for q_E",
         "status": "done (iteration 539: zetaExcess_tsum_remainder_mul_eq_of_add_eq, "
                   "commutator_zeta_remainder_mul_eq_of_add_eq)"},
        {"id": "ncg-540", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n > 2, n/2 <= lam <= n: HasSum R_m ((n-1)^2 (n-lam)/(lam-1)^2); Connes q_E",
         "status": "done (iteration 540: zetaExcess_tsum_remainder_hasSum, "
                   "commutator_zeta_remainder_hasSum)"},
        {"id": "ncg-541", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n > 2, n/2 <= lam <= n: tsum R_m = 0 iff lam = n; Connes q_E version",
         "status": "done (iteration 541: zetaExcess_tsum_remainder_tsum_eq_zero_iff, "
                   "commutator_zeta_remainder_tsum_eq_zero_iff)"},
        {"id": "ncg-542", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n > 2, n/2 <= lam <= n: tsum R_m <= 2n(n-1)^2/(n-2)^2; Connes q_E version",
         "status": "done (iteration 542: zetaExcess_tsum_remainder_tsum_le, "
                   "commutator_zeta_remainder_tsum_le)"},
        {"id": "ncg-543", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n > 2, n/2 <= lam <= mu <= n: total R(mu) <= total R(lam); Connes version",
         "status": "done (iteration 543: zetaExcess_tsum_remainder_tsum_antitone, "
                   "commutator_zeta_remainder_tsum_antitone)"},
        {"id": "ncg-544", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n > 2, n/2 <= lam <= n: n - lam <= total R(lam); Connes version",
         "status": "done (iteration 544: zetaExcess_tsum_remainder_tsum_ge_gap, "
                   "commutator_zeta_remainder_tsum_ge_gap)"},
        {"id": "ncg-545", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n > 2, n/2 <= lam <= n: total R(lam) <= 4(n-1)^2 (n-lam)/(n-2)^2; Connes",
         "status": "done (iteration 545: zetaExcess_tsum_remainder_tsum_le_gap, "
                   "commutator_zeta_remainder_tsum_le_gap)"},
        {"id": "ncg-546", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n > 2, n/2 <= lam < mu <= n: total R strictly antitone, injective; Connes",
         "status": "done (iteration 546: zetaExcess_tsum_remainder_tsum_strictAnti, "
                   "zetaExcess_tsum_remainder_tsum_injective, "
                   "commutator_zeta_remainder_tsum_injective)"},
        {"id": "ncg-547", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n > 2, n/2 <= lam <= mu <= n: R(lam) - R(mu) >= mu - lam; Connes",
         "status": "done (iteration 547: zetaExcess_tsum_remainder_tsum_sub_ge, "
                   "commutator_zeta_remainder_tsum_sub_ge)"},
        {"id": "ncg-548", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n > 2, n/2 <= lam <= mu <= n: R(lam) - R(mu) <= L (mu - lam); Connes",
         "status": "done (iteration 548: zetaExcess_tsum_remainder_tsum_sub_le, "
                   "commutator_zeta_remainder_tsum_sub_le)"},
        {"id": "ncg-549", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n > 2, lam, mu in [n/2, n]: R((lam+mu)/2) <= (R(lam)+R(mu))/2; Connes",
         "status": "done (iteration 549: zetaExcess_tsum_remainder_tsum_midpoint_convex, "
                   "commutator_zeta_remainder_tsum_midpoint_convex)"},
        {"id": "ncg-550", "lean_module": "ZetaNoncommutative.ConnesDiracTriple",
         "goal": "n > 2, lam, mu in [n/2, n], t in [0,1]: "
                 "R(t lam + (1-t) mu) <= t R(lam) + (1-t) R(mu); Connes",
         "status": "done (iteration 550: zetaExcess_tsum_remainder_tsum_convex, "
                   "commutator_zeta_remainder_tsum_convex)"},
    ]
    (BENCH / "spectral_zeta_aide2_tasks.json").write_text(json.dumps(tasks, indent=2) + "\n")

    L = []
    L.append("# Spectral zeta / Connes Dirac numerics (iteration 23)\n")
    L.append("Yau's conjecture is OPEN. These numerics are consistency checks, not proofs.\n")
    L.append("## Validation: n=2 Clifford torus (exact vs smooth-cutoff fit)\n")
    L.append("| quantity | exact | smooth fit |\n|---|---|---|")
    L.append(f"| zeta(0) | {ex['zeta0']:.6f} | {t2['zeta0']:.6f} |")
    L.append(f"| log det' | {ex['log_det_prime']:.6f} | {t2['log_det_prime']:.6f} |")
    for s in ["2.0", "3.0"]:
        L.append(f"| zeta({s}) | {ex['zeta'][s]:.6f} | {t2['zeta'][s]['value']:.6f} |")
    L.append("\n## Clifford S^k x S^{n-k} (SMOOTH-CUTOFF FIT, approximate)\n")
    L.append("| n | k | lambda1 | mult | zeta(0) | zeta(3) | log det' (spread) | sum comm |")
    L.append("|---|---|---|---|---|---|---|---|")
    for r in cliff:
        L.append(f"| {r['n']} | {r['k']} | {r['lambda1']:.4f} | {r['lambda1_mult']:.0f} | "
                 f"{r['zeta0']:.4f} | {r['zeta']['3.0']['value']:.5f} | "
                 f"{r['log_det_prime']:.4f} ({r['log_det_prime_fit_spread']:.1e})"
                 f"{'' if r['fit_reliable'] else ' UNRELIABLE'} | "
                 f"{r['commutator_sum']:.1f} |")
    L.append("\nSpread = max-min over three cutoff scales; UNRELIABLE if > 1e-2 (thin S^1 "
             "factors at large n). Odd-n check: zeta(0) should be exactly -1.")
    L.append("\nAll Clifford lambda1 = n exactly, so the zeta excess delta(s) = 0.\n")
    L.append("## Lawson xi_{g,1} (MODEL; FEM unconverged; g>=13 extrapolated)\n")
    L.append(f"Area model A(g) = 8 pi - c/g with c = {c_area:.3f}.\n")
    L.append("| g | method | lambda1 | zeta(0)=chi/6-1 (exact) | log det' (model) |")
    L.append("|---|---|---|---|---|")
    for r in lawson:
        L.append(f"| {r['genus']} | {r['method']} | {r['lambda1']:.4f} | "
                 f"{r['zeta0_exact_anomaly']:.4f} | {r['log_det_prime']:.3f} |")
    L.append("\nFEM deviations of lambda1 from 2 are discretisation error; "
             "Choe-Soret prove lambda1 = 2.\n")
    L.append("## Cartan-Munzner (lambda1 = n by theorem; spectra unavailable)\n")
    L.append("| g | (m1,m2) | n | |A|^2 | R | R/4 (Dirac^2 lower bound) |")
    L.append("|---|---|---|---|---|---|")
    for r in cm:
        L.append(f"| {r['g']} | ({r['m1']},{r['m2']}) | {r['n']} | {r['second_form_sq']} | "
                 f"{r['scalar_curvature']} | {r['dirac_sq_lower_R_over_4']:.2f} |")
    L.append("\n## Iteration 2: finite-spectrum -zeta'(0) = sum log lambda (EXACT sums)\n")
    L.append("Truncated Clifford spectra (lam <= 60); central difference vs Lean identity "
             "`neg_zetaTrunc_deriv_zero`. These are truncated sums, NOT regularised log det'.\n")
    L.append("| n | k | #eigs | -zeta_N'(0) (FD) | sum log lam | rel err | log(n/lam1) |")
    L.append("|---|---|---|---|---|---|---|")
    for r in fin:
        L.append(f"| {r['n']} | {r['k']} | {r['N_eigs']:.0f} | {r['neg_zeta_prime0_fd']:.6e} | "
                 f"{r['sum_log_lambda']:.6e} | {r['rel_err']:.1e} | "
                 f"{r['logdet_shift_log_n_over_lam1']:.1e} |")
    L.append("\n## Iteration 3: excess vs log det' shift (EXACT, hypothetical lam1)\n")
    L.append("Lean `zetaExcess_le_logdet_shift`: delta(s) <= s log(n/lam1) lam1^{-s}. "
             "lam1 ranges over [n/2, n]; these are NOT spectra of known minimal surfaces "
             "(all known examples have lam1 = n).\n")
    L.append("| s | #cases | all hold | max ratio delta/bound | min ratio |")
    L.append("|---|---|---|---|---|")
    for s_ in S_VALUES:
        rs = [r for r in exl if r["s"] == s_]
        rat = [r["ratio"] for r in rs if r["ratio"] is not None]
        L.append(f"| {s_} | {len(rs)} | {all(r['holds'] for r in rs)} | "
                 f"{max(rat):.4f} | {min(rat):.4f} |")
    L.append("\nRatio -> 1 as lam1 -> n (first-order tightness).")
    L.append("\n## Iteration 4: two-sided sandwich (EXACT, hypothetical lam1)\n")
    L.append("Lean chain: s(1-lam1/n)n^{-s} <= s log(n/lam1) n^{-s} <= delta(s) <= "
             "s log(n/lam1) lam1^{-s}. Width ratio upper/lower = (n/lam1)^s.\n")
    L.append("| s | #cases | all hold | max width ratio (lam1=n/2) |")
    L.append("|---|---|---|---|")
    for s_ in S_VALUES:
        rs = [r for r in sw if r["s"] == s_]
        wr = [r["width_ratio"] for r in rs if r["width_ratio"] is not None]
        L.append(f"| {s_} | {len(rs)} | {all(r['holds'] for r in rs)} | {max(wr):.4f} |")
    L.append("\n## Iteration 5: lam1 recovery from an excess bound (EXACT, hypothetical)\n")
    L.append("Lean `lam1_ge_of_excess_le`: delta(s) <= eps => lam1 >= n exp(-eps n^s/s). "
             "Here eps = delta(s) exactly; slack = lam1 - bound. Small s gives the "
             "tightest recovery. `commutator_energy_window` checked on the same grid.\n")
    L.append("| s | #cases | all hold | window holds | max slack | max slack/n |")
    L.append("|---|---|---|---|---|---|")
    for s_ in S_VALUES:
        rs = [r for r in rec5 if r["s"] == s_]
        L.append(f"| {s_} | {len(rs)} | {all(r['holds'] for r in rs)} | "
                 f"{all(r['comm_window_holds'] for r in rs)} | "
                 f"{max(r['slack'] for r in rs):.4f} | "
                 f"{max(r['slack'] / r['n'] for r in rs):.4f} |")
    L.append("\n## Iteration 6: uniform excess ceiling on [n/2, n] (EXACT, hypothetical)\n")
    L.append("Lean `zetaExcess_le_half_window`: n/2 <= lam1 => delta(s) <= (2^s-1) n^-s; "
             "equality at lam1 = n/2. `lam1_window_of_deficit_le` checked with eta = n - lam1.\n")
    L.append("| s | #cases | all hold | deficit window holds | max delta/ceiling |")
    L.append("|---|---|---|---|---|")
    for s_ in S_VALUES:
        rs = [r for r in hw6 if r["s"] == s_]
        L.append(f"| {s_} | {len(rs)} | {all(r['holds'] for r in rs)} | "
                 f"{all(r['deficit_window_holds'] for r in rs)} | "
                 f"{max(r['ratio'] for r in rs):.6f} |")
    L.append("\n## Iteration 7: log det' window and commutator ceiling\n")
    lw = [r for r in w7 if r["family"] == "hypothetical_logdet_window"]
    cc = [r for r in w7 if r["family"] == "clifford_comm_ceiling"]
    L.append(f"- `logdet_shift_window` (EXACT, hypothetical lam1 in [n/2,n]): {len(lw)} cases, "
             f"all hold = {all(r['holds'] for r in lw)}, "
             f"max shift = {max(r['logdet_shift'] for r in lw):.6f} (log 2 = {np.log(2):.6f}).")
    L.append(f"- `commSq_le_dim` (Clifford S^k x S^(n-k), sampled points): {len(cc)} tori, "
             f"all hold = {all(r['holds'] for r in cc)}, "
             f"max single commSq = {max(r['max_commSq'] for r in cc):.6f}, "
             f"max |sum - n| = {max(r['sum_err'] for r in cc):.2e}.")
    L.append("\n## Iteration 8: heat-trace excess and commutator quotient\n")
    L.append(f"- `heatExcess_pos` / `heatExcess_le_half_window` / `commutator_quotient_window` "
             f"(EXACT, hypothetical lam1 in [n/2,n], t in {{0.1,0.5,1,2}}): {len(h8)} cases, "
             f"all hold = {all(r['holds'] for r in h8)}, "
             f"max excess/ceiling = "
             f"{max(r['heat_excess'] / r['ceiling'] for r in h8):.6f}.")
    L.append("\n## Iteration 9: heat-excess tangent sandwich and relative deficit\n")
    L.append(f"- `heatExcess_ge_tangent` / `heatExcess_le_tangent` / `lam1_ge_of_heatExcess_le` / "
             f"`lam1_window_of_relative_deficit` (EXACT, hypothetical lam1 in [n/2,n], "
             f"t in {{0.1,0.5,1,2}}): {len(h9)} cases, all hold = {all(r['holds'] for r in h9)}, "
             f"max (lam1 - recovery bound) = "
             f"{max(r['lambda1'] - r['recovery_bound'] for r in h9):.3e} overall, "
             f"{max(r['lambda1'] - r['recovery_bound'] for r in h9 if r['t'] == 0.1):.4f} "
             f"at t = 0.1 (factor e^(tn)/t makes recovery useful only for small t).")
    L.append("\n## Iteration 10: log det' recovery and pinched Dirac equality\n")
    lr = [r for r in r10 if r["family"] == "hypothetical_logdet_recovery"]
    dp = [r for r in r10 if r["family"] == "dirac_pinched_equality"]
    L.append(f"- `lam1_ge_of_logdet_shift_le` (EXACT, hypothetical lam1 in [n/2,n], "
             f"eps = log(n/lam1) + slack, slack in {{0,0.05,0.2}}): {len(lr)} cases, "
             f"all hold = {all(r['holds'] for r in lr)} (equality at slack 0).")
    L.append(f"- `dirac_sq_pinched_eq` (RANDOM ALGEBRAIC DATA, not geometry): n = 2..10, "
             f"all hold = {all(r['holds'] for r in dp)}; random min gap = "
             f"{min(r['min_gap_random'] for r in dp):.3e} > 0, Clifford |A|^2 = n gap = 0.")
    L.append("\n## Iteration 11: relative log det' bound and pinched Dirac stability\n")
    rl = [r for r in r11 if r["family"] == "hypothetical_logdet_relative"]
    ps = [r for r in r11 if r["family"] == "dirac_pinched_stable"]
    L.append(f"- `logdet_shift_le_relative` (EXACT, hypothetical lam1 in [n/2,n]): {len(rl)} "
             f"cases, all hold = {all(r['holds'] for r in rl)}; max slack "
             f"{max(r['slack'] for r in rl):.4f} (at lam1 = n/2: 1 - log 2).")
    L.append(f"- `dirac_sq_pinched_stable` (RANDOM ALGEBRAIC DATA, eps in {{0,0.5,2}}): "
             f"{len(ps)} cases, all hold = {all(r['holds'] for r in ps)}; min gap "
             f"{min(r['min_gap'] for r in ps):.3e}.")
    L.append("\n## Iteration 12: log det' sandwich and near-pinched Dirac\n")
    sl = [r for r in r12 if r["family"] == "hypothetical_logdet_sandwich"]
    npd = [r for r in r12 if r["family"] == "dirac_near_pinched"]
    L.append(f"- `relative_le_logdet_shift` with `logdet_shift_le_relative` (EXACT, hypothetical "
             f"lam1 in [n/2,n]): {len(sl)} cases, all hold = {all(r['holds'] for r in sl)}; "
             f"max lower slack {max(r['lower_slack'] for r in sl):.4f} (lam1 = n/2: "
             f"log 2 - 1/2).")
    L.append(f"- `dirac_sq_near_pinched` (RANDOM ALGEBRAIC DATA, tightest eta): {len(npd)} "
             f"cases, all hold = {all(r['holds'] for r in npd)}; min slack "
             f"{min(r['min_slack'] for r in npd):.3e}.")
    L.append("\n## Iteration 13: factor-2 log det' comparability and commutator ratio\n")
    tr = [r for r in r13 if r["family"] == "hypothetical_logdet_two_relative"]
    cr = [r for r in r13 if r["family"] == "commutator_logdet_ratio"]
    L.append(f"- `logdet_shift_le_two_relative` (EXACT, hypothetical lam1 in [n/2,n]): "
             f"{len(tr)} cases, all hold = {all(r['holds'] for r in tr)}; max slack "
             f"{max(r['slack'] for r in tr):.4f} (lam1 = n/2: 1 - log 2).")
    L.append(f"- `commutator_logdet_ratio` (RANDOM ALGEBRAIC DATA): {len(cr)} cases, all hold "
             f"= {all(r['holds'] for r in cr)}; max abs err "
             f"{max(r['max_abs_err'] for r in cr):.1e}.")
    L.append("\n## Iteration 14: linear heat-excess window and commutator log det' window\n")
    hw = [r for r in r14 if r["family"] == "hypothetical_heat_window_linear"]
    cw = [r for r in r14 if r["family"] == "commutator_logdet_window"]
    L.append(f"- `heatExcess_le_window_linear` (EXACT, hypothetical lam1 in [n/2,n], "
             f"t in [0,3]): {len(hw)} cases, all hold = {all(r['holds'] for r in hw)}; "
             f"min slack {min(r['min_slack'] for r in hw):.2e} (0 at t = 0 or lam1 = n).")
    L.append(f"- `commutator_logdet_window` (RANDOM ALGEBRAIC DATA): {len(cw)} cases, all hold "
             f"= {all(r['holds'] for r in cw)}; min slack "
             f"{min(r['min_slack'] for r in cw):.2e}.")
    L.append("\n## Iteration 15: heat excess vs log det' shift and commutator heat window\n")
    hl = [r for r in r15 if r["family"] == "hypothetical_heat_logdet_window"]
    ch = [r for r in r15 if r["family"] == "commutator_heat_window"]
    L.append(f"- `heatExcess_le_logdet_shift_window` (EXACT, hypothetical lam1 in [n/2,n], "
             f"t in [0,3]): {len(hl)} cases, all hold = {all(r['holds'] for r in hl)}; "
             f"min slack {min(r['min_slack'] for r in hl):.2e} (0 at t = 0 or lam1 = n).")
    L.append(f"- `commutator_heat_window` (RANDOM ALGEBRAIC DATA, t in [0,3]): {len(ch)} "
             f"cases, all hold = {all(r['holds'] for r in ch)}; min slack "
             f"{min(r['min_slack'] for r in ch):.2e}.")
    L.append("\n## Iteration 16: heat excess bounded below by the log det' shift\n")
    hl = [r for r in r16 if r["family"] == "hypothetical_heat_logdet_lower"]
    ch = [r for r in r16 if r["family"] == "commutator_heat_logdet_lower"]
    L.append(f"- `logdet_shift_window_le_heatExcess` (EXACT, hypothetical lam1 in [n/2,n], "
             f"t in [0,3]): {len(hl)} cases, all hold = {all(r['holds'] for r in hl)}; "
             f"min slack {min(r['min_slack'] for r in hl):.2e}; observed ratio "
             f"heatExcess/(t n log(n/lam1)) in [{min(r['ratio_min'] for r in hl):.2e}, "
             f"{max(r['ratio_max'] for r in hl):.2e}] (grid only).")
    L.append(f"- `commutator_heat_logdet_lower` (RANDOM ALGEBRAIC DATA, t in [0,3]): {len(ch)} "
             f"cases, all hold = {all(r['holds'] for r in ch)}; min slack "
             f"{min(r['min_slack'] for r in ch):.2e}.")
    L.append("\n## Iteration 17: heat excess antitone in lam1; commutator transfer\n")
    ha = [r for r in r17 if r["family"] == "hypothetical_heat_anti_lam1"]
    ca = [r for r in r17 if r["family"] == "commutator_heat_le_of_comm_lower"]
    L.append(f"- `heatExcess_anti_lam1` (EXACT, hypothetical lam <= mu in [0,n], t in [0,3]): "
             f"{len(ha)} cases, all hold = {all(r['holds'] for r in ha)}, strict for t > 0 = "
             f"{all(r['strict_holds'] for r in ha)}; min slack "
             f"{min(r['min_slack'] for r in ha):.2e} (0 at t = 0 or lam = mu).")
    L.append(f"- `commutator_heat_le_of_comm_lower` (RANDOM ALGEBRAIC DATA, assumed c <= q): "
             f"{len(ca)} cases, all hold = {all(r['holds'] for r in ca)}; min slack "
             f"{min(r['min_slack'] for r in ca):.2e}.")
    L.append("\n## Iteration 18: zeta excess antitone in lam1; commutator transfer\n")
    za = [r for r in r18 if r["family"] == "hypothetical_zeta_anti_lam1"]
    cz = [r for r in r18 if r["family"] == "commutator_zeta_le_of_comm_lower"]
    L.append(f"- `zetaExcess_anti_lam1` (EXACT, hypothetical 0 < lam <= mu in [0.1n,n], "
             f"s in {{0,..,3}}): {len(za)} cases, all hold = {all(r['holds'] for r in za)}, "
             f"strict for s > 0 = {all(r['strict_holds'] for r in za)}; min slack "
             f"{min(r['min_slack'] for r in za):.2e} (0 at s = 0 or lam = mu).")
    L.append(f"- `commutator_zeta_le_of_comm_lower` (RANDOM ALGEBRAIC DATA, assumed 0 < c <= q): "
             f"{len(cz)} cases, all hold = {all(r['holds'] for r in cz)}; min slack "
             f"{min(r['min_slack'] for r in cz):.2e}.")
    L.append("\n## Iteration 19: excesses monotone in n; gap detection by zeta sign\n")
    mn = [r for r in r19 if r["family"] == "hypothetical_excess_mono_n"]
    gd = [r for r in r19 if r["family"] == "commutator_zeta_nonpos_iff"]
    L.append(f"- `zetaExcess_mono_n` / `heatExcess_mono_n` (EXACT, hypothetical lam in "
             f"[n/2,n], m in [n,2n]): {len(mn)} cases, all hold = "
             f"{all(r['holds'] for r in mn)}; min slack zeta "
             f"{min(r['min_slack_zeta'] for r in mn):.2e}, heat "
             f"{min(r['min_slack_heat'] for r in mn):.2e}.")
    L.append(f"- `commutator_zeta_nonpos_iff` (RANDOM ALGEBRAIC DATA, s > 0): {len(gd)} cases, "
             f"all hold = {all(r['holds'] for r in gd)}. Restates the gap; does not test Yau.")
    L.append("\n## Iteration 20: excess cocycle; gap detection by heat sign\n")
    cc = [r for r in r20 if r["family"] == "hypothetical_excess_cocycle"]
    hg = [r for r in r20 if r["family"] == "commutator_heat_nonpos_iff"]
    L.append(f"- `zetaExcess_cocycle` / `heatExcess_cocycle` (EXACT identity, hypothetical lam "
             f"in [n/2,n], m in [n/4,2n]): {len(cc)} cases, all hold = "
             f"{all(r['holds'] for r in cc)}; max float residual zeta "
             f"{max(r['max_residual_zeta'] for r in cc):.1e}, heat "
             f"{max(r['max_residual_heat'] for r in cc):.1e}.")
    L.append(f"- `commutator_heat_nonpos_iff` (RANDOM ALGEBRAIC DATA, t > 0): {len(hg)} cases, "
             f"all hold = {all(r['holds'] for r in hg)}. Restates the gap; does not test Yau.")
    L.append("\n## Iteration 21: excess antisymmetry; gap detection by log det' sign\n")
    an = [r for r in r21 if r["family"] == "hypothetical_excess_antisymm"]
    lg = [r for r in r21 if r["family"] == "commutator_logdet_nonpos_iff"]
    L.append(f"- `zetaExcess_antisymm` / `heatExcess_antisymm` (EXACT identity, hypothetical "
             f"lam in [n/2,n]): {len(an)} cases, all hold = {all(r['holds'] for r in an)}.")
    L.append(f"- `commutator_logdet_nonpos_iff` (RANDOM ALGEBRAIC DATA, lam1 in [n/2,n]): "
             f"{len(lg)} cases, all hold = {all(r['holds'] for r in lg)}. Restates the gap; "
             f"does not test Yau.")
    L.append("\n## Iteration 22: log det' cocycle; strict order in lam1\n")
    cy = [r for r in r22 if r["family"] == "hypothetical_logdet_cocycle"]
    so = [r for r in r22 if r["family"] == "commutator_logdet_strict_anti"]
    L.append(f"- `logdet_shift_cocycle` (EXACT identity, hypothetical lam, m): {len(cy)} cases, "
             f"all hold = {all(r['holds'] for r in cy)}, max residual "
             f"{max(r['max_residual'] for r in cy):.1e}.")
    L.append(f"- `commutator_logdet_strict_anti` (RANDOM ALGEBRAIC DATA, lam in [n/2,n]): "
             f"{len(so)} cases, all hold = {all(r['holds'] for r in so)}. Algebra; "
             f"does not test Yau.")
    L.append("\n## Iteration 23: log det' injectivity; strict monotonicity in n\n")
    ij = [r for r in r23 if r["family"] == "commutator_logdet_inj"]
    mn = [r for r in r23 if r["family"] == "hypothetical_logdet_mono_n"]
    L.append(f"- `commutator_logdet_inj` (RANDOM ALGEBRAIC DATA, lam in [n/2,n]): {len(ij)} "
             f"cases, all hold = {all(r['holds'] for r in ij)}. Algebra; does not test Yau.")
    L.append(f"- `logdet_shift_strict_mono_n` (EXACT, hypothetical lam, n -> n+1): {len(mn)} "
             f"cases, all hold = {all(r['holds'] for r in mn)}, min increase "
             f"{min(r['min_increase'] for r in mn):.3e}.")
    L.append("\n## Iteration 25: excess vanishing characterises lam1 = n\n")
    cv = [r for r in r25 if r["family"] == "clifford_excess_vanishing"]
    hp = [r for r in r25 if r["family"] == "hypothetical_excess_pos_and_zeta_inj"]
    L.append(f"- `heatExcess_eq_zero_iff` / `zetaExcess_eq_zero_iff` on Clifford tori (EXACT "
             f"SPECTRUM, lam1 = n): {len(cv)} cases, all vanish = {all(r['holds'] for r in cv)}, "
             f"max |excess| {max(r['max_abs_excess'] for r in cv):.1e}.")
    L.append(f"- Strict positivity below n + `commutator_zeta_inj` (HYPOTHETICAL lam in [n/2,n), "
             f"RANDOM ALGEBRAIC DATA): {len(hp)} cases, all hold = "
             f"{all(r['holds'] for r in hp)}. Algebra; does not test Yau.")
    L.append("\n## Iteration 26: two-sided zeta-excess window for the commutator quotient\n")
    L.append(f"- `zetaExcess_nonneg` + `commutator_zeta_window` (HYPOTHETICAL lam in [n/2,n], "
             f"RANDOM ALGEBRAIC DATA, s in 0..3): {len(r26)} cases, all hold = "
             f"{all(r['holds'] for r in r26)}, min upper slack "
             f"{min(r['min_upper_slack'] for r in r26):.1e} (equality at lam = n/2).")
    L.append("\n## Iteration 27: strict zeta-excess ceiling inside the open window\n")
    L.append(f"- `zetaExcess_lt_half_window` + `commutator_zeta_window_strict` (HYPOTHETICAL "
             f"lam in (n/2,n], RANDOM ALGEBRAIC DATA, s in 0.5..3): {len(r27)} cases, all hold = "
             f"{all(r['holds'] for r in r27)}, min strict gap "
             f"{min(r['min_strict_gap'] for r in r27):.2e}; boundary lam = n/2 equality err "
             f"{max(r['boundary_equality_err'] for r in r27):.1e}. Algebra; does not test Yau.")
    L.append("\n## Iteration 28: strict heat and log det' ceilings inside the open window\n")
    L.append(f"- `heatExcess_lt_half_window` + `logdet_shift_lt_log_two` + "
             f"`commutator_heat_logdet_strict` (HYPOTHETICAL lam in (n/2,n], RANDOM ALGEBRAIC "
             f"DATA, t in 0.05..2): {len(r28)} cases, all hold = {all(r['holds'] for r in r28)}, "
             f"min heat gap {min(r['min_heat_gap'] for r in r28):.2e}, min log det' gap "
             f"{min(r['min_logdet_gap'] for r in r28):.2e}. Algebra; does not test Yau.")
    L.append("\n## Iteration 29: s = 1 zeta excess as a commutator deficit\n")
    L.append(f"- `zetaExcess_one` + `commutator_zeta_one_deficit` (HYPOTHETICAL lam in (0,n], "
             f"RANDOM ALGEBRAIC DATA): {len(r29)} cases, all hold = "
             f"{all(r['holds'] for r in r29)}, max rel err "
             f"{max(r['max_rel_err'] for r in r29):.1e}; lam = n gives zero excess. "
             f"Algebra; does not test Yau.")
    L.append("\n## Iteration 30: s = 2 zeta excess factors through s = 1\n")
    L.append(f"- `zetaExcess_two_factor` + `commutator_zeta_two_factor` (HYPOTHETICAL lam in "
             f"(0,n], RANDOM ALGEBRAIC DATA): {len(r30)} cases, all hold = "
             f"{all(r['holds'] for r in r30)}, max rel err "
             f"{max(r['max_rel_err'] for r in r30):.1e}. Algebra; does not test Yau.")
    L.append("\n## Iteration 31: s = 1 excess is linearly equivalent to the gap on [n/2, n]\n")
    L.append(f"- `zetaExcess_one_gap_sandwich` + `commutator_gap_zeta_one_sandwich` (HYPOTHETICAL "
             f"lam in [n/2,n], RANDOM ALGEBRAIC DATA): {len(r31)} cases, all hold = "
             f"{all(r['holds'] for r in r31)}; min slacks lower "
             f"{min(r['min_lower_slack'] for r in r31):.1e}, upper "
             f"{min(r['min_upper_slack'] for r in r31):.1e} (lower tight at lam = n, upper at "
             f"lam = n/2). Algebra; does not test Yau.")
    L.append("\n## Iteration 32: log det' shift sandwiched by the s = 1 zeta excess\n")
    L.append(f"- `logdet_shift_zeta_one_sandwich` + `commutator_logdet_zeta_one_window` "
             f"(HYPOTHETICAL lam in [n/2,n], RANDOM ALGEBRAIC DATA): {len(r32)} cases, all hold = "
             f"{all(r['holds'] for r in r32)}; (n/2) delta(1) <= log(n/lam) <= n delta(1), min "
             f"slacks lower {min(r['min_lower_slack'] for r in r32):.1e}, upper "
             f"{min(r['min_upper_slack'] for r in r32):.1e} (both tight at lam = n). "
             f"Algebra; does not test Yau.")
    L.append("\n## Iteration 33: s = 2 excess comparable to s = 1 excess on [n/2, n]\n")
    L.append(f"- `zetaExcess_two_one_window` + `commutator_zeta_two_one_window` "
             f"(HYPOTHETICAL lam in [n/2,n], RANDOM ALGEBRAIC DATA): {len(r33)} cases, all hold = "
             f"{all(r['holds'] for r in r33)}; (2/n) delta(1) <= delta(2) <= (3/n) delta(1), min "
             f"slacks lower {min(r['min_lower_slack'] for r in r33):.1e}, upper "
             f"{min(r['min_upper_slack'] for r in r33):.1e} (both tight at lam = n). "
             f"Algebra; does not test Yau.")
    L.append("\n## Iteration 34: s = 2 excess sandwiched by the log det' shift on [n/2, n]\n")
    L.append(f"- `zetaExcess_two_logdet_window` + `commutator_zeta_two_logdet_window` "
             f"(HYPOTHETICAL lam in [n/2,n], RANDOM ALGEBRAIC DATA): {len(r34)} cases, all hold = "
             f"{all(r['holds'] for r in r34)}; (2/n^2) log(n/lam) <= delta(2) <= "
             f"(6/n^2) log(n/lam), min slacks lower {min(r['min_lower_slack'] for r in r34):.1e}, "
             f"upper {min(r['min_upper_slack'] for r in r34):.1e} (both tight at lam = n). "
             f"Algebra; does not test Yau.")
    L.append("\n## Iteration 35: s = 3 excess comparable to s = 1 excess on [n/2, n]\n")
    L.append(f"- `zetaExcess_three_factor` (exact) + `zetaExcess_three_one_window` + "
             f"`commutator_zeta_three_one_window` (HYPOTHETICAL lam in [n/2,n], RANDOM ALGEBRAIC "
             f"DATA): {len(r35)} cases, all hold = {all(r['holds'] for r in r35)}; "
             f"(3/n^2) delta(1) <= delta(3) <= (7/n^2) delta(1), min slacks lower "
             f"{min(r['min_lower_slack'] for r in r35):.1e}, upper "
             f"{min(r['min_upper_slack'] for r in r35):.1e} (both tight at lam = n). "
             f"Algebra; does not test Yau.")
    L.append("\n## Iteration 36: s = 3 excess comparable to s = 2 excess on [n/2, n]\n")
    lo_r = min(r["n_ratio_range"][0] for r in r36)
    hi_r = max(r["n_ratio_range"][1] for r in r36)
    L.append(f"- `zetaExcess_three_two_window` + `commutator_zeta_three_two_window` (HYPOTHETICAL "
             f"lam in [n/2,n), RANDOM ALGEBRAIC DATA): {len(r36)} cases, all hold = "
             f"{all(r['holds'] for r in r36)}; (3/(2n)) delta(2) <= delta(3) <= (7/(3n)) delta(2), "
             f"min slacks lower {min(r['min_lower_slack'] for r in r36):.1e}, upper "
             f"{min(r['min_upper_slack'] for r in r36):.1e}; n*delta(3)/delta(2) observed in "
             f"[{lo_r:.4f}, {hi_r:.4f}] vs bounds [1.5, 2.3333] (upper tight at lam = n/2, "
             f"lower approached as lam -> n). Algebra; does not test Yau.")
    L.append("\n## Iteration 37: s = 4 excess comparable to s = 2 excess on [n/2, n]\n")
    lo_r = min(r["n2_ratio_range"][0] for r in r37)
    hi_r = max(r["n2_ratio_range"][1] for r in r37)
    L.append(f"- `zetaExcess_four_two_window` + `commutator_zeta_four_two_window` (HYPOTHETICAL "
             f"lam in [n/2,n), RANDOM ALGEBRAIC DATA): {len(r37)} cases, all hold = "
             f"{all(r['holds'] for r in r37)}; (2/n^2) delta(2) <= delta(4) <= (5/n^2) delta(2), "
             f"min slacks lower {min(r['min_lower_slack'] for r in r37):.1e}, upper "
             f"{min(r['min_upper_slack'] for r in r37):.1e}; factorization residual max "
             f"{max(r['max_factor_residual'] for r in r37):.1e}; n^2*delta(4)/delta(2) observed "
             f"in [{lo_r:.4f}, {hi_r:.4f}] vs bounds [2, 5] (upper tight at lam = n/2, lower "
             f"approached as lam -> n). Algebra; does not test Yau.")
    L.append("\n## Iteration 38: s = 4 excess comparable to s = 3 excess on [n/2, n]\n")
    lo_r = min(r["n_ratio_range"][0] for r in r38)
    hi_r = max(r["n_ratio_range"][1] for r in r38)
    L.append(f"- `zetaExcess_four_three_window` + `commutator_zeta_four_three_window` "
             f"(HYPOTHETICAL lam in [n/2,n), RANDOM ALGEBRAIC DATA): {len(r38)} cases, all hold "
             f"= {all(r['holds'] for r in r38)}; (4/(3n)) delta(3) <= delta(4) <= (15/(7n)) "
             f"delta(3), min slacks lower {min(r['min_lower_slack'] for r in r38):.1e}, upper "
             f"{min(r['min_upper_slack'] for r in r38):.1e}; n*delta(4)/delta(3) observed in "
             f"[{lo_r:.4f}, {hi_r:.4f}] vs bounds [1.3333, 2.1429] (upper tight at lam = n/2, "
             f"lower approached as lam -> n). Algebra; does not test Yau.")
    L.append("\n## Iteration 39: s = 4 excess comparable to s = 1 excess on [n/2, n]\n")
    lo_r = min(r["n3_ratio_range"][0] for r in r39)
    hi_r = max(r["n3_ratio_range"][1] for r in r39)
    L.append(f"- `zetaExcess_four_one_window` + `commutator_zeta_four_one_window` "
             f"(HYPOTHETICAL lam in [n/2,n), RANDOM ALGEBRAIC DATA): {len(r39)} cases, all hold "
             f"= {all(r['holds'] for r in r39)}; (4/n^3) delta(1) <= delta(4) <= (15/n^3) "
             f"delta(1), min slacks lower {min(r['min_lower_slack'] for r in r39):.1e}, upper "
             f"{min(r['min_upper_slack'] for r in r39):.1e}; n^3*delta(4)/delta(1) observed in "
             f"[{lo_r:.4f}, {hi_r:.4f}] vs bounds [4, 15] (upper tight at lam = n/2, "
             f"lower approached as lam -> n). Algebra; does not test Yau.")
    L.append("\n## Iteration 40: s = 5 excess comparable to s = 4 excess on [n/2, n]\n")
    lo_r = min(r["n_ratio_range"][0] for r in r40)
    hi_r = max(r["n_ratio_range"][1] for r in r40)
    L.append(f"- `zetaExcess_five_four_window` + `commutator_zeta_five_four_window` "
             f"(HYPOTHETICAL lam in [n/2,n), RANDOM ALGEBRAIC DATA): {len(r40)} cases, all hold "
             f"= {all(r['holds'] for r in r40)}; (5/(4n)) delta(4) <= delta(5) <= (31/(15n)) "
             f"delta(4), min slacks lower {min(r['min_lower_slack'] for r in r40):.1e}, upper "
             f"{min(r['min_upper_slack'] for r in r40):.1e}; n*delta(5)/delta(4) observed in "
             f"[{lo_r:.4f}, {hi_r:.4f}] vs bounds [1.25, 2.0667] (upper tight at lam = n/2, "
             f"lower approached as lam -> n). Algebra; does not test Yau.")
    L.append("\n## Iteration 41: s = 5 excess comparable to s = 1 excess on [n/2, n]\n")
    lo_r = min(r["n4_ratio_range"][0] for r in r41)
    hi_r = max(r["n4_ratio_range"][1] for r in r41)
    L.append(f"- `zetaExcess_five_one_window` + `commutator_zeta_five_one_window` "
             f"(HYPOTHETICAL lam in [n/2,n), RANDOM ALGEBRAIC DATA): {len(r41)} cases, all hold "
             f"= {all(r['holds'] for r in r41)}; (5/n^4) delta(1) <= delta(5) <= (31/n^4) "
             f"delta(1), min slacks lower {min(r['min_lower_slack'] for r in r41):.1e}, upper "
             f"{min(r['min_upper_slack'] for r in r41):.1e}; n^4*delta(5)/delta(1) observed in "
             f"[{lo_r:.4f}, {hi_r:.4f}] vs bounds [5, 31] (upper tight at lam = n/2, "
             f"lower approached as lam -> n). Algebra; does not test Yau.")
    L.append("\n## Iteration 42: s = 5 excess comparable to s = 2 excess on [n/2, n]\n")
    lo_r = min(r["n3_ratio_range"][0] for r in r42)
    hi_r = max(r["n3_ratio_range"][1] for r in r42)
    L.append(f"- `zetaExcess_five_two_window` + `commutator_zeta_five_two_window` "
             f"(HYPOTHETICAL lam in [n/2,n), RANDOM ALGEBRAIC DATA): {len(r42)} cases, all hold "
             f"= {all(r['holds'] for r in r42)}; (5/(2n^3)) delta(2) <= delta(5) <= "
             f"(31/(3n^3)) delta(2), min slacks lower {min(r['min_lower_slack'] for r in r42):.1e}"
             f", upper {min(r['min_upper_slack'] for r in r42):.1e}; n^3*delta(5)/delta(2) "
             f"observed in [{lo_r:.4f}, {hi_r:.4f}] vs bounds [2.5, 10.3333] (upper tight at "
             f"lam = n/2, lower approached as lam -> n). Algebra; does not test Yau.")
    L.append("\n## Iteration 43: s = 5 excess comparable to s = 3 excess on [n/2, n]\n")
    lo_r = min(r["n2_ratio_range"][0] for r in r43)
    hi_r = max(r["n2_ratio_range"][1] for r in r43)
    L.append(f"- `zetaExcess_five_three_window` + `commutator_zeta_five_three_window` "
             f"(HYPOTHETICAL lam in [n/2,n), RANDOM ALGEBRAIC DATA): {len(r43)} cases, all hold "
             f"= {all(r['holds'] for r in r43)}; (5/(3n^2)) delta(3) <= delta(5) <= "
             f"(31/(7n^2)) delta(3), min slacks lower {min(r['min_lower_slack'] for r in r43):.1e}"
             f", upper {min(r['min_upper_slack'] for r in r43):.1e}; n^2*delta(5)/delta(3) "
             f"observed in [{lo_r:.4f}, {hi_r:.4f}] vs bounds [1.6667, 4.4286] (upper tight at "
             f"lam = n/2, lower approached as lam -> n). Algebra; does not test Yau.")
    L.append("\n## Iteration 44: s = 6 excess comparable to s = 5 excess on [n/2, n]\n")
    lo_r = min(r["n_ratio_range"][0] for r in r44)
    hi_r = max(r["n_ratio_range"][1] for r in r44)
    L.append(f"- `zetaExcess_six_five_window` + `commutator_zeta_six_five_window` "
             f"(HYPOTHETICAL lam in [n/2,n), RANDOM ALGEBRAIC DATA): {len(r44)} cases, all hold "
             f"= {all(r['holds'] for r in r44)}; (6/(5n)) delta(5) <= delta(6) <= "
             f"(63/(31n)) delta(5), min slacks lower {min(r['min_lower_slack'] for r in r44):.1e}"
             f", upper {min(r['min_upper_slack'] for r in r44):.1e}; n*delta(6)/delta(5) "
             f"observed in [{lo_r:.4f}, {hi_r:.4f}] vs bounds [1.2000, 2.0323] (upper tight at "
             f"lam = n/2, lower approached as lam -> n). Algebra; does not test Yau.")
    L.append("\n## Iteration 45: s = 6 excess comparable to s = 1 excess on [n/2, n]\n")
    lo_r = min(r["n5_ratio_range"][0] for r in r45)
    hi_r = max(r["n5_ratio_range"][1] for r in r45)
    L.append(f"- `zetaExcess_six_one_window` + `commutator_zeta_six_one_window` "
             f"(HYPOTHETICAL lam in [n/2,n), RANDOM ALGEBRAIC DATA): {len(r45)} cases, all hold "
             f"= {all(r['holds'] for r in r45)}; (6/n^5) delta(1) <= delta(6) <= "
             f"(63/n^5) delta(1), min slacks lower {min(r['min_lower_slack'] for r in r45):.1e}"
             f", upper {min(r['min_upper_slack'] for r in r45):.1e}; n^5*delta(6)/delta(1) "
             f"observed in [{lo_r:.4f}, {hi_r:.4f}] vs bounds [6, 63] (upper tight at "
             f"lam = n/2, lower approached as lam -> n). Algebra; does not test Yau.")
    L.append("\n## Iteration 46: s = 6 excess comparable to s = 2 excess on [n/2, n]\n")
    lo_r = min(r["n4_ratio_range"][0] for r in r46)
    hi_r = max(r["n4_ratio_range"][1] for r in r46)
    L.append(f"- `zetaExcess_six_two_window` + `commutator_zeta_six_two_window` "
             f"(HYPOTHETICAL lam in [n/2,n), RANDOM ALGEBRAIC DATA): {len(r46)} cases, all hold "
             f"= {all(r['holds'] for r in r46)}; (3/n^4) delta(2) <= delta(6) <= "
             f"(21/n^4) delta(2), min slacks lower {min(r['min_lower_slack'] for r in r46):.1e}"
             f", upper {min(r['min_upper_slack'] for r in r46):.1e}; n^4*delta(6)/delta(2) "
             f"observed in [{lo_r:.4f}, {hi_r:.4f}] vs bounds [3, 21] (upper tight at "
             f"lam = n/2, lower approached as lam -> n). Algebra; does not test Yau.")
    L.append("\n## Iteration 47: s = 6 excess comparable to s = 3 excess on [n/2, n]\n")
    lo_r = min(r["n3_ratio_range"][0] for r in r47)
    hi_r = max(r["n3_ratio_range"][1] for r in r47)
    L.append(f"- `zetaExcess_six_three_window` + `commutator_zeta_six_three_window` "
             f"(HYPOTHETICAL lam in [n/2,n), RANDOM ALGEBRAIC DATA): {len(r47)} cases, all hold "
             f"= {all(r['holds'] for r in r47)}; (2/n^3) delta(3) <= delta(6) <= "
             f"(9/n^3) delta(3), min slacks lower {min(r['min_lower_slack'] for r in r47):.1e}"
             f", upper {min(r['min_upper_slack'] for r in r47):.1e}; n^3*delta(6)/delta(3) "
             f"observed in [{lo_r:.4f}, {hi_r:.4f}] vs bounds [2, 9] (upper tight at "
             f"lam = n/2, lower approached as lam -> n). Algebra; does not test Yau.")
    L.append("\n## Iteration 48: s = 6 excess comparable to s = 4 excess on [n/2, n]\n")
    lo_r = min(r["n2_ratio_range"][0] for r in r48)
    hi_r = max(r["n2_ratio_range"][1] for r in r48)
    L.append(f"- `zetaExcess_six_four_window` + `commutator_zeta_six_four_window` "
             f"(HYPOTHETICAL lam in [n/2,n), RANDOM ALGEBRAIC DATA): {len(r48)} cases, all hold "
             f"= {all(r['holds'] for r in r48)}; (3/(2n^2)) delta(4) <= delta(6) <= "
             f"(21/(5n^2)) delta(4), min slacks lower "
             f"{min(r['min_lower_slack'] for r in r48):.1e}, upper "
             f"{min(r['min_upper_slack'] for r in r48):.1e}; n^2*delta(6)/delta(4) "
             f"observed in [{lo_r:.4f}, {hi_r:.4f}] vs bounds [1.5, 4.2] (upper tight at "
             f"lam = n/2, lower approached as lam -> n). Algebra; does not test Yau.")
    L.append("\n## Iteration 49: s = 7 factorization; delta(7) vs delta(6) on [n/2, n]\n")
    lo_r = min(r["n_ratio_range"][0] for r in r49)
    hi_r = max(r["n_ratio_range"][1] for r in r49)
    L.append(f"- `zetaExcess_seven_factor`, `zetaExcess_seven_six_window` + "
             f"`commutator_zeta_seven_six_window` (HYPOTHETICAL lam in [n/2,n), RANDOM "
             f"ALGEBRAIC DATA): {len(r49)} cases, all hold = {all(r['holds'] for r in r49)}; "
             f"(7/(6n)) delta(6) <= delta(7) <= (127/(63n)) delta(6), min slacks lower "
             f"{min(r['min_lower_slack'] for r in r49):.1e}, upper "
             f"{min(r['min_upper_slack'] for r in r49):.1e}; max factorization rel. error "
             f"{max(r['factor_rel_err'] for r in r49):.1e}; n*delta(7)/delta(6) observed in "
             f"[{lo_r:.4f}, {hi_r:.4f}] vs bounds [{7/6:.4f}, {127/63:.4f}] (upper tight at "
             f"lam = n/2). Algebra; does not test Yau.")
    L.append("\n## Iteration 50: s = 8 factorization; delta(8) vs delta(7) on [n/2, n]\n")
    lo_r = min(r["n_ratio_range"][0] for r in r50)
    hi_r = max(r["n_ratio_range"][1] for r in r50)
    L.append(f"- `zetaExcess_eight_factor`, `zetaExcess_eight_seven_window` + "
             f"`commutator_zeta_eight_seven_window` (HYPOTHETICAL lam in [n/2,n), RANDOM "
             f"ALGEBRAIC DATA): {len(r50)} cases, all hold = {all(r['holds'] for r in r50)}; "
             f"(8/(7n)) delta(7) <= delta(8) <= (255/(127n)) delta(7), min slacks lower "
             f"{min(r['min_lower_slack'] for r in r50):.1e}, upper "
             f"{min(r['min_upper_slack'] for r in r50):.1e}; max factorization rel. error "
             f"{max(r['factor_rel_err'] for r in r50):.1e}; n*delta(8)/delta(7) observed in "
             f"[{lo_r:.4f}, {hi_r:.4f}] vs bounds [{8/7:.4f}, {255/127:.4f}] (upper tight at "
             f"lam = n/2). Algebra; does not test Yau.")
    L.append("\n## Iteration 51: s = 9 factorization; delta(9) vs delta(8) on [n/2, n]\n")
    lo_r = min(r["n_ratio_range"][0] for r in r51)
    hi_r = max(r["n_ratio_range"][1] for r in r51)
    L.append(f"- `zetaExcess_nine_factor`, `zetaExcess_nine_eight_window` + "
             f"`commutator_zeta_nine_eight_window` (HYPOTHETICAL lam in [n/2,n), RANDOM "
             f"ALGEBRAIC DATA): {len(r51)} cases, all hold = {all(r['holds'] for r in r51)}; "
             f"(9/(8n)) delta(8) <= delta(9) <= (511/(255n)) delta(8), min slacks lower "
             f"{min(r['min_lower_slack'] for r in r51):.1e}, upper "
             f"{min(r['min_upper_slack'] for r in r51):.1e}; max factorization rel. error "
             f"{max(r['factor_rel_err'] for r in r51):.1e}; n*delta(9)/delta(8) observed in "
             f"[{lo_r:.4f}, {hi_r:.4f}] vs bounds [{9/8:.4f}, {511/255:.4f}] (upper tight at "
             f"lam = n/2). Algebra; does not test Yau.")
    L.append("\n## Iteration 52: s = 10 factorization; delta(10) vs delta(9) on [n/2, n]\n")
    lo_r = min(r["n_ratio_range"][0] for r in r52)
    hi_r = max(r["n_ratio_range"][1] for r in r52)
    L.append(f"- `zetaExcess_ten_factor`, `zetaExcess_ten_nine_window` + "
             f"`commutator_zeta_ten_nine_window` (HYPOTHETICAL lam in [n/2,n), RANDOM "
             f"ALGEBRAIC DATA): {len(r52)} cases, all hold = {all(r['holds'] for r in r52)}; "
             f"(10/(9n)) delta(9) <= delta(10) <= (1023/(511n)) delta(9), min slacks lower "
             f"{min(r['min_lower_slack'] for r in r52):.1e}, upper "
             f"{min(r['min_upper_slack'] for r in r52):.1e}; max factorization rel. error "
             f"{max(r['factor_rel_err'] for r in r52):.1e}; n*delta(10)/delta(9) observed in "
             f"[{lo_r:.4f}, {hi_r:.4f}] vs bounds [{10/9:.4f}, {1023/511:.4f}] (upper tight at "
             f"lam = n/2). Algebra; does not test Yau.")
    L.append("\n## Iteration 53: s = 11 factorization; delta(11) vs delta(10) on [n/2, n]\n")
    lo_r = min(r["n_ratio_range"][0] for r in r53)
    hi_r = max(r["n_ratio_range"][1] for r in r53)
    L.append(f"- `zetaExcess_eleven_factor`, `zetaExcess_eleven_ten_window` + "
             f"`commutator_zeta_eleven_ten_window` (HYPOTHETICAL lam in [n/2,n), RANDOM "
             f"ALGEBRAIC DATA): {len(r53)} cases, all hold = {all(r['holds'] for r in r53)}; "
             f"(11/(10n)) delta(10) <= delta(11) <= (2047/(1023n)) delta(10), min slacks lower "
             f"{min(r['min_lower_slack'] for r in r53):.1e}, upper "
             f"{min(r['min_upper_slack'] for r in r53):.1e}; max factorization rel. error "
             f"{max(r['factor_rel_err'] for r in r53):.1e}; n*delta(11)/delta(10) observed in "
             f"[{lo_r:.4f}, {hi_r:.4f}] vs bounds [{11/10:.4f}, {2047/1023:.4f}] (upper tight "
             f"at lam = n/2). Algebra; does not test Yau.")
    L.append("\n## Iteration 54: all-k lower window delta(k+1) >= ((k+1)/(k n)) delta(k)\n")
    L.append(f"- `zetaExcess_succ_lower_window` + `commutator_zeta_succ_lower_window` "
             f"(HYPOTHETICAL lam/n in [0.2, 3], k = 1..30): {len(r54)} cases, all hold = "
             f"{all(r['holds'] for r in r54)}; min relative slack "
             f"{min(r['min_rel_slack'] for r in r54):.1e}. Lean proof via Bernoulli; needs only "
             f"lam, n > 0. Subsumes lower halves of iterations 40-53. Algebra; not a Yau test.")
    L.append("\n## Iteration 487: absolute bound 0 <= delta(k) <= k (2/n)^(k-1)/n\n")
    L.append(f"- `zetaExcess_abs_geom_bound` + `commutator_zeta_geom_window` (HYPOTHETICAL "
             f"lam/n in [0.5, 1], k = 0..25): {len(r487)} cases, all hold = "
             f"{all(r['holds'] for r in r487)}; max ratio delta/bound "
             f"{max(r['max_ratio_to_bound'] for r in r487):.4f} (1 = tight at lam = n/2, k = 1). "
             f"Algebra; not a Yau test.")
    L.append("\n## Iteration 488: decay delta(k) -> 0 for n > 2 on [n/2, n]\n")
    L.append(f"- `zetaExcess_tendsto_zero` + `commutator_zeta_tendsto_zero` (HYPOTHETICAL "
             f"lam/n in [0.5, 1], n = 3..10): all hold = {all(r['holds'] for r in r488)}; "
             f"max sup_lam delta(80) = {max(r['sup_delta']['80'] for r in r488):.2e}. "
             f"Fails for n = 2 (lam = 1). Algebra; not a Yau test.")
    L.append("\n## Iteration 489: summed excess sum_k delta(k) = 1/(lam-1) - 1/(n-1)\n")
    L.append(f"- `zetaExcess_hasSum` + `commutator_zeta_hasSum` (TRUNCATED k<400 vs closed "
             f"form, HYPOTHETICAL lam/n in [0.5, 1], n = 3..10): all hold = "
             f"{all(r['holds'] for r in r489)}; max err = "
             f"{max(r['max_abs_err'] for r in r489):.2e}. Algebra; not a Yau test.")
    L.append("\n## Iteration 490: sum_k delta(k) is comparable to the gap n - lam\n")
    L.append(f"- `zetaExcess_tsum_gap_bounds` + `commutator_zeta_tsum_gap_bounds` (EXACT closed "
             f"form, HYPOTHETICAL lam/n in [0.5, 1], n = 3..10): all hold = "
             f"{all(r['holds'] for r in r490)}; lower bound tight only at lam = n, upper "
             f"at lam = n/2. Algebra; not a Yau test.")
    L.append("\n## Iteration 491: sum_k delta(k) = 0 iff lam = n; strictly decreasing\n")
    L.append(f"- `zetaExcess_tsum_eq_zero_iff` + `zetaExcess_tsum_strictAnti` (EXACT closed "
             f"form, HYPOTHETICAL lam/n in [0.5, 1.5], n = 3..10): all hold = "
             f"{all(r['holds'] for r in r491)}. `commutator_zeta_tsum_zero_closes_gap` "
             f"takes the vanishing as a HYPOTHESIS. Algebra; not a Yau test.")
    L.append("\n## Iteration 492: lam1 recovered from the summed excess\n")
    L.append(f"- `zetaExcess_tsum_inversion` (TRUNCATED sum K=4000, HYPOTHETICAL lam/n in "
             f"[0.5, 1.5], n = 3..10): all hold = {all(r['holds'] for r in r492)}, max error "
             f"{max(r['max_recovery_error'] for r in r492):.2e}. Algebra; not a Yau test.")
    L.append("\n## Iteration 493: exact gap from the summed excess\n")
    L.append(f"- `zetaExcess_tsum_gap_formula` (TRUNCATED sum K=4000, HYPOTHETICAL lam/n in "
             f"[0.5, 1.5], n = 3..10): all hold = {all(r['holds'] for r in r493)}, max error "
             f"{max(r['max_gap_error'] for r in r493):.2e}. Algebra; not a Yau test.")
    L.append("\n## Iteration 494: uniform window bound on the summed excess\n")
    L.append(f"- `zetaExcess_tsum_le_half_window` (TRUNCATED sum K=4000, HYPOTHETICAL lam/n in "
             f"[0.5, 1.5], n = 3..10): all hold = {all(r['holds'] for r in r494)}, max "
             f"equality error at lam = n/2 {max(r['equality_error'] for r in r494):.2e}. "
             f"A priori bound; not a Yau test.")
    L.append("\n## Iteration 495: linear gap control by the summed excess\n")
    L.append(f"- `zetaExcess_tsum_linear_gap` (TRUNCATED sum K=4000, HYPOTHETICAL lam/n in "
             f"[0.5, 1.5], n = 3..10): all hold = {all(r['holds'] for r in r495)}, min slack "
             f"{min(r['min_slack'] for r in r495):.2e}, slack-identity error "
             f"{max(r['max_slack_identity_error'] for r in r495):.2e}. Not a Yau test.")
    L.append("\n## Iteration 496: quadratic upper control by the summed excess\n")
    L.append(f"- `zetaExcess_tsum_quadratic_upper` (TRUNCATED sum K=4000, HYPOTHETICAL lam/n "
             f"in [0.5, 1.5], n = 3..10): all hold = {all(r['holds'] for r in r496)}, min "
             f"slack {min(r['min_slack'] for r in r496):.2e}, equality error at lam = n/2 "
             f"{max(r['equality_error_half'] for r in r496):.2e}. Not a Yau test.")
    L.append("\n## Iteration 497: rigidity from saturating the quadratic bound\n")
    L.append(f"- `zetaExcess_tsum_quadratic_rigidity` (TRUNCATED sum K=4000, HYPOTHETICAL "
             f"lam/n in (0.5, 1.5], n = 3..10): saturation only at lam = n: "
             f"{all(r['holds'] for r in r497)}. Saturation is a HYPOTHESIS; not a Yau test.")
    L.append("\n## Iteration 498: exact quadratic remainder and quadratic lower bound\n")
    L.append(f"- `zetaExcess_tsum_quadratic_lower` (TRUNCATED sum K=4000, HYPOTHETICAL "
             f"lam/n in [0.5, 1], n = 3..10): all hold = {all(r['holds'] for r in r498)}, "
             f"remainder-identity error "
             f"{max(r['remainder_identity_error'] for r in r498):.2e}, min slack "
             f"{min(r['min_slack'] for r in r498):.2e}. Not a Yau test.")
    L.append("\n## Iteration 499: exact cubic remainder and cubic lower bound\n")
    L.append(f"- `zetaExcess_tsum_cubic_lower` (TRUNCATED sum K=4000, HYPOTHETICAL "
             f"lam/n in [0.5, 1], n = 3..10): all hold = {all(r['holds'] for r in r499)}, "
             f"remainder-identity error "
             f"{max(r['remainder_identity_error'] for r in r499):.2e}, min slack "
             f"{min(r['min_slack'] for r in r499):.2e}. Not a Yau test.")
    L.append("\n## Iteration 500: cubic-saturation rigidity\n")
    L.append(f"- `zetaExcess_tsum_cubic_rigidity` (TRUNCATED sum K=4000, HYPOTHETICAL "
             f"lam/n in [0.5, 1.5], n = 3..10): deficit = -g^4/((n-1)^2(lam-1)), "
             f"all hold = {all(r['holds'] for r in r500)}, identity error "
             f"{max(r['deficit_identity_error'] for r in r500):.2e}, max deficit "
             f"{max(r['max_deficit'] for r in r500):.2e} (zero only at lam = n). "
             f"Not a Yau test.")
    L.append("\n## Iteration 501: exact quartic remainder and quartic lower bound\n")
    L.append(f"- `zetaExcess_tsum_quartic_lower` (TRUNCATED sum K=4000, HYPOTHETICAL "
             f"lam/n in [0.5, 1], n = 3..10): all hold = {all(r['holds'] for r in r501)}, "
             f"remainder-identity error "
             f"{max(r['remainder_identity_error'] for r in r501):.2e}, min slack "
             f"{min(r['min_slack'] for r in r501):.2e}. Not a Yau test.")
    L.append("\n## Iteration 502: exact quintic remainder and quintic lower bound\n")
    L.append(f"- `zetaExcess_tsum_quintic_lower` (TRUNCATED sum K=4000, HYPOTHETICAL "
             f"lam/n in [0.5, 1], n = 3..10): all hold = {all(r['holds'] for r in r502)}, "
             f"remainder-identity error "
             f"{max(r['remainder_identity_error'] for r in r502):.2e}, min slack "
             f"{min(r['min_slack'] for r in r502):.2e}. Not a Yau test.")
    L.append("\n## Iteration 503: all-order geometric remainder and lower bound\n")
    L.append(f"- `zetaExcess_tsum_allorder_lower` (TRUNCATED sum K=4000, HYPOTHETICAL "
             f"lam/n in [0.5, 1.5], n = 3..10, m = 0..12): all hold = "
             f"{all(r['holds'] for r in r503)}, max relative identity error "
             f"{max(r['remainder_identity_rel_error'] for r in r503):.2e}, min remainder "
             f"(lam <= n) {min(r['min_remainder'] for r in r503):.2e}. Not a Yau test.")
    L.append("\n## Iteration 504: all-order series sums exactly\n")
    L.append(f"- `zetaExcess_tsum_geometric_hasSum` (TRUNCATED series J=400, TRUNCATED sum "
             f"K=4000, HYPOTHETICAL lam/n in [0.5, 1], n = 3..10): all hold = "
             f"{all(r['holds'] for r in r504)}, max relative error "
             f"{max(r['max_rel_error'] for r in r504):.2e}. Not a Yau test.")
    L.append("\n## Iteration 505: all-order rigidity\n")
    L.append(f"- `zetaExcess_tsum_allorder_rigidity` (TRUNCATED sum K=4000, m = 0..8, "
             f"HYPOTHETICAL lam < n, n = 3..10): order-m remainder positive = "
             f"{all(r['holds'] for r in r505)}, min remainder "
             f"{min(r['min_remainder_lam_lt_n'] for r in r505):.2e}, max identity error "
             f"{max(r['max_rel_error'] for r in r505):.2e}. Not a Yau test.")
    L.append("\n## Iteration 506: geometric remainder decay\n")
    L.append(f"- `zetaExcess_tsum_remainder_geometric_decay` (TRUNCATED sum K=4000, m = 0..8, "
             f"HYPOTHETICAL lam grid, n = 3..10): R_m <= R_0 (n/(2(n-1)))^m holds = "
             f"{all(r['holds'] for r in r506)}, max R_m/bound "
             f"{max(r['max_remainder_over_bound'] for r in r506):.3f}. Not a Yau test.")
    L.append("\n## Iteration 507: one-step remainder recursion\n")
    L.append(f"- `zetaExcess_tsum_remainder_step` (TRUNCATED sum K=4000, m = 0..7, error relative to R_0, "
             f"HYPOTHETICAL lam grid, n = 3..10): R_(m+1) = R_m (n-lam)/(n-1) holds = "
             f"{all(r['holds'] for r in r507)}, max rel error "
             f"{max(r['max_err_over_R0'] for r in r507):.2e}. Not a Yau test.")
    L.append("\n## Iteration 508: strict remainder decrease\n")
    L.append(f"- `zetaExcess_tsum_remainder_strict_decrease` (CLOSED-FORM remainder, m = 0..9, "
             f"HYPOTHETICAL lam grid in [n/2, n), n = 3..10): R_(m+1) < R_m holds = "
             f"{all(r['holds'] for r in r508)}, max R_(m+1)/R_m "
             f"{max(r['max_ratio_R_next_over_R'] for r in r508):.3f}. Not a Yau test.")
    L.append("\n## Iteration 509: strict antitonicity of the remainder\n")
    L.append(f"- `zetaExcess_tsum_remainder_strictAnti` (CLOSED-FORM remainder, all pairs "
             f"m < m' in 0..20, HYPOTHETICAL lam grid in [n/2, n), n = 3..10): holds = "
             f"{all(r['holds'] for r in r509)}, pairs checked "
             f"{sum(r['pairs_checked'] for r in r509)}. Not a Yau test.")
    L.append("\n## Iteration 510: the remainder tends to zero\n")
    L.append(f"- `zetaExcess_tsum_remainder_tendsto_zero` (DIRECT partial sums to m = 80, "
             f"HYPOTHETICAL lam grid in [n/2, n], n = 3..10): holds = "
             f"{all(r['holds'] for r in r510)}, max |R_80|/R_0 = "
             f"{max(r['max_rel_R80'] for r in r510):.2e}. Not a Yau test.")
    L.append("\n## Iteration 511: vanishing remainder is rigidity\n")
    L.append(f"- `zetaExcess_tsum_remainder_eq_zero_iff` (EXACT rational closed form, m = 0..12, "
             f"HYPOTHETICAL lam grid in [n/2, n], n = 3..10): holds = "
             f"{all(r['holds'] for r in r511)}, cases {sum(r['cases'] for r in r511)}. "
             f"Not a Yau test.")
    L.append("\n## Iteration 512: lambda-uniform remainder bound\n")
    L.append(f"- `zetaExcess_tsum_remainder_uniform_bound` (EXACT rational closed form, m = 0..12, "
             f"HYPOTHETICAL lam grid in [n/2, n), n = 3..10): R_m <= 2(n-1)g^(m+1)/((n-1)^m(n-2)) "
             f"holds = {all(r['holds'] for r in r512)}, max R_m/bound "
             f"{max(r['max_R_over_bound'] for r in r512):.3f} (equality at lam = n/2). "
             f"Not a Yau test.")
    L.append("\n## Iteration 513: matching remainder lower bound\n")
    L.append(f"- `zetaExcess_tsum_remainder_lower_bound` (EXACT rational closed form, m = 0..12, "
             f"HYPOTHETICAL lam grid in [n/2, n], n = 3..10): g^(m+1)/(n-1)^m <= R_m "
             f"holds = {all(r['holds'] for r in r513)}, min R_m/lower "
             f"{min(r['min_R_over_lower'] for r in r513):.3f} (tends to 1 as lam -> n). "
             f"Not a Yau test.")
    L.append("\n## Iteration 514: exact remainder ratio\n")
    L.append(f"- `zetaExcess_tsum_remainder_ratio` (EXACT rational closed form, m = 0..12, "
             f"HYPOTHETICAL lam grid in [n/2, n], n = 3..10): (lam-1) R_m = (n-1) g^(m+1)/(n-1)^m "
             f"holds = {all(r['holds'] for r in r514)}; R_m/lower = (n-1)/(lam-1), at most "
             f"{max(r['ratio_at_half'] for r in r514):.3f} (lam = n/2). Not a Yau test.")
    L.append("\n## Iteration 515: remainder lower bound attained iff lam = n\n")
    L.append(f"- `zetaExcess_tsum_remainder_eq_lower_iff` (EXACT rational closed form, m = 0..12, "
             f"HYPOTHETICAL lam grid in [n/2, n], n = 3..10): (lam-1)(R_m - L_m) = (n-lam) L_m "
             f"and R_m = L_m iff lam = n: holds = {all(r['holds'] for r in r515)}. "
             f"Not a Yau test.")
    L.append("\n## Iteration 516: uniform upper bound attained only at window endpoints\n")
    L.append(f"- `zetaExcess_tsum_remainder_eq_uniform_iff` (EXACT rational closed form, "
             f"m = 0..12, HYPOTHETICAL lam grid in [n/2, n], n = 3..10): R_m <= U_m and "
             f"R_m = U_m iff lam in {{n/2, n}}: holds = {all(r['holds'] for r in r516)}. "
             f"Not a Yau test.")
    L.append("\n## Iteration 517: remainder antitone in lam on [n/2, n]\n")
    L.append(f"- `zetaExcess_tsum_remainder_antitone` (EXACT rational closed form, m = 0..12, "
             f"HYPOTHETICAL lam grid in [n/2, n], n = 3..10): R_m non-increasing in lam: "
             f"holds = {all(r['holds'] for r in r517)}. Not a Yau test.")
    L.append("\n## Iteration 518: remainder strictly antitone in lam on [n/2, n]\n")
    L.append(f"- `zetaExcess_tsum_remainder_strictAnti_lam` (EXACT rational closed form, "
             f"m = 0..12, HYPOTHETICAL lam grid in [n/2, n], n = 3..10): lam < mu => "
             f"R_m(mu) < R_m(lam): holds = {all(r['holds'] for r in r518)}. Not a Yau test.")
    L.append("\n## Iteration 519: remainder determines lam on [n/2, n]\n")
    L.append(f"- `zetaExcess_tsum_remainder_inj_lam` (EXACT rational closed form, m = 0..12, "
             f"HYPOTHETICAL lam grid in [n/2, n], n = 3..10): distinct lam => distinct R_m: "
             f"holds = {all(r['holds'] for r in r519)}. Not a Yau test.")
    L.append("\n## Iteration 520: remainder order reflects lam order on [n/2, n]\n")
    L.append(f"- `zetaExcess_tsum_remainder_lt_iff` (EXACT rational closed form, m = 0..12, "
             f"all pairs of a HYPOTHETICAL lam grid in [n/2, n], n = 3..10): "
             f"R_m(lam) < R_m(mu) <=> mu < lam: "
             f"holds = {all(r['holds'] for r in r520)}. Not a Yau test.")
    L.append(f"- `zetaExcess_tsum_remainder_le_iff` (EXACT rational closed form, m = 0..12, "
             f"all pairs of a HYPOTHETICAL lam grid in [n/2, n], n = 3..10): "
             f"R_m(lam) <= R_m(mu) <=> mu <= lam: "
             f"holds = {all(r['holds'] for r in r521)}. Not a Yau test.")
    L.append("\n## Iteration 522: Connes non-strict order reflection; InjOn on [n/2, n]\n")
    L.append(f"- `commutator_zeta_remainder_le_iff`, `zetaExcess_tsum_remainder_injOn` (EXACT "
             f"rational closed form, m = 0..12, HYPOTHETICAL eigendata C = lam*M on a 41-pt "
             f"grid, n = 3..10): order reflection and injectivity: "
             f"holds = {all(r['holds'] for r in r522)}. Not a Yau test.")
    L.append("\n## Iteration 523: remainder maximal at lam = n/2 on [n/2, n]\n")
    L.append(f"- `zetaExcess_tsum_remainder_le_half`, `commutator_zeta_remainder_le_half` (EXACT "
             f"rational closed form, m = 0..12, HYPOTHETICAL 41-pt lam grid, n = 3..10): "
             f"R_m(lam) <= R_m(n/2), strict off n/2: "
             f"holds = {all(r['holds'] for r in r523)}. Not a Yau test.")
    L.append("\n## Iteration 524: strict maximality of the remainder at lam = n/2\n")
    L.append(f"- `zetaExcess_tsum_remainder_lt_half`, `commutator_zeta_remainder_lt_half` (EXACT "
             f"rational closed form, m = 0..12, HYPOTHETICAL 40-pt lam grid in (n/2, n], "
             f"n = 3..10): R_m(lam) < R_m(n/2): "
             f"holds = {all(r['holds'] for r in r524)}. Not a Yau test.")
    L.append("\n## Iteration 537: remainders form a geometric sequence\n")
    L.append(f"- `zetaExcess_tsum_remainder_sq_eq_mul`, `commutator_zeta_remainder_sq_eq_mul` "
             f"(EXACT rational closed form, m = 0..12, HYPOTHETICAL 41-pt lam grid in [n/2, n], "
             f"n = 3..10): R_(m+1)^2 = R_m R_(m+2): "
             f"holds = {all(r['holds'] for r in r537)}. Not a Yau test.")
    L.append("\n## Iteration 538: multi-step shift of the remainders\n")
    L.append(f"- `zetaExcess_tsum_remainder_shift`, `commutator_zeta_remainder_shift` "
             f"(EXACT rational closed form, m, k = 0..8, HYPOTHETICAL 41-pt lam grid in "
             f"[n/2, n], n = 3..10): (n-1)^k R_(m+k) = (n-lam)^k R_m: "
             f"holds = {all(r['holds'] for r in r538)}. Not a Yau test.")
    L.append("\n## Iteration 539: product law R_a R_b = R_c R_d for a + b = c + d\n")
    L.append(f"- `zetaExcess_tsum_remainder_mul_eq_of_add_eq`, "
             f"`commutator_zeta_remainder_mul_eq_of_add_eq` (EXACT rational closed form, "
             f"a, b = 0..6, HYPOTHETICAL 41-pt lam grid in [n/2, n], n = 3..10): "
             f"holds = {all(r['holds'] for r in r539)}. Not a Yau test.")
    L.append("\n## Iteration 540: sum of remainders sum_m R_m = (n-1)^2 (n-lam)/(lam-1)^2\n")
    L.append(f"- `zetaExcess_tsum_remainder_hasSum`, `commutator_zeta_remainder_hasSum` "
             f"(EXACT rational tails, M = 1..30, HYPOTHETICAL 41-pt lam grid in [n/2, n], "
             f"n = 3..10): holds = {all(r['holds'] for r in r540)}; max tail after 30 terms = "
             f"{max(r['max_tail_after_30_terms'] for r in r540):.3e}. Not a Yau test.")
    L.append("\n## Iteration 541: total remainder vanishes iff lam = n\n")
    L.append(f"- `zetaExcess_tsum_remainder_tsum_eq_zero_iff`, "
             f"`commutator_zeta_remainder_tsum_eq_zero_iff` (EXACT rational, HYPOTHETICAL "
             f"41-pt lam grid in [n/2, n], n = 3..10): holds = "
             f"{all(r['holds'] for r in r541)}. Not a Yau test.")
    L.append("\n## Iteration 542: total remainder <= 2n(n-1)^2/(n-2)^2\n")
    L.append(f"- `zetaExcess_tsum_remainder_tsum_le`, `commutator_zeta_remainder_tsum_le` "
             f"(EXACT rational, HYPOTHETICAL 41-pt lam grid in [n/2, n], n = 3..10; equality "
             f"at lam = n/2): holds = {all(r['holds'] for r in r542)}. Not a Yau test.")
    L.append("\n## Iteration 543: total remainder antitone in lam on [n/2, n]\n")
    L.append(f"- `zetaExcess_tsum_remainder_tsum_antitone`, "
             f"`commutator_zeta_remainder_tsum_antitone` (EXACT rational, HYPOTHETICAL 41-pt "
             f"lam grid, n = 3..10; total 0 at lam = n): "
             f"holds = {all(r['holds'] for r in r543)}. Not a Yau test.")
    L.append("\n## Iteration 544: total remainder dominates the gap n - lam\n")
    L.append(f"- `zetaExcess_tsum_remainder_tsum_ge_gap`, "
             f"`commutator_zeta_remainder_tsum_ge_gap` (EXACT rational, HYPOTHETICAL 41-pt "
             f"lam grid, n = 3..10; equality at lam = n): "
             f"holds = {all(r['holds'] for r in r544)}. Not a Yau test.")
    L.append("\n## Iteration 545: total remainder is O(n - lam) on [n/2, n]\n")
    L.append(f"- `zetaExcess_tsum_remainder_tsum_le_gap`, "
             f"`commutator_zeta_remainder_tsum_le_gap` (EXACT rational, HYPOTHETICAL 41-pt "
             f"lam grid, n = 3..10; constant 4(n-1)^2/(n-2)^2, sharp at lam = n/2): "
             f"holds = {all(r['holds'] for r in r545)}. Not a Yau test.")
    L.append("\n## Iteration 546: total remainder strictly antitone, determines lam\n")
    L.append(f"- `zetaExcess_tsum_remainder_tsum_strictAnti`, `..._injective`, "
             f"`commutator_zeta_remainder_tsum_injective` (EXACT rational, HYPOTHETICAL "
             f"41-pt lam grid, n = 3..10): "
             f"holds = {all(r['holds'] for r in r546)}. Not a Yau test.")
    L.append("\n## Iteration 547: total remainder separates lam linearly\n")
    L.append(f"- `zetaExcess_tsum_remainder_tsum_sub_ge`, `commutator_zeta_remainder_tsum_sub_ge` "
             f"(EXACT rational, HYPOTHETICAL 21-pt lam grid, n = 3..10; "
             f"R(lam) - R(mu) >= mu - lam): "
             f"holds = {all(r['holds'] for r in r547)}. Not a Yau test.")
    L.append("\n## Iteration 548: total remainder drop is Lipschitz in lam\n")
    L.append(f"- `zetaExcess_tsum_remainder_tsum_sub_le`, `commutator_zeta_remainder_tsum_sub_le` "
             f"(EXACT rational, HYPOTHETICAL 21-pt lam grid, n = 3..10; "
             f"R(lam) - R(mu) <= 4(n-1)^2(3n-2)(mu-lam)/(n-2)^3): "
             f"holds = {all(r['holds'] for r in r548)}, max slope/L = "
             f"{max(r['max_slope_over_L'] for r in r548):.4f}. Not a Yau test.")
    L.append("\n## Iteration 549: total remainder is midpoint-convex in lam\n")
    L.append(f"- `zetaExcess_tsum_remainder_tsum_midpoint_convex`, "
             f"`commutator_zeta_remainder_tsum_midpoint_convex` "
             f"(EXACT rational, HYPOTHETICAL 21-pt lam grid, n = 3..10; "
             f"R((lam+mu)/2) <= (R(lam)+R(mu))/2): "
             f"holds = {all(r['holds'] for r in r549)}. Not a Yau test.")
    L.append("\n## Iteration 550: total remainder is convex in lam\n")
    L.append(f"- `zetaExcess_tsum_remainder_tsum_convex`, "
             f"`commutator_zeta_remainder_tsum_convex` "
             f"(EXACT rational, HYPOTHETICAL 11-pt lam grid x 11 t values, n = 3..10; "
             f"R(t lam + (1-t) mu) <= t R(lam) + (1-t) R(mu)): "
             f"holds = {all(r['holds'] for r in r550)}. Not a Yau test.")
    L.append("\n## Iteration 551: chord bound for the total remainder\n")
    L.append(f"- `zetaExcess_tsum_remainder_tsum_le_chord`, "
             f"`commutator_zeta_remainder_tsum_le_chord` "
             f"(EXACT rational, HYPOTHETICAL 21-pt lam grid, n = 3..10; "
             f"R(lam) <= 4(n-1)^2(n-lam)/(n-2)^2, equality at lam = n/2, n): "
             f"holds = {all(r['holds'] for r in r551)}, endpoint equality = "
             f"{all(r['endpoint_gap_zero'] for r in r551)}. Not a Yau test.")
    L.append("\n## Iteration 552: strict gap lower bound for the total remainder\n")
    L.append(f"- `zetaExcess_tsum_remainder_tsum_gt_gap`, "
             f"`commutator_zeta_remainder_tsum_gt_gap` "
             f"(EXACT rational, HYPOTHETICAL 21-pt lam grid, n = 3..10; "
             f"n - lam < R(lam) for lam < n, equality at lam = n): "
             f"holds = {all(r['holds'] for r in r552)}, equality at n = "
             f"{all(r['equality_at_n'] for r in r552)}. Not a Yau test.")
    L.append("\n## Iteration 553: strict chord bound for the total remainder\n")
    L.append(f"- `zetaExcess_tsum_remainder_tsum_lt_chord`, "
             f"`commutator_zeta_remainder_tsum_lt_chord` "
             f"(EXACT rational, HYPOTHETICAL 21-pt lam grid, n = 3..10; "
             f"R(lam) < chord for n/2 < lam < n, equality at endpoints): "
             f"holds = {all(r['holds'] for r in r553)}, endpoint equality = "
             f"{all(r['endpoint_equality'] for r in r553)}. Not a Yau test.")
    L.append("\n## Iteration 554: quadratic lower bound for the total remainder\n")
    L.append(f"- `zetaExcess_tsum_remainder_tsum_ge_quadratic`, "
             f"`commutator_zeta_remainder_tsum_ge_quadratic` "
             f"(EXACT rational, HYPOTHETICAL 21-pt lam grid, n = 3..10; "
             f"(n-lam) + 2(n-lam)^2/(n-1) <= R(lam), equality only at lam = n): "
             f"holds = {all(r['holds'] for r in r554)}, equality at n = "
             f"{all(r['equality_at_n'] for r in r554)}. Not a Yau test.")
    L.append("\n## Iteration 555: strict quadratic lower bound for the total remainder\n")
    L.append(f"- `zetaExcess_tsum_remainder_tsum_gt_quadratic`, "
             f"`commutator_zeta_remainder_tsum_gt_quadratic` "
             f"(EXACT rational, HYPOTHETICAL 20-pt lam grid in [n/2, n), n = 3..10; "
             f"strict bound holds = {all(r['strict_holds'] for r in r555)}, "
             f"gap identity d^3(3(n-1)-2d) = "
             f"{all(r['cubic_identity'] for r in r555)}). Not a Yau test.")
    L.append("\n## Iteration 556: cubic lower bound for the total remainder\n")
    L.append(f"- `zetaExcess_tsum_remainder_tsum_ge_cubic`, "
             f"`commutator_zeta_remainder_tsum_ge_cubic` "
             f"(EXACT rational, HYPOTHETICAL 21-pt lam grid in [n/2, n], n = 3..10; "
             f"d + 2d^2/(n-1) + 3d^3/(n-1)^2 <= T(lam) holds = "
             f"{all(r['holds'] for r in r556)}, gap identity d^4(4(n-1)-3d) = "
             f"{all(r['quartic_identity'] for r in r556)}). Not a Yau test.")
    L.append("\n## Iteration 557: quartic lower bound for the total remainder\n")
    L.append(f"- `zetaExcess_tsum_remainder_tsum_ge_quartic`, "
             f"`commutator_zeta_remainder_tsum_ge_quartic` "
             f"(EXACT rational, HYPOTHETICAL 21-pt lam grid in [n/2, n], n = 3..10; "
             f"d + 2d^2/a + 3d^3/a^2 + 4d^4/a^3 <= T(lam), a = n-1, holds = "
             f"{all(r['holds'] for r in r557)}, gap identity d^5(5a-4d) = "
             f"{all(r['quintic_identity'] for r in r557)}). Not a Yau test.")
    L.append("\n## Iteration 558: strict quartic lower bound for the total remainder\n")
    L.append(f"- `zetaExcess_tsum_remainder_tsum_gt_quartic`, "
             f"`commutator_zeta_remainder_tsum_gt_quartic` "
             f"(EXACT rational, HYPOTHETICAL 21-pt lam grid in [n/2, n], n = 3..10; "
             f"quartic gap > 0 for lam < n: {all(r['strict_below_n'] for r in r558)}, "
             f"= 0 at lam = n: {all(r['equality_at_n'] for r in r558)}, min gap below n = "
             f"{min(r['min_gap_below_n'] for r in r558):.3e}). Not a Yau test.")
    L.append("\n## Iteration 559: strict quintic lower bound for the total remainder\n")
    L.append(f"- `zetaExcess_tsum_remainder_tsum_gt_quintic`, "
             f"`commutator_zeta_remainder_tsum_gt_quintic` "
             f"(EXACT rational, HYPOTHETICAL 21-pt lam grid in [n/2, n], n = 3..10; "
             f"quintic gap > 0 for lam < n: {all(r['strict_below_n'] for r in r559)}, "
             f"= 0 at lam = n: {all(r['equality_at_n'] for r in r559)}, gap identity "
             f"d^6(6a-5d) = {all(r['sextic_identity'] for r in r559)}, min gap below n = "
             f"{min(r['min_gap_below_n'] for r in r559):.3e}). Not a Yau test.")
    L.append("\n## Iteration 560: strict bound by every order-K partial sum\n")
    L.append(f"- `zetaExcess_tsum_remainder_tsum_gt_partial`, "
             f"`commutator_zeta_remainder_tsum_gt_partial` "
             f"(EXACT rational, HYPOTHETICAL 21-pt lam grid in [n/2, n], n = 3..10, K = 0..12; "
             f"gap > 0 for lam < n: {all(r['strict_below_n'] for r in r560)}, "
             f"= 0 at lam = n: {all(r['equality_at_n'] for r in r560)}, monotone in K: "
             f"{all(r['monotone_in_K'] for r in r560)}, min gap below n = "
             f"{min(r['min_gap_below_n'] for r in r560):.3e}). Not a Yau test.")
    (RESULTS / "spectral_zeta_noncommutative_summary.md").write_text("\n".join(L) + "\n")
    print("\n".join(L[:8]))


if __name__ == "__main__":
    main()
