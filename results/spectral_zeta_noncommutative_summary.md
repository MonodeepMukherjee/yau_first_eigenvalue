# Spectral zeta / Connes Dirac numerics (iteration 23)

Yau's conjecture is OPEN. These numerics are consistency checks, not proofs.

## Validation: n=2 Clifford torus (exact vs smooth-cutoff fit)

| quantity | exact | smooth fit |
|---|---|---|
| zeta(0) | -1.000000 | -1.000000 |
| log det' | 1.927919 | 1.927919 |
| zeta(2.0) | 1.506703 | 1.506703 |
| zeta(3.0) | 0.582364 | 0.582364 |

## Clifford S^k x S^{n-k} (SMOOTH-CUTOFF FIT, approximate)

| n | k | lambda1 | mult | zeta(0) | zeta(3) | log det' (spread) | sum comm |
|---|---|---|---|---|---|---|---|
| 2 | 1 | 2.0000 | 4 | -1.0000 | 0.58236 | 1.9279 (4.5e-08) | 2.0 |
| 3 | 1 | 3.0000 | 5 | -1.0000 | 0.23635 | 1.3879 (1.4e-06) | 3.0 |
| 4 | 1 | 4.0000 | 6 | -0.7733 | 0.13811 | 0.7072 (2.6e-05) | 4.0 |
| 4 | 2 | 4.0000 | 6 | -0.7556 | 0.13712 | 0.6642 (1.5e-05) | 4.0 |
| 5 | 1 | 5.0000 | 7 | -1.0000 | 0.10861 | 0.6898 (8.7e-04) | 5.0 |
| 5 | 2 | 5.0000 | 7 | -1.0000 | 0.10721 | 0.6345 (6.4e-06) | 5.0 |
| 6 | 1 | 6.0000 | 8 | -0.7659 | 0.02026 | 0.3234 (2.3e-04) | 6.0 |
| 6 | 2 | 6.0000 | 8 | -0.7418 | 0.02077 | 0.2987 (6.7e-05) | 6.0 |
| 6 | 3 | 6.0000 | 8 | -0.7382 | 0.02085 | 0.2942 (5.0e-05) | 6.0 |
| 7 | 1 | 7.0000 | 9 | -0.9827 | 0.03324 | 0.4304 (2.0e+00) UNRELIABLE | 7.0 |
| 7 | 2 | 7.0000 | 9 | -1.0001 | 0.03311 | 0.2440 (5.3e-03) | 7.0 |
| 7 | 3 | 7.0000 | 9 | -1.0001 | 0.03305 | 0.2364 (2.0e-03) | 7.0 |
| 8 | 1 | 8.0000 | 10 | -0.7726 | 0.00229 | 0.0694 (7.1e-03) | 8.0 |
| 8 | 2 | 8.0000 | 10 | -0.7460 | 0.00295 | 0.0688 (1.3e-04) | 8.0 |
| 8 | 3 | 8.0000 | 10 | -0.7407 | 0.00313 | 0.0669 (5.6e-05) | 8.0 |
| 8 | 4 | 8.0000 | 10 | -0.7396 | 0.00317 | 0.0663 (4.4e-05) | 8.0 |
| 9 | 1 | 9.0000 | 11 | -10.2429 | 0.01383 | -48.4466 (3.2e+02) UNRELIABLE | 9.0 |
| 9 | 2 | 9.0000 | 11 | -0.9833 | 0.01407 | 0.1106 (8.4e-01) UNRELIABLE | 9.0 |
| 9 | 3 | 9.0000 | 11 | -0.9818 | 0.01412 | 0.0995 (3.9e-01) UNRELIABLE | 9.0 |
| 9 | 4 | 9.0000 | 11 | -0.9820 | 0.01413 | 0.0976 (3.7e-01) UNRELIABLE | 9.0 |
| 10 | 1 | 10.0000 | 12 | -0.7720 | -0.00134 | -0.0915 (1.7e-01) UNRELIABLE | 10.0 |
| 10 | 2 | 10.0000 | 12 | -0.7522 | -0.00089 | -0.1040 (4.0e-04) | 10.0 |
| 10 | 3 | 10.0000 | 12 | -0.7468 | -0.00076 | -0.1020 (2.5e-04) | 10.0 |
| 10 | 4 | 10.0000 | 12 | -0.7449 | -0.00071 | -0.1017 (2.9e-04) | 10.0 |
| 10 | 5 | 10.0000 | 12 | -0.7445 | -0.00069 | -0.1016 (3.1e-04) | 10.0 |

Spread = max-min over three cutoff scales; UNRELIABLE if > 1e-2 (thin S^1 factors at large n). Odd-n check: zeta(0) should be exactly -1.

All Clifford lambda1 = n exactly, so the zeta excess delta(s) = 0.

## Lawson xi_{g,1} (MODEL; FEM unconverged; g>=13 extrapolated)

Area model A(g) = 8 pi - c/g with c = 7.702.

| g | method | lambda1 | zeta(0)=chi/6-1 (exact) | log det' (model) |
|---|---|---|---|---|
| 1 | FEM+CUTOFF+WEYL | 2.0119 | -1.0000 | 3.745 |
| 2 | FEM+CUTOFF+WEYL | 2.0004 | -1.3333 | 3.843 |
| 3 | FEM+CUTOFF+WEYL | 1.9994 | -1.6667 | 3.886 |
| 4 | FEM+CUTOFF+WEYL | 2.0012 | -2.0000 | 3.911 |
| 5 | FEM+CUTOFF+WEYL | 2.0011 | -2.3333 | 3.926 |
| 6 | FEM+CUTOFF+WEYL | 2.0009 | -2.6667 | 3.936 |
| 7 | FEM+CUTOFF+WEYL | 1.9999 | -3.0000 | 3.944 |
| 8 | FEM+CUTOFF+WEYL | 1.9998 | -3.3333 | 3.950 |
| 9 | FEM+CUTOFF+WEYL | 1.9986 | -3.6667 | 3.954 |
| 10 | FEM+CUTOFF+WEYL | 2.0000 | -4.0000 | 3.959 |
| 11 | FEM+CUTOFF+WEYL | 1.9985 | -4.3333 | 3.961 |
| 12 | FEM+CUTOFF+WEYL | 1.9993 | -4.6667 | 3.964 |
| 13 | EXTRAPOLATED | 2.0000 | -5.0000 | 3.971 |
| 14 | EXTRAPOLATED | 2.0000 | -5.3333 | 3.973 |
| 15 | EXTRAPOLATED | 2.0000 | -5.6667 | 3.975 |

FEM deviations of lambda1 from 2 are discretisation error; Choe-Soret prove lambda1 = 2.

## Cartan-Munzner (lambda1 = n by theorem; spectra unavailable)

| g | (m1,m2) | n | |A|^2 | R | R/4 (Dirac^2 lower bound) |
|---|---|---|---|---|---|
| 3 | (1,1) | 3 | 6 | 0 | 0.00 |
| 3 | (2,2) | 6 | 12 | 18 | 4.50 |
| 3 | (4,4) | 12 | 24 | 108 | 27.00 |
| 3 | (8,8) | 24 | 48 | 504 | 126.00 |
| 4 | (1,2) | 6 | 18 | 12 | 3.00 |
| 4 | (2,1) | 6 | 18 | 12 | 3.00 |
| 4 | (1,3) | 8 | 24 | 32 | 8.00 |
| 4 | (2,2) | 8 | 24 | 32 | 8.00 |
| 6 | (1,1) | 6 | 30 | 0 | 0.00 |
| 6 | (2,2) | 12 | 60 | 72 | 18.00 |

## Iteration 2: finite-spectrum -zeta'(0) = sum log lambda (EXACT sums)

Truncated Clifford spectra (lam <= 60); central difference vs Lean identity `neg_zetaTrunc_deriv_zero`. These are truncated sums, NOT regularised log det'.

| n | k | #eigs | -zeta_N'(0) (FD) | sum log lam | rel err | log(n/lam1) |
|---|---|---|---|---|---|---|
| 2 | 1 | 96 | 3.046954e+02 | 3.046954e+02 | 2.0e-10 | 2.2e-16 |
| 3 | 1 | 247 | 8.516937e+02 | 8.516937e+02 | 2.2e-10 | 0.0e+00 |
| 4 | 1 | 442 | 1.562524e+03 | 1.562524e+03 | 2.2e-10 | 0.0e+00 |
| 4 | 2 | 439 | 1.555925e+03 | 1.555925e+03 | 2.2e-10 | 2.2e-16 |
| 5 | 1 | 837 | 3.090315e+03 | 3.090315e+03 | 2.3e-10 | 0.0e+00 |
| 5 | 2 | 785 | 2.888666e+03 | 2.888666e+03 | 2.4e-10 | 2.2e-16 |
| 6 | 1 | 1301 | 4.929745e+03 | 4.929745e+03 | 2.4e-10 | 0.0e+00 |
| 6 | 2 | 1184 | 4.461530e+03 | 4.461530e+03 | 2.4e-10 | 0.0e+00 |
| 6 | 3 | 1149 | 4.316965e+03 | 4.316965e+03 | 2.4e-10 | 2.2e-16 |
| 7 | 1 | 1483 | 5.619063e+03 | 5.619063e+03 | 2.4e-10 | 0.0e+00 |
| 7 | 2 | 1301 | 4.880937e+03 | 4.880937e+03 | 2.4e-10 | 2.2e-16 |
| 7 | 3 | 1319 | 4.956076e+03 | 4.956076e+03 | 2.4e-10 | -1.1e-16 |
| 8 | 1 | 1437 | 5.405993e+03 | 5.405993e+03 | 2.4e-10 | 2.2e-16 |
| 8 | 2 | 1791 | 6.863394e+03 | 6.863394e+03 | 2.5e-10 | 0.0e+00 |
| 8 | 3 | 2034 | 7.874961e+03 | 7.874961e+03 | 2.5e-10 | 2.2e-16 |
| 8 | 4 | 1709 | 6.537871e+03 | 6.537871e+03 | 2.5e-10 | 2.2e-16 |
| 9 | 1 | 2087 | 8.074590e+03 | 8.074590e+03 | 2.5e-10 | 0.0e+00 |
| 9 | 2 | 1144 | 4.243620e+03 | 4.243620e+03 | 2.4e-10 | 0.0e+00 |
| 9 | 3 | 1877 | 7.247964e+03 | 7.247964e+03 | 2.5e-10 | 0.0e+00 |
| 9 | 4 | 1154 | 4.290132e+03 | 4.290132e+03 | 2.4e-10 | 0.0e+00 |
| 10 | 1 | 1506 | 5.710665e+03 | 5.710665e+03 | 2.5e-10 | 0.0e+00 |
| 10 | 2 | 1559 | 5.934937e+03 | 5.934937e+03 | 2.5e-10 | 0.0e+00 |
| 10 | 3 | 1485 | 5.640747e+03 | 5.640747e+03 | 2.5e-10 | 2.2e-16 |
| 10 | 4 | 1583 | 6.041415e+03 | 6.041415e+03 | 2.5e-10 | 2.2e-16 |
| 10 | 5 | 1428 | 5.401920e+03 | 5.401920e+03 | 2.4e-10 | 2.2e-16 |

## Iteration 3: excess vs log det' shift (EXACT, hypothetical lam1)

Lean `zetaExcess_le_logdet_shift`: delta(s) <= s log(n/lam1) lam1^{-s}. lam1 ranges over [n/2, n]; these are NOT spectra of known minimal surfaces (all known examples have lam1 = n).

| s | #cases | all hold | max ratio delta/bound | min ratio |
|---|---|---|---|---|
| 0.5 | 99 | True | 0.9873 | 0.8451 |
| 1.0 | 99 | True | 0.9748 | 0.7213 |
| 1.5 | 99 | True | 0.9625 | 0.6218 |
| 2.0 | 99 | True | 0.9504 | 0.5410 |
| 3.0 | 99 | True | 0.9269 | 0.4208 |

Ratio -> 1 as lam1 -> n (first-order tightness).

## Iteration 4: two-sided sandwich (EXACT, hypothetical lam1)

Lean chain: s(1-lam1/n)n^{-s} <= s log(n/lam1) n^{-s} <= delta(s) <= s log(n/lam1) lam1^{-s}. Width ratio upper/lower = (n/lam1)^s.

| s | #cases | all hold | max width ratio (lam1=n/2) |
|---|---|---|---|
| 0.5 | 99 | True | 1.4142 |
| 1.0 | 99 | True | 2.0000 |
| 1.5 | 99 | True | 2.8284 |
| 2.0 | 99 | True | 4.0000 |
| 3.0 | 99 | True | 8.0000 |

## Iteration 5: lam1 recovery from an excess bound (EXACT, hypothetical)

Lean `lam1_ge_of_excess_le`: delta(s) <= eps => lam1 >= n exp(-eps n^s/s). Here eps = delta(s) exactly; slack = lam1 - bound. Small s gives the tightest recovery. `commutator_energy_window` checked on the same grid.

| s | #cases | all hold | window holds | max slack | max slack/n |
|---|---|---|---|---|---|
| 0.5 | 99 | True | True | 0.6326 | 0.0633 |
| 1.0 | 99 | True | True | 1.3212 | 0.1321 |
| 1.5 | 99 | True | True | 2.0446 | 0.2045 |
| 2.0 | 99 | True | True | 2.7687 | 0.2769 |
| 3.0 | 99 | True | True | 4.0303 | 0.4030 |

## Iteration 6: uniform excess ceiling on [n/2, n] (EXACT, hypothetical)

Lean `zetaExcess_le_half_window`: n/2 <= lam1 => delta(s) <= (2^s-1) n^-s; equality at lam1 = n/2. `lam1_window_of_deficit_le` checked with eta = n - lam1.

| s | #cases | all hold | deficit window holds | max delta/ceiling |
|---|---|---|---|---|
| 0.5 | 99 | True | True | 1.000000 |
| 1.0 | 99 | True | True | 1.000000 |
| 1.5 | 99 | True | True | 1.000000 |
| 2.0 | 99 | True | True | 1.000000 |
| 3.0 | 99 | True | True | 1.000000 |

## Iteration 7: log det' window and commutator ceiling

- `logdet_shift_window` (EXACT, hypothetical lam1 in [n/2,n]): 99 cases, all hold = True, max shift = 0.693147 (log 2 = 0.693147).
- `commSq_le_dim` (Clifford S^k x S^(n-k), sampled points): 25 tori, all hold = True, max single commSq = 1.000000, max |sum - n| = 3.55e-15.

## Iteration 8: heat-trace excess and commutator quotient

- `heatExcess_pos` / `heatExcess_le_half_window` / `commutator_quotient_window` (EXACT, hypothetical lam1 in [n/2,n], t in {0.1,0.5,1,2}): 396 cases, all hold = True, max excess/ceiling = 1.000000.

## Iteration 9: heat-excess tangent sandwich and relative deficit

- `heatExcess_ge_tangent` / `heatExcess_le_tangent` / `lam1_ge_of_heatExcess_le` / `lam1_window_of_relative_deficit` (EXACT, hypothetical lam1 in [n/2,n], t in {0.1,0.5,1,2}): 396 cases, all hold = True, max (lam1 - recovery bound) = 1.101e+04 overall, 1.4872 at t = 0.1 (factor e^(tn)/t makes recovery useful only for small t).

## Iteration 10: log det' recovery and pinched Dirac equality

- `lam1_ge_of_logdet_shift_le` (EXACT, hypothetical lam1 in [n/2,n], eps = log(n/lam1) + slack, slack in {0,0.05,0.2}): 297 cases, all hold = True (equality at slack 0).
- `dirac_sq_pinched_eq` (RANDOM ALGEBRAIC DATA, not geometry): n = 2..10, all hold = True; random min gap = 8.834e-02 > 0, Clifford |A|^2 = n gap = 0.

## Iteration 11: relative log det' bound and pinched Dirac stability

- `logdet_shift_le_relative` (EXACT, hypothetical lam1 in [n/2,n]): 99 cases, all hold = True; max slack 0.3069 (at lam1 = n/2: 1 - log 2).
- `dirac_sq_pinched_stable` (RANDOM ALGEBRAIC DATA, eps in {0,0.5,2}): 27 cases, all hold = True; min gap 7.509e-02.

## Iteration 12: log det' sandwich and near-pinched Dirac

- `relative_le_logdet_shift` with `logdet_shift_le_relative` (EXACT, hypothetical lam1 in [n/2,n]): 99 cases, all hold = True; max lower slack 0.1931 (lam1 = n/2: log 2 - 1/2).
- `dirac_sq_near_pinched` (RANDOM ALGEBRAIC DATA, tightest eta): 9 cases, all hold = True; min slack 3.150e-03.

## Iteration 13: factor-2 log det' comparability and commutator ratio

- `logdet_shift_le_two_relative` (EXACT, hypothetical lam1 in [n/2,n]): 99 cases, all hold = True; max slack 0.3069 (lam1 = n/2: 1 - log 2).
- `commutator_logdet_ratio` (RANDOM ALGEBRAIC DATA): 9 cases, all hold = True; max abs err 4.4e-16.

## Iteration 14: linear heat-excess window and commutator log det' window

- `heatExcess_le_window_linear` (EXACT, hypothetical lam1 in [n/2,n], t in [0,3]): 9 cases, all hold = True; min slack 0.00e+00 (0 at t = 0 or lam1 = n).
- `commutator_logdet_window` (RANDOM ALGEBRAIC DATA): 9 cases, all hold = True; min slack 1.01e-03.

## Iteration 15: heat excess vs log det' shift and commutator heat window

- `heatExcess_le_logdet_shift_window` (EXACT, hypothetical lam1 in [n/2,n], t in [0,3]): 9 cases, all hold = True; min slack 0.00e+00 (0 at t = 0 or lam1 = n).
- `commutator_heat_window` (RANDOM ALGEBRAIC DATA, t in [0,3]): 9 cases, all hold = True; min slack 1.27e-06.

## Iteration 16: heat excess bounded below by the log det' shift

- `logdet_shift_window_le_heatExcess` (EXACT, hypothetical lam1 in [n/2,n], t in [0,3]): 9 cases, all hold = True; min slack 0.00e+00; observed ratio heatExcess/(t n log(n/lam1)) in [2.12e-13, 8.02e-01] (grid only).
- `commutator_heat_logdet_lower` (RANDOM ALGEBRAIC DATA, t in [0,3]): 9 cases, all hold = True; min slack 9.25e-13.

## Iteration 17: heat excess antitone in lam1; commutator transfer

- `heatExcess_anti_lam1` (EXACT, hypothetical lam <= mu in [0,n], t in [0,3]): 9 cases, all hold = True, strict for t > 0 = True; min slack 0.00e+00 (0 at t = 0 or lam = mu).
- `commutator_heat_le_of_comm_lower` (RANDOM ALGEBRAIC DATA, assumed c <= q): 9 cases, all hold = True; min slack 3.07e-09.

## Iteration 18: zeta excess antitone in lam1; commutator transfer

- `zetaExcess_anti_lam1` (EXACT, hypothetical 0 < lam <= mu in [0.1n,n], s in {0,..,3}): 9 cases, all hold = True, strict for s > 0 = True; min slack 0.00e+00 (0 at s = 0 or lam = mu).
- `commutator_zeta_le_of_comm_lower` (RANDOM ALGEBRAIC DATA, assumed 0 < c <= q): 9 cases, all hold = True; min slack 1.06e-04.

## Iteration 19: excesses monotone in n; gap detection by zeta sign

- `zetaExcess_mono_n` / `heatExcess_mono_n` (EXACT, hypothetical lam in [n/2,n], m in [n,2n]): 9 cases, all hold = True; min slack zeta 0.00e+00, heat 0.00e+00.
- `commutator_zeta_nonpos_iff` (RANDOM ALGEBRAIC DATA, s > 0): 9 cases, all hold = True. Restates the gap; does not test Yau.

## Iteration 20: excess cocycle; gap detection by heat sign

- `zetaExcess_cocycle` / `heatExcess_cocycle` (EXACT identity, hypothetical lam in [n/2,n], m in [n/4,2n]): 9 cases, all hold = True; max float residual zeta 4.4e-16, heat 5.6e-17.
- `commutator_heat_nonpos_iff` (RANDOM ALGEBRAIC DATA, t > 0): 9 cases, all hold = True. Restates the gap; does not test Yau.

## Iteration 21: excess antisymmetry; gap detection by log det' sign

- `zetaExcess_antisymm` / `heatExcess_antisymm` (EXACT identity, hypothetical lam in [n/2,n]): 9 cases, all hold = True.
- `commutator_logdet_nonpos_iff` (RANDOM ALGEBRAIC DATA, lam1 in [n/2,n]): 9 cases, all hold = True. Restates the gap; does not test Yau.

## Iteration 22: log det' cocycle; strict order in lam1

- `logdet_shift_cocycle` (EXACT identity, hypothetical lam, m): 9 cases, all hold = True, max residual 2.5e-16.
- `commutator_logdet_strict_anti` (RANDOM ALGEBRAIC DATA, lam in [n/2,n]): 9 cases, all hold = True. Algebra; does not test Yau.

## Iteration 23: log det' injectivity; strict monotonicity in n

- `commutator_logdet_inj` (RANDOM ALGEBRAIC DATA, lam in [n/2,n]): 9 cases, all hold = True. Algebra; does not test Yau.
- `logdet_shift_strict_mono_n` (EXACT, hypothetical lam, n -> n+1): 8 cases, all hold = True, min increase 1.054e-01.

## Iteration 25: excess vanishing characterises lam1 = n

- `heatExcess_eq_zero_iff` / `zetaExcess_eq_zero_iff` on Clifford tori (EXACT SPECTRUM, lam1 = n): 25 cases, all vanish = True, max |excess| 1.1e-16.
- Strict positivity below n + `commutator_zeta_inj` (HYPOTHETICAL lam in [n/2,n), RANDOM ALGEBRAIC DATA): 9 cases, all hold = True. Algebra; does not test Yau.

## Iteration 26: two-sided zeta-excess window for the commutator quotient

- `zetaExcess_nonneg` + `commutator_zeta_window` (HYPOTHETICAL lam in [n/2,n], RANDOM ALGEBRAIC DATA, s in 0..3): 9 cases, all hold = True, min upper slack 0.0e+00 (equality at lam = n/2).

## Iteration 27: strict zeta-excess ceiling inside the open window

- `zetaExcess_lt_half_window` + `commutator_zeta_window_strict` (HYPOTHETICAL lam in (n/2,n], RANDOM ALGEBRAIC DATA, s in 0.5..3): 9 cases, all hold = True, min strict gap 1.09e-03; boundary lam = n/2 equality err 1.1e-16. Algebra; does not test Yau.

## Iteration 28: strict heat and log det' ceilings inside the open window

- `heatExcess_lt_half_window` + `logdet_shift_lt_log_two` + `commutator_heat_logdet_strict` (HYPOTHETICAL lam in (n/2,n], RANDOM ALGEBRAIC DATA, t in 0.05..2): 9 cases, all hold = True, min heat gap 1.79e-05, min log det' gap 4.88e-02. Algebra; does not test Yau.

## Iteration 29: s = 1 zeta excess as a commutator deficit

- `zetaExcess_one` + `commutator_zeta_one_deficit` (HYPOTHETICAL lam in (0,n], RANDOM ALGEBRAIC DATA): 9 cases, all hold = True, max rel err 3.7e-16; lam = n gives zero excess. Algebra; does not test Yau.

## Iteration 30: s = 2 zeta excess factors through s = 1

- `zetaExcess_two_factor` + `commutator_zeta_two_factor` (HYPOTHETICAL lam in (0,n], RANDOM ALGEBRAIC DATA): 9 cases, all hold = True, max rel err 3.8e-16. Algebra; does not test Yau.

## Iteration 31: s = 1 excess is linearly equivalent to the gap on [n/2, n]

- `zetaExcess_one_gap_sandwich` + `commutator_gap_zeta_one_sandwich` (HYPOTHETICAL lam in [n/2,n], RANDOM ALGEBRAIC DATA): 9 cases, all hold = True; min slacks lower 0.0e+00, upper 0.0e+00 (lower tight at lam = n, upper at lam = n/2). Algebra; does not test Yau.

## Iteration 32: log det' shift sandwiched by the s = 1 zeta excess

- `logdet_shift_zeta_one_sandwich` + `commutator_logdet_zeta_one_window` (HYPOTHETICAL lam in [n/2,n], RANDOM ALGEBRAIC DATA): 9 cases, all hold = True; (n/2) delta(1) <= log(n/lam) <= n delta(1), min slacks lower -8.3e-17, upper 0.0e+00 (both tight at lam = n). Algebra; does not test Yau.

## Iteration 33: s = 2 excess comparable to s = 1 excess on [n/2, n]

- `zetaExcess_two_one_window` + `commutator_zeta_two_one_window` (HYPOTHETICAL lam in [n/2,n], RANDOM ALGEBRAIC DATA): 9 cases, all hold = True; (2/n) delta(1) <= delta(2) <= (3/n) delta(1), min slacks lower 0.0e+00, upper -6.9e-18 (both tight at lam = n). Algebra; does not test Yau.

## Iteration 34: s = 2 excess sandwiched by the log det' shift on [n/2, n]

- `zetaExcess_two_logdet_window` + `commutator_zeta_two_logdet_window` (HYPOTHETICAL lam in [n/2,n], RANDOM ALGEBRAIC DATA): 9 cases, all hold = True; (2/n^2) log(n/lam) <= delta(2) <= (6/n^2) log(n/lam), min slacks lower -3.5e-18, upper -4.2e-17 (both tight at lam = n). Algebra; does not test Yau.

## Iteration 35: s = 3 excess comparable to s = 1 excess on [n/2, n]

- `zetaExcess_three_factor` (exact) + `zetaExcess_three_one_window` + `commutator_zeta_three_one_window` (HYPOTHETICAL lam in [n/2,n], RANDOM ALGEBRAIC DATA): 9 cases, all hold = True; (3/n^2) delta(1) <= delta(3) <= (7/n^2) delta(1), min slacks lower 0.0e+00, upper 0.0e+00 (both tight at lam = n). Algebra; does not test Yau.

## Iteration 36: s = 3 excess comparable to s = 2 excess on [n/2, n]

- `zetaExcess_three_two_window` + `commutator_zeta_three_two_window` (HYPOTHETICAL lam in [n/2,n), RANDOM ALGEBRAIC DATA): 9 cases, all hold = True; (3/(2n)) delta(2) <= delta(3) <= (7/(3n)) delta(2), min slacks lower 2.4e-07, upper 0.0e+00; n*delta(3)/delta(2) observed in [1.5095, 2.3333] vs bounds [1.5, 2.3333] (upper tight at lam = n/2, lower approached as lam -> n). Algebra; does not test Yau.

## Iteration 37: s = 4 excess comparable to s = 2 excess on [n/2, n]

- `zetaExcess_four_two_window` + `commutator_zeta_four_two_window` (HYPOTHETICAL lam in [n/2,n), RANDOM ALGEBRAIC DATA): 9 cases, all hold = True; (2/n^2) delta(2) <= delta(4) <= (5/n^2) delta(2), min slacks lower 6.5e-08, upper -4.3e-19; factorization residual max 1.1e-16; n^2*delta(4)/delta(2) observed in [2.0255, 5.0000] vs bounds [2, 5] (upper tight at lam = n/2, lower approached as lam -> n). Algebra; does not test Yau.

## Iteration 38: s = 4 excess comparable to s = 3 excess on [n/2, n]

- `zetaExcess_four_three_window` + `commutator_zeta_four_three_window` (HYPOTHETICAL lam in [n/2,n), RANDOM ALGEBRAIC DATA): 9 cases, all hold = True; (4/(3n)) delta(3) <= delta(4) <= (15/(7n)) delta(3), min slacks lower 3.3e-08, upper -8.7e-19; n*delta(4)/delta(3) observed in [1.3418, 2.1429] vs bounds [1.3333, 2.1429] (upper tight at lam = n/2, lower approached as lam -> n). Algebra; does not test Yau.

## Iteration 39: s = 4 excess comparable to s = 1 excess on [n/2, n]

- `zetaExcess_four_one_window` + `commutator_zeta_four_one_window` (HYPOTHETICAL lam in [n/2,n), RANDOM ALGEBRAIC DATA): 9 cases, all hold = True; (4/n^3) delta(1) <= delta(4) <= (15/n^3) delta(1), min slacks lower 9.7e-08, upper -8.7e-19; n^3*delta(4)/delta(1) observed in [4.0766, 15.0000] vs bounds [4, 15] (upper tight at lam = n/2, lower approached as lam -> n). Algebra; does not test Yau.

## Iteration 40: s = 5 excess comparable to s = 4 excess on [n/2, n]

- `zetaExcess_five_four_window` + `commutator_zeta_five_four_window` (HYPOTHETICAL lam in [n/2,n), RANDOM ALGEBRAIC DATA): 9 cases, all hold = True; (5/(4n)) delta(4) <= delta(5) <= (31/(15n)) delta(4), min slacks lower 4.1e-09, upper 0.0e+00; n*delta(5)/delta(4) observed in [1.2580, 2.0667] vs bounds [1.25, 2.0667] (upper tight at lam = n/2, lower approached as lam -> n). Algebra; does not test Yau.

## Iteration 41: s = 5 excess comparable to s = 1 excess on [n/2, n]

- `zetaExcess_five_one_window` + `commutator_zeta_five_one_window` (HYPOTHETICAL lam in [n/2,n), RANDOM ALGEBRAIC DATA): 9 cases, all hold = True; (5/n^4) delta(1) <= delta(5) <= (31/n^4) delta(1), min slacks lower 1.6e-08, upper -2.8e-17; n^4*delta(5)/delta(1) observed in [5.1282, 31.0000] vs bounds [5, 31] (upper tight at lam = n/2, lower approached as lam -> n). Algebra; does not test Yau.

## Iteration 42: s = 5 excess comparable to s = 2 excess on [n/2, n]

- `zetaExcess_five_two_window` + `commutator_zeta_five_two_window` (HYPOTHETICAL lam in [n/2,n), RANDOM ALGEBRAIC DATA): 9 cases, all hold = True; (5/(2n^3)) delta(2) <= delta(5) <= (31/(3n^3)) delta(2), min slacks lower 1.2e-08, upper -2.8e-17; n^3*delta(5)/delta(2) observed in [2.5480, 10.3333] vs bounds [2.5, 10.3333] (upper tight at lam = n/2, lower approached as lam -> n). Algebra; does not test Yau.

## Iteration 43: s = 5 excess comparable to s = 3 excess on [n/2, n]

- `zetaExcess_five_three_window` + `commutator_zeta_five_three_window` (HYPOTHETICAL lam in [n/2,n), RANDOM ALGEBRAIC DATA): 9 cases, all hold = True; (5/(3n^2)) delta(3) <= delta(5) <= (31/(7n^2)) delta(3), min slacks lower 8.2e-09, upper -2.8e-17; n^2*delta(5)/delta(3) observed in [1.6879, 4.4286] vs bounds [1.6667, 4.4286] (upper tight at lam = n/2, lower approached as lam -> n). Algebra; does not test Yau.

## Iteration 44: s = 6 excess comparable to s = 5 excess on [n/2, n]

- `zetaExcess_six_five_window` + `commutator_zeta_six_five_window` (HYPOTHETICAL lam in [n/2,n), RANDOM ALGEBRAIC DATA): 9 cases, all hold = True; (6/(5n)) delta(5) <= delta(6) <= (63/(31n)) delta(5), min slacks lower 5.0e-10, upper -1.1e-19; n*delta(6)/delta(5) observed in [1.2077, 2.0323] vs bounds [1.2000, 2.0323] (upper tight at lam = n/2, lower approached as lam -> n). Algebra; does not test Yau.

## Iteration 45: s = 6 excess comparable to s = 1 excess on [n/2, n]

- `zetaExcess_six_one_window` + `commutator_zeta_six_one_window` (HYPOTHETICAL lam in [n/2,n), RANDOM ALGEBRAIC DATA): 9 cases, all hold = True; (6/n^5) delta(1) <= delta(6) <= (63/n^5) delta(1), min slacks lower 2.4e-09, upper -1.1e-19; n^5*delta(6)/delta(1) observed in [6.1931, 63.0000] vs bounds [6, 63] (upper tight at lam = n/2, lower approached as lam -> n). Algebra; does not test Yau.

## Iteration 46: s = 6 excess comparable to s = 2 excess on [n/2, n]

- `zetaExcess_six_two_window` + `commutator_zeta_six_two_window` (HYPOTHETICAL lam in [n/2,n), RANDOM ALGEBRAIC DATA): 9 cases, all hold = True; (3/n^4) delta(2) <= delta(6) <= (21/n^4) delta(2), min slacks lower 2.0e-09, upper -1.4e-20; n^4*delta(6)/delta(2) observed in [3.0771, 21.0000] vs bounds [3, 21] (upper tight at lam = n/2, lower approached as lam -> n). Algebra; does not test Yau.

## Iteration 47: s = 6 excess comparable to s = 3 excess on [n/2, n]

- `zetaExcess_six_three_window` + `commutator_zeta_six_three_window` (HYPOTHETICAL lam in [n/2,n), RANDOM ALGEBRAIC DATA): 9 cases, all hold = True; (2/n^3) delta(3) <= delta(6) <= (9/n^3) delta(3), min slacks lower 1.5e-09, upper -2.7e-20; n^3*delta(6)/delta(3) observed in [2.0385, 9.0000] vs bounds [2, 9] (upper tight at lam = n/2, lower approached as lam -> n). Algebra; does not test Yau.

## Iteration 48: s = 6 excess comparable to s = 4 excess on [n/2, n]

- `zetaExcess_six_four_window` + `commutator_zeta_six_four_window` (HYPOTHETICAL lam in [n/2,n), RANDOM ALGEBRAIC DATA): 9 cases, all hold = True; (3/(2n^2)) delta(4) <= delta(6) <= (21/(5n^2)) delta(4), min slacks lower 9.9e-10, upper 0.0e+00; n^2*delta(6)/delta(4) observed in [1.5192, 4.2000] vs bounds [1.5, 4.2] (upper tight at lam = n/2, lower approached as lam -> n). Algebra; does not test Yau.

## Iteration 49: s = 7 factorization; delta(7) vs delta(6) on [n/2, n]

- `zetaExcess_seven_factor`, `zetaExcess_seven_six_window` + `commutator_zeta_seven_six_window` (HYPOTHETICAL lam in [n/2,n), RANDOM ALGEBRAIC DATA): 9 cases, all hold = True; (7/(6n)) delta(6) <= delta(7) <= (127/(63n)) delta(6), min slacks lower 5.8e-11, upper 0.0e+00; max factorization rel. error 8.0e-15; n*delta(7)/delta(6) observed in [1.1741, 2.0159] vs bounds [1.1667, 2.0159] (upper tight at lam = n/2). Algebra; does not test Yau.

## Iteration 50: s = 8 factorization; delta(8) vs delta(7) on [n/2, n]

- `zetaExcess_eight_factor`, `zetaExcess_eight_seven_window` + `commutator_zeta_eight_seven_window` (HYPOTHETICAL lam in [n/2,n), RANDOM ALGEBRAIC DATA): 9 cases, all hold = True; (8/(7n)) delta(7) <= delta(8) <= (255/(127n)) delta(7), min slacks lower 6.7e-12, upper -1.1e-19; max factorization rel. error 9.6e-15; n*delta(8)/delta(7) observed in [1.1502, 2.0079] vs bounds [1.1429, 2.0079] (upper tight at lam = n/2). Algebra; does not test Yau.

## Iteration 51: s = 9 factorization; delta(9) vs delta(8) on [n/2, n]

- `zetaExcess_nine_factor`, `zetaExcess_nine_eight_window` + `commutator_zeta_nine_eight_window` (HYPOTHETICAL lam in [n/2,n), RANDOM ALGEBRAIC DATA): 9 cases, all hold = True; (9/(8n)) delta(8) <= delta(9) <= (511/(255n)) delta(8), min slacks lower 7.6e-13, upper -3.5e-18; max factorization rel. error 9.1e-15; n*delta(9)/delta(8) observed in [1.1322, 2.0039] vs bounds [1.1250, 2.0039] (upper tight at lam = n/2). Algebra; does not test Yau.

## Iteration 52: s = 10 factorization; delta(10) vs delta(9) on [n/2, n]

- `zetaExcess_ten_factor`, `zetaExcess_ten_nine_window` + `commutator_zeta_ten_nine_window` (HYPOTHETICAL lam in [n/2,n), RANDOM ALGEBRAIC DATA): 9 cases, all hold = True; (10/(9n)) delta(9) <= delta(10) <= (1023/(511n)) delta(9), min slacks lower 8.6e-14, upper -3.5e-18; max factorization rel. error 1.0e-14; n*delta(10)/delta(9) observed in [1.1183, 2.0020] vs bounds [1.1111, 2.0020] (upper tight at lam = n/2). Algebra; does not test Yau.

## Iteration 53: s = 11 factorization; delta(11) vs delta(10) on [n/2, n]

- `zetaExcess_eleven_factor`, `zetaExcess_eleven_ten_window` + `commutator_zeta_eleven_ten_window` (HYPOTHETICAL lam in [n/2,n), RANDOM ALGEBRAIC DATA): 9 cases, all hold = True; (11/(10n)) delta(10) <= delta(11) <= (2047/(1023n)) delta(10), min slacks lower 9.5e-15, upper -1.7e-18; max factorization rel. error 9.0e-15; n*delta(11)/delta(10) observed in [1.1071, 2.0010] vs bounds [1.1000, 2.0010] (upper tight at lam = n/2). Algebra; does not test Yau.

## Iteration 54: all-k lower window delta(k+1) >= ((k+1)/(k n)) delta(k)

- `zetaExcess_succ_lower_window` + `commutator_zeta_succ_lower_window` (HYPOTHETICAL lam/n in [0.2, 3], k = 1..30): 9 cases, all hold = True; min relative slack 1.7e-08. Lean proof via Bernoulli; needs only lam, n > 0. Subsumes lower halves of iterations 40-53. Algebra; not a Yau test.

## Iteration 487: absolute bound 0 <= delta(k) <= k (2/n)^(k-1)/n

- `zetaExcess_abs_geom_bound` + `commutator_zeta_geom_window` (HYPOTHETICAL lam/n in [0.5, 1], k = 0..25): 9 cases, all hold = True; max ratio delta/bound 1.0000 (1 = tight at lam = n/2, k = 1). Algebra; not a Yau test.

## Iteration 488: decay delta(k) -> 0 for n > 2 on [n/2, n]

- `zetaExcess_tendsto_zero` + `commutator_zeta_tendsto_zero` (HYPOTHETICAL lam/n in [0.5, 1], n = 3..10): all hold = True; max sup_lam delta(80) = 8.18e-15. Fails for n = 2 (lam = 1). Algebra; not a Yau test.

## Iteration 489: summed excess sum_k delta(k) = 1/(lam-1) - 1/(n-1)

- `zetaExcess_hasSum` + `commutator_zeta_hasSum` (TRUNCATED k<400 vs closed form, HYPOTHETICAL lam/n in [0.5, 1], n = 3..10): all hold = True; max err = 8.88e-16. Algebra; not a Yau test.

## Iteration 490: sum_k delta(k) is comparable to the gap n - lam

- `zetaExcess_tsum_gap_bounds` + `commutator_zeta_tsum_gap_bounds` (EXACT closed form, HYPOTHETICAL lam/n in [0.5, 1], n = 3..10): all hold = True; lower bound tight only at lam = n, upper at lam = n/2. Algebra; not a Yau test.

## Iteration 491: sum_k delta(k) = 0 iff lam = n; strictly decreasing

- `zetaExcess_tsum_eq_zero_iff` + `zetaExcess_tsum_strictAnti` (EXACT closed form, HYPOTHETICAL lam/n in [0.5, 1.5], n = 3..10): all hold = True. `commutator_zeta_tsum_zero_closes_gap` takes the vanishing as a HYPOTHESIS. Algebra; not a Yau test.

## Iteration 492: lam1 recovered from the summed excess

- `zetaExcess_tsum_inversion` (TRUNCATED sum K=4000, HYPOTHETICAL lam/n in [0.5, 1.5], n = 3..10): all hold = True, max error 3.55e-15. Algebra; not a Yau test.

## Iteration 493: exact gap from the summed excess

- `zetaExcess_tsum_gap_formula` (TRUNCATED sum K=4000, HYPOTHETICAL lam/n in [0.5, 1.5], n = 3..10): all hold = True, max error 2.66e-15. Algebra; not a Yau test.

## Iteration 494: uniform window bound on the summed excess

- `zetaExcess_tsum_le_half_window` (TRUNCATED sum K=4000, HYPOTHETICAL lam/n in [0.5, 1.5], n = 3..10): all hold = True, max equality error at lam = n/2 2.22e-16. A priori bound; not a Yau test.

## Iteration 495: linear gap control by the summed excess

- `zetaExcess_tsum_linear_gap` (TRUNCATED sum K=4000, HYPOTHETICAL lam/n in [0.5, 1.5], n = 3..10): all hold = True, min slack 0.00e+00, slack-identity error 1.78e-15. Not a Yau test.

## Iteration 496: quadratic upper control by the summed excess

- `zetaExcess_tsum_quadratic_upper` (TRUNCATED sum K=4000, HYPOTHETICAL lam/n in [0.5, 1.5], n = 3..10): all hold = True, min slack -1.78e-15, equality error at lam = n/2 1.78e-15. Not a Yau test.

## Iteration 497: rigidity from saturating the quadratic bound

- `zetaExcess_tsum_quadratic_rigidity` (TRUNCATED sum K=4000, HYPOTHETICAL lam/n in (0.5, 1.5], n = 3..10): saturation only at lam = n: True. Saturation is a HYPOTHESIS; not a Yau test.

## Iteration 498: exact quadratic remainder and quadratic lower bound

- `zetaExcess_tsum_quadratic_lower` (TRUNCATED sum K=4000, HYPOTHETICAL lam/n in [0.5, 1], n = 3..10): all hold = True, remainder-identity error 1.78e-15, min slack 0.00e+00. Not a Yau test.

## Iteration 499: exact cubic remainder and cubic lower bound

- `zetaExcess_tsum_cubic_lower` (TRUNCATED sum K=4000, HYPOTHETICAL lam/n in [0.5, 1], n = 3..10): all hold = True, remainder-identity error 2.22e-15, min slack 0.00e+00. Not a Yau test.

## Iteration 500: cubic-saturation rigidity

- `zetaExcess_tsum_cubic_rigidity` (TRUNCATED sum K=4000, HYPOTHETICAL lam/n in [0.5, 1.5], n = 3..10): deficit = -g^4/((n-1)^2(lam-1)), all hold = True, identity error 1.78e-15, max deficit 0.00e+00 (zero only at lam = n). Not a Yau test.

## Iteration 501: exact quartic remainder and quartic lower bound

- `zetaExcess_tsum_quartic_lower` (TRUNCATED sum K=4000, HYPOTHETICAL lam/n in [0.5, 1], n = 3..10): all hold = True, remainder-identity error 2.22e-15, min slack 0.00e+00. Not a Yau test.

## Iteration 502: exact quintic remainder and quintic lower bound

- `zetaExcess_tsum_quintic_lower` (TRUNCATED sum K=4000, HYPOTHETICAL lam/n in [0.5, 1], n = 3..10): all hold = True, remainder-identity error 2.22e-15, min slack 0.00e+00. Not a Yau test.

## Iteration 503: all-order geometric remainder and lower bound

- `zetaExcess_tsum_allorder_lower` (TRUNCATED sum K=4000, HYPOTHETICAL lam/n in [0.5, 1.5], n = 3..10, m = 0..12): all hold = True, max relative identity error 4.11e-15, min remainder (lam <= n) -6.66e-16. Not a Yau test.

## Iteration 504: all-order series sums exactly

- `zetaExcess_tsum_geometric_hasSum` (TRUNCATED series J=400, TRUNCATED sum K=4000, HYPOTHETICAL lam/n in [0.5, 1], n = 3..10): all hold = True, max relative error 1.09e-15. Not a Yau test.

## Iteration 505: all-order rigidity

- `zetaExcess_tsum_allorder_rigidity` (TRUNCATED sum K=4000, m = 0..8, HYPOTHETICAL lam < n, n = 3..10): order-m remainder positive = True, min remainder 2.32e-35, max identity error 9.65e-16. Not a Yau test.

## Iteration 506: geometric remainder decay

- `zetaExcess_tsum_remainder_geometric_decay` (TRUNCATED sum K=4000, m = 0..8, HYPOTHETICAL lam grid, n = 3..10): R_m <= R_0 (n/(2(n-1)))^m holds = True, max R_m/bound 1.000. Not a Yau test.

## Iteration 507: one-step remainder recursion

- `zetaExcess_tsum_remainder_step` (TRUNCATED sum K=4000, m = 0..7, error relative to R_0, HYPOTHETICAL lam grid, n = 3..10): R_(m+1) = R_m (n-lam)/(n-1) holds = True, max rel error 7.71e-13. Not a Yau test.

## Iteration 508: strict remainder decrease

- `zetaExcess_tsum_remainder_strict_decrease` (CLOSED-FORM remainder, m = 0..9, HYPOTHETICAL lam grid in [n/2, n), n = 3..10): R_(m+1) < R_m holds = True, max R_(m+1)/R_m 0.750. Not a Yau test.

## Iteration 509: strict antitonicity of the remainder

- `zetaExcess_tsum_remainder_strictAnti` (CLOSED-FORM remainder, all pairs m < m' in 0..20, HYPOTHETICAL lam grid in [n/2, n), n = 3..10): holds = True, pairs checked 67200. Not a Yau test.

## Iteration 510: the remainder tends to zero

- `zetaExcess_tsum_remainder_tendsto_zero` (DIRECT partial sums to m = 80, HYPOTHETICAL lam grid in [n/2, n], n = 3..10): holds = True, max |R_80|/R_0 = 1.01e-10. Not a Yau test.

## Iteration 511: vanishing remainder is rigidity

- `zetaExcess_tsum_remainder_eq_zero_iff` (EXACT rational closed form, m = 0..12, HYPOTHETICAL lam grid in [n/2, n], n = 3..10): holds = True, cases 2184. Not a Yau test.

## Iteration 512: lambda-uniform remainder bound

- `zetaExcess_tsum_remainder_uniform_bound` (EXACT rational closed form, m = 0..12, HYPOTHETICAL lam grid in [n/2, n), n = 3..10): R_m <= 2(n-1)g^(m+1)/((n-1)^m(n-2)) holds = True, max R_m/bound 1.000 (equality at lam = n/2). Not a Yau test.

## Iteration 513: matching remainder lower bound

- `zetaExcess_tsum_remainder_lower_bound` (EXACT rational closed form, m = 0..12, HYPOTHETICAL lam grid in [n/2, n], n = 3..10): g^(m+1)/(n-1)^m <= R_m holds = True, min R_m/lower 1.029 (tends to 1 as lam -> n). Not a Yau test.

## Iteration 514: exact remainder ratio

- `zetaExcess_tsum_remainder_ratio` (EXACT rational closed form, m = 0..12, HYPOTHETICAL lam grid in [n/2, n], n = 3..10): (lam-1) R_m = (n-1) g^(m+1)/(n-1)^m holds = True; R_m/lower = (n-1)/(lam-1), at most 4.000 (lam = n/2). Not a Yau test.

## Iteration 515: remainder lower bound attained iff lam = n

- `zetaExcess_tsum_remainder_eq_lower_iff` (EXACT rational closed form, m = 0..12, HYPOTHETICAL lam grid in [n/2, n], n = 3..10): (lam-1)(R_m - L_m) = (n-lam) L_m and R_m = L_m iff lam = n: holds = True. Not a Yau test.

## Iteration 516: uniform upper bound attained only at window endpoints

- `zetaExcess_tsum_remainder_eq_uniform_iff` (EXACT rational closed form, m = 0..12, HYPOTHETICAL lam grid in [n/2, n], n = 3..10): R_m <= U_m and R_m = U_m iff lam in {n/2, n}: holds = True. Not a Yau test.

## Iteration 517: remainder antitone in lam on [n/2, n]

- `zetaExcess_tsum_remainder_antitone` (EXACT rational closed form, m = 0..12, HYPOTHETICAL lam grid in [n/2, n], n = 3..10): R_m non-increasing in lam: holds = True. Not a Yau test.

## Iteration 518: remainder strictly antitone in lam on [n/2, n]

- `zetaExcess_tsum_remainder_strictAnti_lam` (EXACT rational closed form, m = 0..12, HYPOTHETICAL lam grid in [n/2, n], n = 3..10): lam < mu => R_m(mu) < R_m(lam): holds = True. Not a Yau test.

## Iteration 519: remainder determines lam on [n/2, n]

- `zetaExcess_tsum_remainder_inj_lam` (EXACT rational closed form, m = 0..12, HYPOTHETICAL lam grid in [n/2, n], n = 3..10): distinct lam => distinct R_m: holds = True. Not a Yau test.

## Iteration 520: remainder order reflects lam order on [n/2, n]

- `zetaExcess_tsum_remainder_lt_iff` (EXACT rational closed form, m = 0..12, all pairs of a HYPOTHETICAL lam grid in [n/2, n], n = 3..10): R_m(lam) < R_m(mu) <=> mu < lam: holds = True. Not a Yau test.
- `zetaExcess_tsum_remainder_le_iff` (EXACT rational closed form, m = 0..12, all pairs of a HYPOTHETICAL lam grid in [n/2, n], n = 3..10): R_m(lam) <= R_m(mu) <=> mu <= lam: holds = True. Not a Yau test.

## Iteration 522: Connes non-strict order reflection; InjOn on [n/2, n]

- `commutator_zeta_remainder_le_iff`, `zetaExcess_tsum_remainder_injOn` (EXACT rational closed form, m = 0..12, HYPOTHETICAL eigendata C = lam*M on a 41-pt grid, n = 3..10): order reflection and injectivity: holds = True. Not a Yau test.

## Iteration 523: remainder maximal at lam = n/2 on [n/2, n]

- `zetaExcess_tsum_remainder_le_half`, `commutator_zeta_remainder_le_half` (EXACT rational closed form, m = 0..12, HYPOTHETICAL 41-pt lam grid, n = 3..10): R_m(lam) <= R_m(n/2), strict off n/2: holds = True. Not a Yau test.

## Iteration 524: strict maximality of the remainder at lam = n/2

- `zetaExcess_tsum_remainder_lt_half`, `commutator_zeta_remainder_lt_half` (EXACT rational closed form, m = 0..12, HYPOTHETICAL 40-pt lam grid in (n/2, n], n = 3..10): R_m(lam) < R_m(n/2): holds = True. Not a Yau test.

## Iteration 537: remainders form a geometric sequence

- `zetaExcess_tsum_remainder_sq_eq_mul`, `commutator_zeta_remainder_sq_eq_mul` (EXACT rational closed form, m = 0..12, HYPOTHETICAL 41-pt lam grid in [n/2, n], n = 3..10): R_(m+1)^2 = R_m R_(m+2): holds = True. Not a Yau test.

## Iteration 538: multi-step shift of the remainders

- `zetaExcess_tsum_remainder_shift`, `commutator_zeta_remainder_shift` (EXACT rational closed form, m, k = 0..8, HYPOTHETICAL 41-pt lam grid in [n/2, n], n = 3..10): (n-1)^k R_(m+k) = (n-lam)^k R_m: holds = True. Not a Yau test.

## Iteration 539: product law R_a R_b = R_c R_d for a + b = c + d

- `zetaExcess_tsum_remainder_mul_eq_of_add_eq`, `commutator_zeta_remainder_mul_eq_of_add_eq` (EXACT rational closed form, a, b = 0..6, HYPOTHETICAL 41-pt lam grid in [n/2, n], n = 3..10): holds = True. Not a Yau test.

## Iteration 540: sum of remainders sum_m R_m = (n-1)^2 (n-lam)/(lam-1)^2

- `zetaExcess_tsum_remainder_hasSum`, `commutator_zeta_remainder_hasSum` (EXACT rational tails, M = 1..30, HYPOTHETICAL 41-pt lam grid in [n/2, n], n = 3..10): holds = True; max tail after 30 terms = 4.286e-03. Not a Yau test.

## Iteration 541: total remainder vanishes iff lam = n

- `zetaExcess_tsum_remainder_tsum_eq_zero_iff`, `commutator_zeta_remainder_tsum_eq_zero_iff` (EXACT rational, HYPOTHETICAL 41-pt lam grid in [n/2, n], n = 3..10): holds = True. Not a Yau test.

## Iteration 542: total remainder <= 2n(n-1)^2/(n-2)^2

- `zetaExcess_tsum_remainder_tsum_le`, `commutator_zeta_remainder_tsum_le` (EXACT rational, HYPOTHETICAL 41-pt lam grid in [n/2, n], n = 3..10; equality at lam = n/2): holds = True. Not a Yau test.

## Iteration 543: total remainder antitone in lam on [n/2, n]

- `zetaExcess_tsum_remainder_tsum_antitone`, `commutator_zeta_remainder_tsum_antitone` (EXACT rational, HYPOTHETICAL 41-pt lam grid, n = 3..10; total 0 at lam = n): holds = True. Not a Yau test.

## Iteration 544: total remainder dominates the gap n - lam

- `zetaExcess_tsum_remainder_tsum_ge_gap`, `commutator_zeta_remainder_tsum_ge_gap` (EXACT rational, HYPOTHETICAL 41-pt lam grid, n = 3..10; equality at lam = n): holds = True. Not a Yau test.

## Iteration 545: total remainder is O(n - lam) on [n/2, n]

- `zetaExcess_tsum_remainder_tsum_le_gap`, `commutator_zeta_remainder_tsum_le_gap` (EXACT rational, HYPOTHETICAL 41-pt lam grid, n = 3..10; constant 4(n-1)^2/(n-2)^2, sharp at lam = n/2): holds = True. Not a Yau test.

## Iteration 546: total remainder strictly antitone, determines lam

- `zetaExcess_tsum_remainder_tsum_strictAnti`, `..._injective`, `commutator_zeta_remainder_tsum_injective` (EXACT rational, HYPOTHETICAL 41-pt lam grid, n = 3..10): holds = True. Not a Yau test.

## Iteration 547: total remainder separates lam linearly

- `zetaExcess_tsum_remainder_tsum_sub_ge`, `commutator_zeta_remainder_tsum_sub_ge` (EXACT rational, HYPOTHETICAL 21-pt lam grid, n = 3..10; R(lam) - R(mu) >= mu - lam): holds = True. Not a Yau test.

## Iteration 548: total remainder drop is Lipschitz in lam

- `zetaExcess_tsum_remainder_tsum_sub_le`, `commutator_zeta_remainder_tsum_sub_le` (EXACT rational, HYPOTHETICAL 21-pt lam grid, n = 3..10; R(lam) - R(mu) <= 4(n-1)^2(3n-2)(mu-lam)/(n-2)^3): holds = True, max slope/L = 0.9056. Not a Yau test.

## Iteration 549: total remainder is midpoint-convex in lam

- `zetaExcess_tsum_remainder_tsum_midpoint_convex`, `commutator_zeta_remainder_tsum_midpoint_convex` (EXACT rational, HYPOTHETICAL 21-pt lam grid, n = 3..10; R((lam+mu)/2) <= (R(lam)+R(mu))/2): holds = True. Not a Yau test.

## Iteration 550: total remainder is convex in lam

- `zetaExcess_tsum_remainder_tsum_convex`, `commutator_zeta_remainder_tsum_convex` (EXACT rational, HYPOTHETICAL 11-pt lam grid x 11 t values, n = 3..10; R(t lam + (1-t) mu) <= t R(lam) + (1-t) R(mu)): holds = True. Not a Yau test.

## Iteration 551: chord bound for the total remainder

- `zetaExcess_tsum_remainder_tsum_le_chord`, `commutator_zeta_remainder_tsum_le_chord` (EXACT rational, HYPOTHETICAL 21-pt lam grid, n = 3..10; R(lam) <= 4(n-1)^2(n-lam)/(n-2)^2, equality at lam = n/2, n): holds = True, endpoint equality = True. Not a Yau test.

## Iteration 552: strict gap lower bound for the total remainder

- `zetaExcess_tsum_remainder_tsum_gt_gap`, `commutator_zeta_remainder_tsum_gt_gap` (EXACT rational, HYPOTHETICAL 21-pt lam grid, n = 3..10; n - lam < R(lam) for lam < n, equality at lam = n): holds = True, equality at n = True. Not a Yau test.

## Iteration 553: strict chord bound for the total remainder

- `zetaExcess_tsum_remainder_tsum_lt_chord`, `commutator_zeta_remainder_tsum_lt_chord` (EXACT rational, HYPOTHETICAL 21-pt lam grid, n = 3..10; R(lam) < chord for n/2 < lam < n, equality at endpoints): holds = True, endpoint equality = True. Not a Yau test.

## Iteration 554: quadratic lower bound for the total remainder

- `zetaExcess_tsum_remainder_tsum_ge_quadratic`, `commutator_zeta_remainder_tsum_ge_quadratic` (EXACT rational, HYPOTHETICAL 21-pt lam grid, n = 3..10; (n-lam) + 2(n-lam)^2/(n-1) <= R(lam), equality only at lam = n): holds = True, equality at n = True. Not a Yau test.

## Iteration 555: strict quadratic lower bound for the total remainder

- `zetaExcess_tsum_remainder_tsum_gt_quadratic`, `commutator_zeta_remainder_tsum_gt_quadratic` (EXACT rational, HYPOTHETICAL 20-pt lam grid in [n/2, n), n = 3..10; strict bound holds = True, gap identity d^3(3(n-1)-2d) = True). Not a Yau test.

## Iteration 556: cubic lower bound for the total remainder

- `zetaExcess_tsum_remainder_tsum_ge_cubic`, `commutator_zeta_remainder_tsum_ge_cubic` (EXACT rational, HYPOTHETICAL 21-pt lam grid in [n/2, n], n = 3..10; d + 2d^2/(n-1) + 3d^3/(n-1)^2 <= T(lam) holds = True, gap identity d^4(4(n-1)-3d) = True). Not a Yau test.

## Iteration 557: quartic lower bound for the total remainder

- `zetaExcess_tsum_remainder_tsum_ge_quartic`, `commutator_zeta_remainder_tsum_ge_quartic` (EXACT rational, HYPOTHETICAL 21-pt lam grid in [n/2, n], n = 3..10; d + 2d^2/a + 3d^3/a^2 + 4d^4/a^3 <= T(lam), a = n-1, holds = True, gap identity d^5(5a-4d) = True). Not a Yau test.

## Iteration 558: strict quartic lower bound for the total remainder

- `zetaExcess_tsum_remainder_tsum_gt_quartic`, `commutator_zeta_remainder_tsum_gt_quartic` (EXACT rational, HYPOTHETICAL 21-pt lam grid in [n/2, n], n = 3..10; quartic gap > 0 for lam < n: True, = 0 at lam = n: True, min gap below n = 6.192e-07). Not a Yau test.

## Iteration 559: strict quintic lower bound for the total remainder

- `zetaExcess_tsum_remainder_tsum_gt_quintic`, `commutator_zeta_remainder_tsum_gt_quintic` (EXACT rational, HYPOTHETICAL 21-pt lam grid in [n/2, n], n = 3..10; quintic gap > 0 for lam < n: True, = 0 at lam = n: True, gap identity d^6(6a-5d) = True, min gap below n = 2.266e-08). Not a Yau test.

## Iteration 560: strict bound by every order-K partial sum

- `zetaExcess_tsum_remainder_tsum_gt_partial`, `commutator_zeta_remainder_tsum_gt_partial` (EXACT rational, HYPOTHETICAL 21-pt lam grid in [n/2, n], n = 3..10, K = 0..12; gap > 0 for lam < n: True, = 0 at lam = n: True, monotone in K: True, min gap below n = 7.070e-19). Not a Yau test.
