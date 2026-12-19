# Tropical / Berkovich skeleton and moment-polytope sweep

Runtime 472 s on 3 workers. Raw rows: `benchmarks/tropical_berkovich_results.jsonl`.

**Scope.** These are model computations on metric graphs and on the product family S^k x S^{n-k}. They do not prove Yau's conjecture. The skeleton eigenvalue depends on the edge-length normalisation: ell* = pi/(2 sqrt 2) is chosen so that lambda_1(K_{2,m+1}) = 2.

## 1. Skeleta, g = 1..50

| family | genus range | lambda_1 (exact) | max abs(secular - exact) | max rel err FEM 40k |
|---|---|---|---|---|
| K_{2,m+1} | 1-50 | 2.0000000000 - 2.0000000000 | 1.55e-15 | 1.33e-06 |
| trivalent (theta, K4, prism) | 2-50 | 0.0089 - 8.0000 | 1.60e-08 | - |

Same edge length, different combinatorics: the trivalent prism skeleton at g = 50 has lambda_1 = 0.0089, decaying like 1/g^2. Only the low-diameter bipartite skeleton keeps lambda_1 = 2 uniformly in genus.

Discrete Lawson xi_{g,1} meshes from earlier runs (finest mesh per genus): g=1: 2.0026, g=2: 2.0027, g=3: 2.0021, g=4: 2.0012, g=5: 2.0011, g=6: 2.0009, g=7: 1.9999, g=8: 1.9998, g=9: 1.9986, g=10: 2.0000, g=11: 1.9985, g=12: 1.9993. Choe-Soret proved lambda_1(xi_{g,1}) = 2.

FEM refinement (P1, consistent mass), K_{2,m+1}:

| genus | nodes | abs error |
|---|---|---|
| 1 | 2500 | 1.05e-06 |
| 1 | 5000 | 2.63e-07 |
| 1 | 10000 | 6.53e-08 |
| 1 | 20000 | 1.79e-08 |
| 1 | 40000 | 5.56e-09 |
| 50 | 2501 | 6.58e-04 |
| 50 | 5051 | 1.64e-04 |
| 50 | 10049 | 4.20e-05 |
| 50 | 20045 | 1.06e-05 |
| 50 | 40037 | 2.66e-06 |

## 2. Asymmetry basin (K_{2,m+1}, 8 random edge-length perturbations)

| eps | mean abs(lambda_1 - 2), g=1 | g=10 | g=50 | min lambda_1 over g |
|---|---|---|---|---|
| 0.01 | 0.0106 | 0.0259 | 0.0321 | 1.9618 |
| 0.02 | 0.0213 | 0.0512 | 0.0634 | 1.9247 |
| 0.05 | 0.0533 | 0.1243 | 0.1528 | 1.8194 |
| 0.1 | 0.1074 | 0.2371 | 0.2886 | 1.6623 |
| 0.2 | 0.2184 | 0.4333 | 0.5184 | 1.4034 |
| 0.3 | 0.3349 | 0.5976 | 0.7045 | 1.2006 |

## 3. Single-neck dumbbell (Cheeger collapse)

At neck weight w = 1e-03, lambda_1 <= 2.07e-04 for every asymmetry eps in [0, 0.4]. Lean `no_single_edge_neck` shows such a graph is never tropically balanced. Balancing does not by itself give a gap: thin necks of two or more edges are balanced and can still collapse.

## 4. Degeneration proxies

- `clifford_offbalance_n4`: abs(lambda_1 - n) ~ t^0.97
- `skeleton_asymmetry`: abs(lambda_1 - n) ~ t^0.98

## 5. Moment polytope / DH sweep, n = 3..8

| n | k | slices | lambda_1 at c=k/n | min shell at balance | max lambda_1 off balance | SL max rel err | DH mean err |
|---|---|---|---|---|---|---|---|
| 3 | 1 | 202 | 3.000000 | 3.0000 | 2.9940 | 5.5e-09 | 1.6e-04 |
| 3 | 2 | 202 | 3.000000 | 3.0000 | 2.9940 | 5.5e-09 | 6.4e-04 |
| 4 | 1 | 202 | 4.000000 | 4.0000 | 3.9936 | 3.7e-09 | 4.3e-04 |
| 4 | 2 | 201 | 4.000000 | 4.0000 | 3.9620 | 5.5e-09 | 2.6e-04 |
| 4 | 3 | 202 | 4.000000 | 4.0000 | 3.9936 | 3.7e-09 | 4.1e-04 |
| 5 | 1 | 202 | 5.000000 | 5.0000 | 4.9850 | 7.3e-09 | 1.6e-04 |
| 5 | 2 | 202 | 5.000000 | 5.0000 | 4.9933 | 5.5e-09 | 5.3e-04 |
| 5 | 3 | 202 | 5.000000 | 5.0000 | 4.9933 | 5.5e-09 | 8.2e-04 |
| 5 | 4 | 202 | 5.000000 | 5.0000 | 4.9850 | 7.3e-09 | 6.3e-04 |
| 6 | 1 | 202 | 6.000000 | 6.0000 | 5.9809 | 1.1e-08 | 3.3e-04 |
| 6 | 2 | 202 | 6.000000 | 6.0000 | 5.9880 | 7.3e-09 | 8.5e-04 |
| 6 | 3 | 201 | 6.000000 | 6.0000 | 5.9429 | 3.7e-09 | 5.0e-04 |
| 6 | 4 | 202 | 6.000000 | 6.0000 | 5.9880 | 7.3e-09 | 9.8e-04 |
| 6 | 5 | 202 | 6.000000 | 6.0000 | 5.9809 | 1.1e-08 | 5.0e-05 |
| 7 | 1 | 202 | 7.000000 | 7.0000 | 6.9767 | 1.5e-08 | 2.0e-04 |
| 7 | 2 | 202 | 7.000000 | 7.0000 | 6.9832 | 1.1e-08 | 8.9e-06 |
| 7 | 3 | 202 | 7.000000 | 7.0000 | 6.9930 | 7.3e-09 | 5.5e-04 |
| 7 | 4 | 202 | 7.000000 | 7.0000 | 6.9930 | 7.3e-09 | 1.1e-04 |
| 7 | 5 | 202 | 7.000000 | 7.0000 | 6.9832 | 1.1e-08 | 8.2e-04 |
| 7 | 6 | 202 | 7.000000 | 7.0000 | 6.9767 | 1.5e-08 | 2.0e-04 |
| 8 | 1 | 202 | 8.000000 | 8.0000 | 7.9618 | 1.8e-08 | 3.1e-04 |
| 8 | 2 | 202 | 8.000000 | 8.0000 | 7.9872 | 1.5e-08 | 7.8e-04 |
| 8 | 3 | 202 | 8.000000 | 8.0000 | 7.9957 | 1.1e-08 | 3.4e-04 |
| 8 | 4 | 201 | 8.000000 | 8.0000 | 7.9239 | 7.3e-09 | 4.7e-04 |
| 8 | 5 | 202 | 8.000000 | 8.0000 | 7.9957 | 1.1e-08 | 5.9e-04 |
| 8 | 6 | 202 | 8.000000 | 8.0000 | 7.9872 | 1.5e-08 | 4.6e-04 |
| 8 | 7 | 202 | 8.000000 | 8.0000 | 7.9618 | 1.8e-08 | 2.2e-04 |

All nonzero lattice shells >= n at the balanced slice: True. Off balance, lambda_1 < n on every slice, because those products are not minimal.

