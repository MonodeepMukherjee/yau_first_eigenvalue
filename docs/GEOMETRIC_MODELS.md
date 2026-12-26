# Ten geometric models around Yau's first eigenvalue conjecture

**The conjecture is still open. None of these models proves it.** Each one isolates a geometric
mechanism that could push λ₁ below n and measures which way it pushes. Most of the evidence is
numerical or formal asymptotics; the "Kind" column says which. No literature search was done, so
nothing here is claimed to be new to the field, only new to this repository.

| # | Model | What it shows | Kind |
|---|---|---|---|
| 1 | [Scherk wings](../visuals_geometric/m01_scherk_entropy.png) | As k → ∞, 2m−1 extra modes of ξ_{m,k} approach 2. Necks shift them **up**, for every number of sheets N ≤ 200. For two spheres crossing at angle 2φ the shift is 3·H(sin²φ)/(k+1), with H the Shannon entropy. | formal leading order; the alternating-mode limits agree with finite elements to 1.5% (m = 1, 2, 3) |
| 2 | [Neck cells of doublings](../visuals_geometric/m02_doubling_cell.png) | The odd sheet mode is a twin of the Jacobi height field, so λ_odd ≈ \|A\|² + n ≥ n. For the Clifford torus it is ≈ 4. | formal bound and glued model, inaccurate for m ≤ 5 |
| 3 | [Crofton](../visuals_geometric/m03_crofton_cheeger.png) | **No-go:** if Σ = −Σ, Cheeger's inequality gives less than n/(2π) in every dimension. | elementary proof, checked on meshes |
| 4 | [Two-piece map](../visuals_geometric/m04_two_piece.png) | A great sphere cutting Σ into 3 or more pieces certifies λ₁ < n. Lawson surfaces show none. Ruled tori fail only on a null set of directions, so random search misses them. | numerical; Ros's theorem covers the embedded case |
| 5 | [Reilly ledger](../visuals_geometric/m05_reilly_budget.png) | Averaged over the coordinates, the Hessian term dropped by Choi–Wang is exactly n. **No-go:** keeping only a uniform Hessian bound cannot beat 0.703n (n = 2) or 0.623n (n = 12). | exact identities, verified to 5e-9 |
| 6 | [Touching balls](../visuals_geometric/m06_touching_balls.png) | On ξ_{1,k} the ball curvature grows like k+1, so gains over n/2 that depend on max \|A\| vanish with genus. It diverges on an immersed control. | mesh measurement |
| 7 | [Delaunay tori](../visuals_geometric/m07_delaunay_tori.png) | **Obstruction:** embedded CMC tori have H → 0 and λ₁ → 0. A proof must use H = 0 exactly, or a curvature bound. | numerical ODE family |
| 8 | [Ruled tori τ_{m,k}](../visuals_geometric/m08_ruled_tori.png) | For m ≤ 12, only the embedded member has λ₁ = 2. The others also fall below n/2. | numerical; matches Penskoi's index formula on all 15 tori. Since then proved in Lean for all m and k: [report](../results_lawson_tau/LAWSON_TAU_REPORT.md) |
| 9 | [Hypertori blocks](../visuals_geometric/m09_hypertori_blocks.png) | Carlotto–Schulz hypertori: λ₁ = N in every symmetry block, for 25 values of 2 ≤ n ≤ 60. | floating point, not certified |
| 10 | [Berger spheres](../visuals_geometric/m10_berger_spheres.png) | The stronger guess λ₁ ≥ min Ric holds for the minimal torus and sphere, with equality only at the round metric. | exact (torus), numerical (sphere) |

## What this says about a proof

- **Ruled out as sufficient on their own:** isoperimetry of Σ (3), a Hessian-only Reilly bound (5),
  bounds that decay with max |A| (6), and arguments stable under small H (7).
- **Consistent mechanism in the gluing models (1, 2):** the relative sheet modes obey the same local
  equation as a coordinate or a Jacobi field, and the necks add a non-negative shift.
- **Leads:**
  1. Prove positivity of the Scherk shift for every N, and make the matched asymptotics rigorous.
  2. In model 9 the nearest competitor behaves like N(2 + 0.215/n) at large n. A proof of the limit
     would settle the critical block (0,0) for all large n, i.e. step B of [the hypertori target](TARGET_CARLOTTO_SCHULZ.md).
     The solve also gives r₀(2) = 1.232151, matching §5.1 of Perdomo's Part II and not its Table 1.
  3. Use the averaged Hessian identity (5) together with the curvature term, not instead of it.

## Known limits

- Model 1's doublet modes were only solved on coarse meshes, and sit 14–25% above their limits at
  k = 12. The precise comparison is for the alternating mode.
- In model 2 the neck size is set by the balancing condition, so λ_odd = 4 on the flat cell is an
  input. The even branch falling below 2 at small m is model error: those modes are the coordinates.
- Model 9 omits blocks with i + j ≥ 4, whose lowest eigenvalues are larger by monotonicity.

## Reproduce

```bash
for f in scripts/geometric_models/m*.py; do python3 $f; done
```

```bash
python3 -m pytest tests/test_geometric_models.py
```

Model 1 takes about 3 minutes and the rest about a minute or less each. Data is in
`results_geometric/`, figures are in `visuals_geometric/`.
