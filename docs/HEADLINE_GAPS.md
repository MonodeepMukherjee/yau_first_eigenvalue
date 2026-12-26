# Gaps in the headline claims: what was closed and what was not

Yau's conjecture is open, and nothing here proves it. Everything marked *input* is a named hypothesis.

## 1. A correction: Choi–Wang was vacuous

`EmbeddedMinimalHypersurface` had the field

    h_reilly_selected : ∀ II_sel : ℝ, 0 ≤ II_sel → n * energy + II_sel ≤ 2 * lambda1 * energy

The right side does not depend on `II_sel`, so a large `II_sel` gives a contradiction. No object of
this type existed, and `choi_wang_lower_bound` said nothing. `#print axioms` cannot see this. Now
there is one Reilly inequality for each side of `Σ`, with its own energy.
`exists_embeddedMinimalHypersurface` proves that the hypotheses can be satisfied.

### All other structures

`YauFirstEigenvalue/Consistency.lean` has a witness for each structure of the library, checked by the
kernel. `tests/test_structure_witnesses.py` fails if a structure has none.

* **`WhiteRegular` was also contradictory.** Its field `∀ (Θ A2 : ℝ), 1 ≤ Θ → Θ < 1 + ε₀ → A2 ≤ C`
  bounded every real number. `curvature_bounded_of_low_entropy` and `smooth_regime_curvature` were
  vacuous. The structure now refers to the density and the curvature of one flow. An earlier version
  of this page said that no other structure had this defect; that was wrong.
* **`SpectralTracking` and `TiledMinimalSurface` contain their conclusion.** They can be satisfied, but
  only with `λ₁ = n` (`spectralTracking_forces`, `tiledMinimalSurface_forces`). Theorems that conclude
  `λ₁ = n` from them prove nothing about the conjecture.
* All others can be satisfied.

What this does not show: that the fields hold for minimal hypersurfaces; that each theorem's further
hypotheses are consistent with the structure. For the hypertori `S^p × S^p × S¹` and the three-factor
curves, the witnesses are Clifford hypersurfaces of other multiplicities. The curves that satisfy all
hypotheses of `isLeast_dim_of_exchange`, `isLeast_rayleigh_of_exchange` and
`isLeast_dim_of_permutations` are known from the literature or numerically, not in Lean.

## 2. Reilly's identity (`ChoiWang/ReillyIdentity`)

| Proved | Input |
| :-- | :-- |
| Bochner's formula in divergence form, from the commutation of derivatives in curvature 1 | Stokes' theorem on `Ω` (twice) and on `Σ` |
| the boundary term, from the Gauss and Weingarten formulas | the harmonic extension exists, with integrable terms |
| `2λ∫\|∇f\|² = n∫\|∇f\|² + ∫\|∇²f\|² + ∫II(∇u,∇u)` | `Σ` bounds two sides (`opposite`) |
| `λ ≥ n/2`, and `λ > n/2` | for the strict bound: the Hessian is continuous (`reg`) |

`∫|∇²f|² ≥ δ∫|∇f|²` would improve the bound to `(n+δ)/2`. No universal `δ` is proved.

## 3. From separated equations to all test functions (`Inequalities/OrbitRayleigh`)

For `O(k₁) × O(k₂)`-invariant arcs and for the Carlotto–Schulz hypertori with every `p ≥ 1`, `n` is
the least Rayleigh quotient over **all** test functions of mean zero (`C¹` in the arclength).

* Non-invariant part: Picone's inequality against the radii gives quotient `≥ n` on *every* profile
  curve, embedded or not. So an eigenvalue below `n` has an invariant eigenfunction.
* With a mirror symmetry, only the *even* invariant functions are left (`isLeast_rayleigh_of_evenGap`).
* Input: the metric formula, the first eigenvalue of round spheres, and existence of the curves.

## 4. Certificates (`scripts/rayleigh_certificate.py`, `RayleighCertificate`, `ProfileCertificates`)

`λ₁ = 4, 5, 8` for `S¹×S²×S¹`, `S¹×S³×S¹`, `S²×S⁵×S¹`, which have no exchange symmetry. Lean proves the
bound for the discretization error and checks the rational certificate. The bounds on the length and
the orbit volume (`Encloses`) come from interval arithmetic outside Lean and are an input. The same
script can look for a counterexample: a case with `λ₁ < n` has no certificate. None was found, but only
these three cases were run.

## 5. The second variation (`Inequalities/SecondVariationDefect`)

* `∑ₐ Q(νₐ u) = (λ - n)∫u²`: `λ < n` holds if and only if this trace over the `n+2` ambient directions
  is negative. So a counterexample has a specific destabilizing direction `νₐ u`.
* If `∫|∇u|² ≤ ∫|A|²u²` on the space `V` of these functions, and `V` meets the span of the `νₐ` only
  in `0`, the index is at least `n + 2 + dim V`.
* **Negative result.** `index_constraints_consistent`: the hypotheses behind "index ≥ 6" hold for a
  quadratic form on `ℝ⁶` with eigenvalue `1 < 2`. Counting alone cannot exclude a counterexample.

## 6. Rayleigh quotients (`Inequalities/RayleighGuard`)

The step in arXiv:2508.06123, §8.2 used a sequence as evidence for a lower bound, but a sequence gives
only an upper bound. `TestFunction` requires membership in the form domain, orthogonality to constants
and positive mass, and `lambda1_eq_iff` states what is needed: a bound for every test function.
`sInf_unguarded_mass` and `sInf_unguarded_orth` show that without either guard the infimum is `0`.

The library was searched for the same mistake, by reading and not by a tool:

* `SteklovEigenspace.sigma1` is the only infimum of a quotient. It requires `u ≠ 0` in a normed space
  and mean zero, so the mass is positive.
* All other lemmas assume `λ∫u² ≤ ∫|∇u|²`, where mass zero does no harm. That `u` has mean zero is
  only implicit in that hypothesis.

## 7. Low dimensions (`Inequalities/LowDimWindow`)

* Pinching `|A|²` never improves `n/2`: if the Lichnerowicz bound is better, then `A = 0`.
* `n = 2`: with the bound of Yang and Yau (input), area above `4π(g+1)` would give a counterexample.
* `n = 3`: `λ₁ = 3` for the minimal hypertorus in `S⁴`, from §3.

No invariant was found that shrinks `[n/2, n]` for a general `Σ`.

## 8. Benchmark

`scripts/eval/lemma_bench.py`, 12 frozen lemmas: the tactic list without an LLM solves 2. No LLM was
run, so there is no comparison yet. See [LESSONS.md](LESSONS.md).
