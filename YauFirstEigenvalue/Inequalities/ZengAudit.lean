module

public import YauFirstEigenvalue.CliffordSpectrum
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Audit of Zeng, arXiv:2508.06123 ("The first eigenvalue … I: Yau's conjecture")

Zeng's argument (§§3–8) takes a coordinate function `xᵢ`, which satisfies `Δxᵢ = -n xᵢ` by
Takahashi's theorem, perturbs it to `u_β = xᵢ (1 - β⁻¹ e^{-β d(p,p₀)²})`, shows `u_β → xᵢ` in
`H¹` and `R[u_β] → n`, and concludes (§8.2) that `λ₁ = inf R = n`.

The last step is the inference

  "a sequence whose Rayleigh quotients tend to `c` (and which converges to a test function with
   quotient `c`) witnesses `inf R = c`".

This module shows formally that:

* what the argument does prove is only `λ₁ ≤ n` (`rayleigh_limit_upper`), the classical
  coordinate bound already in `Inequalities/CoordinateIntegral`;
* the inference itself is false, even with continuity of `R` and `u_k → x`
  (`not_zengInference`);
* run verbatim on an embedded minimal hypersurface, the equatorial `Sⁿ ⊂ Sⁿ⁺¹`, with a
  degree-2 spherical harmonic in place of `xᵢ`, the same steps would "prove"
  `λ₁ = 2(n+1)`, while in fact `λ₁ = n` (`zeng_argument_overclaims_on_equator`).

So the paper does not settle Yau's conjecture; the status row stays "open".
-/

@[expose] public section

namespace YauFirstEigenvalue.ZengAudit

open Filter Topology YauFirstEigenvalue.Clifford

/-- What the argument proves: if `R(u k) → c`, then `inf R ≤ c`. With `u = u_β` and
`c = n` this is `λ₁ ≤ n` and nothing more. -/
theorem rayleigh_limit_upper {X : Type*} (R : X → ℝ) (hR : BddBelow (Set.range R))
    (u : ℕ → X) (c : ℝ) (hu : Tendsto (fun k => R (u k)) atTop (𝓝 c)) :
    sInf (Set.range R) ≤ c :=
  ge_of_tendsto hu (Eventually.of_forall fun k => csInf_le hR ⟨u k, rfl⟩)

/-- The inference of Zeng §8.2, stated in the strongest form the paper supplies:
`R` continuous and bounded below, `u k → x`, `R (u k) → R x`; conclusion `inf R = R x`. -/
def ZengInference : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (R : X → ℝ), Continuous R → BddBelow (Set.range R) →
    ∀ (x : X) (u : ℕ → X), Tendsto u atTop (𝓝 x) →
      Tendsto (fun k => R (u k)) atTop (𝓝 (R x)) → sInf (Set.range R) = R x

/-- The inference is false: two "eigenfunctions" with Rayleigh quotients `1 < 2`, and the
constant sequence at the second. -/
theorem not_zengInference : ¬ ZengInference := by
  intro h
  let _ : TopologicalSpace (Fin 2) := ⊥
  have hdisc : DiscreteTopology (Fin 2) := ⟨rfl⟩
  let R : Fin 2 → ℝ := ![1, 2]
  have hbdd : BddBelow (Set.range R) := (Set.finite_range R).bddBelow
  have := h (Fin 2) R continuous_of_discreteTopology hbdd 1 (fun _ => 1)
    tendsto_const_nhds tendsto_const_nhds
  have hle : sInf (Set.range R) ≤ 1 := csInf_le hbdd ⟨0, rfl⟩
  rw [this] at hle
  simp [R] at hle

/-- On the round unit `Sⁿ` the least nonzero eigenvalue is `n` (degree 1). -/
theorem sphere_lambda1 (n : ℕ) (hn : 1 ≤ n) :
    IsLeast {μ | ∃ j : ℕ, 1 ≤ j ∧ μ = sphereEigenvalue n j 1} (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have h1 : ((n : ℝ) / n) = 1 := div_self hn0
  refine ⟨⟨1, le_rfl, ?_⟩, ?_⟩
  · simp [sphereEigenvalue]
  · rintro μ ⟨j, hj, rfl⟩
    have := sphere_term_ge n n j hn (by omega) hj
    rwa [h1] at this

/-- Degree-2 spherical harmonics on the unit `Sⁿ` have eigenvalue `2(n+1)`. -/
theorem sphere_degree_two (n : ℕ) : sphereEigenvalue n 2 1 = 2 * ((n : ℝ) + 1) := by
  simp [sphereEigenvalue]; ring

/-- The equator `Sⁿ ⊂ Sⁿ⁺¹` is a closed embedded (totally geodesic) minimal hypersurface.
Zeng's steps use only that the seed `f` is a smooth eigenfunction (`Δf = -μ f`), which holds for
a degree-2 harmonic with `μ = 2(n+1)`; they would give `R[u_β] → 2(n+1)` and "`λ₁ = 2(n+1)`".
But `λ₁ = n < 2(n+1)`. Hence the argument is unsound, independently of the choice of seed. -/
theorem zeng_argument_overclaims_on_equator (n : ℕ) (hn : 1 ≤ n) :
    IsLeast {μ | ∃ j : ℕ, 1 ≤ j ∧ μ = sphereEigenvalue n j 1} (n : ℝ) ∧
      sphereEigenvalue n 2 1 ∈ {μ | ∃ j : ℕ, 1 ≤ j ∧ μ = sphereEigenvalue n j 1} ∧
      (n : ℝ) < sphereEigenvalue n 2 1 := by
  refine ⟨sphere_lambda1 n hn, ⟨2, by norm_num, rfl⟩, ?_⟩
  rw [sphere_degree_two]
  have : (0 : ℝ) ≤ n := by positivity
  linarith

end YauFirstEigenvalue.ZengAudit
