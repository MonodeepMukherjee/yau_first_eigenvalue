/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Heintze–Karcher focal bound for minimal surfaces in `S³` (analytic core)

Let `Σ ⊂ S³` be a closed embedded minimal surface with principal curvatures `±κ`, splitting
`S³` into `Ω₊ ⊔ Ω₋`, and let `W±` be the depth of `Ω±` (max distance to `Σ`). Along a unit
normal geodesic the volume Jacobian is `(cos t - κ sin t)(cos t + κ sin t) = cos²t - κ²sin²t`,
which is positive before the Münzner focal distance `arctan (1/κ)` and at most `cos² t`.
Integrating over `Σ × [0, W±]` gives `|Ω±| ≤ |Σ| · hk W±` with
`hk W = ∫₀^W cos² = W/2 + sin (2W)/4`, hence

    2π² ≤ |Σ| · (hk W₊ + hk W₋).

This file proves the one-dimensional facts and the final algebra; the geometric input
(the normal exponential map covers `Ω±` within depth `W±`) is taken as a hypothesis.

* `integral_cos_sq_eq_hk`, `jacobian_le_cos_sq`, `jacobian_pos_of_lt_focal`;
* `hk_le_pi_div_four`: `hk W ≤ π/4` for `W ≤ π/2`;
* `two_pi_sq_le_area_mul_hk`, `four_pi_le_area`: the area bound and its `4π` corollary.
-/

@[expose] public section

open Real intervalIntegral

namespace YauFirstEigenvalue.Inequalities.HeintzeKarcher

/-- The Heintze–Karcher depth profile `∫₀^W cos² t dt`. -/
noncomputable def hk (W : ℝ) : ℝ := W / 2 + sin (2 * W) / 4

theorem integral_cos_sq_eq_hk (W : ℝ) : ∫ t in (0 : ℝ)..W, cos t ^ 2 = hk W := by
  rw [integral_cos_sq, hk, sin_two_mul]
  simp
  ring

theorem jacobian_le_cos_sq (κ t : ℝ) : cos t ^ 2 - κ ^ 2 * sin t ^ 2 ≤ cos t ^ 2 := by
  nlinarith [sq_nonneg (κ * sin t)]

/-- Before the focal distance the Jacobian is positive (pointwise Münzner constraint). -/
theorem jacobian_pos_of_lt_focal {κ t : ℝ} (hκ : 0 < κ) (ht0 : 0 ≤ t)
    (ht : t < arctan (1 / κ)) : 0 < cos t ^ 2 - κ ^ 2 * sin t ^ 2 := by
  have hpi : t < π / 2 := ht.trans (arctan_lt_pi_div_two _)
  have hc : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hpi⟩
  have hs : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith)
  have htan : tan t < 1 / κ := by
    have := (strictMonoOn_tan.lt_iff_lt ⟨by linarith [pi_pos], hpi⟩
      ⟨by linarith [neg_pi_div_two_lt_arctan (1 / κ), pi_pos], arctan_lt_pi_div_two _⟩).2 ht
    rwa [tan_arctan] at this
  rw [tan_eq_sin_div_cos, div_lt_div_iff₀ hc hκ, one_mul] at htan
  have h1 : κ * sin t < cos t := by linarith
  nlinarith [mul_nonneg hκ.le hs]

theorem hk_le_pi_div_four {W : ℝ} (h1 : W ≤ π / 2) : hk W ≤ π / 4 := by
  have hs : sin (2 * W) ≤ π - 2 * W := by
    have := sin_le (show 0 ≤ π - 2 * W by linarith)
    rwa [sin_pi_sub] at this
  unfold hk
  linarith

/-- Summing the two tube bounds `|Ω±| ≤ |Σ| hk W±` with `|Ω₊| + |Ω₋| = 2π²`. -/
theorem two_pi_sq_le_area_mul_hk {A volP volM Wp Wm : ℝ}
    (hP : volP ≤ A * hk Wp) (hM : volM ≤ A * hk Wm) (hsum : volP + volM = 2 * π ^ 2) :
    2 * π ^ 2 ≤ A * (hk Wp + hk Wm) := by
  rw [mul_add]
  linarith

/-- Depths are at most `π/2`, so the bound recovers `|Σ| ≥ 4π`. -/
theorem four_pi_le_area {A volP volM Wp Wm : ℝ} (hA : 0 ≤ A)
    (hP : volP ≤ A * hk Wp) (hM : volM ≤ A * hk Wm) (hsum : volP + volM = 2 * π ^ 2)
    (hp1 : Wp ≤ π / 2) (hm1 : Wm ≤ π / 2) :
    4 * π ≤ A := by
  have h := two_pi_sq_le_area_mul_hk hP hM hsum
  have h2 : A * (hk Wp + hk Wm) ≤ A * (π / 2) := by
    apply mul_le_mul_of_nonneg_left _ hA
    linarith [hk_le_pi_div_four hp1, hk_le_pi_div_four hm1]
  nlinarith [pi_pos]

end YauFirstEigenvalue.Inequalities.HeintzeKarcher

end
