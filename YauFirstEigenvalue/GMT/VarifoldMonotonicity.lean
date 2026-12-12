/-
Copyright (c) 2026 Monodeep Mukherjee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Monotonicity formula (analytic core) and `|Σ| ≥ |Sⁿ|` for minimal hypersurfaces of `Sⁿ⁺¹`

For a stationary integral `k`-varifold `V` in `ℝᴺ` and `p ∈ spt V`, the first variation formula
with the radial field `X = φ(|x - p|)(x - p)` gives the differential inequality
`k M(r) ≤ r M'(r)` for the mass `M(r) = ‖V‖(B_r(p))`. Its integrated form is Allard's
monotonicity formula: `r ↦ M(r) / (ω_k r^k)` is nondecreasing.

A closed minimal `Σⁿ ⊂ Sⁿ⁺¹` gives the stationary cone `CΣ = {t x : t ≥ 0, x ∈ Σ} ⊂ ℝⁿ⁺²`
(`k = n + 1`). At a point `p ∈ Σ` its density is `1` (multiplicity one). At infinity its
density is that of the vertex, `|Σ| / |Sⁿ|`. Monotonicity then gives `|Σ| ≥ |Sⁿ|`.

What is proved here:

* `monotoneOn_mass_ratio`: the ODE step `k M ≤ r M'` ⇒ `M(r)/r^k` nondecreasing on `(0, ∞)`
  (mean value theorem).
* `density_le_of_monotone`: a nondecreasing density has limit at `0⁺` at most its limit at `∞`.
* `cone_density_at_infty`: if `c (R-1)^k ≤ M(R) ≤ c (R+1)^k` for `R ≥ 1` (the cone over `Σ`,
  `c = |Σ|/k`, seen from a point `p` with `|p| = 1`), then `M(R)/(ω R^k) → c/ω`.
* `area_ge_sphere`: `|Sⁿ| ≤ |Σ|`, assembled from these.
* `area_ge_four_pi`: for `n = 2`, `|Σ| ≥ 4π`. Compare `HeintzeKarcher.four_pi_le_area`, which
  gets the same bound from a different hypothesis.

What is a **hypothesis** (`StationaryConeData`): the differential inequality, which comes
from the first variation of a stationary varifold; density one at `p`; and the
`B_{R-1}(0) ⊂ B_R(p) ⊂ B_{R+1}(0)` mass sandwich, with the cone mass `|Σ| R^k / k` in `B_R(0)`.
Varifolds, the first variation, the Michael–Simon Sobolev inequality, Allard regularity and
Almgren–Pitts min-max are **not** formalized.
-/

@[expose] public section

namespace YauFirstEigenvalue.GMT

open Set Filter Topology

/-- **Monotonicity, ODE step.** If `M` is differentiable on `(0, ∞)` with `k M(r) ≤ r M'(r)`,
then `r ↦ M(r) / r^k` is nondecreasing on `(0, ∞)`. -/
theorem monotoneOn_mass_ratio {M M' : ℝ → ℝ} {k : ℕ}
    (hM : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt M (M' r) r)
    (hineq : ∀ r ∈ Ioi (0 : ℝ), (k : ℝ) * M r ≤ r * M' r) :
    MonotoneOn (fun r => M r / r ^ k) (Ioi 0) := by
  have hderiv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt (fun r => M r / r ^ k)
      ((M' r * r ^ k - M r * ((k : ℝ) * r ^ (k - 1))) / (r ^ k) ^ 2) r := by
    intro r hr
    exact (hM r hr).div (hasDerivAt_pow k r) (pow_ne_zero _ (ne_of_gt hr))
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
  · intro r hr; exact (hderiv r hr).continuousAt.continuousWithinAt
  · rw [interior_Ioi]; intro r hr; exact (hderiv r hr).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro r hr
    have hr0 : (0 : ℝ) < r := hr
    rw [(hderiv r hr).deriv]
    apply div_nonneg _ (sq_nonneg _)
    have hi := hineq r hr
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul, mul_zero, sub_zero] at hi ⊢
      nlinarith
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel, pow_succ]
      have hpj : 0 ≤ r ^ j := pow_nonneg hr0.le j
      have : M' r * (r ^ j * r) - M r * (((j + 1 : ℕ) : ℝ) * r ^ j) =
          r ^ j * (r * M' r - ((j + 1 : ℕ) : ℝ) * M r) := by ring
      rw [this]
      exact mul_nonneg hpj (by linarith)

/-- **Density comparison.** A nondecreasing function on `(0, ∞)` has limit at `0⁺` at most
its limit at `+∞`. -/
theorem density_le_of_monotone {f : ℝ → ℝ} (hf : MonotoneOn f (Ioi 0)) {a b : ℝ}
    (h0 : Tendsto f (𝓝[>] 0) (𝓝 a)) (hinf : Tendsto f atTop (𝓝 b)) : a ≤ b := by
  have ha : a ≤ f 1 := by
    refine le_of_tendsto h0 ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
    exact hf hs.1 (show (0 : ℝ) < 1 by norm_num) hs.2.le
  have hb : f 1 ≤ b := by
    refine ge_of_tendsto hinf ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    exact hf (show (0 : ℝ) < 1 by norm_num) (show (0 : ℝ) < s by linarith) hs
  linarith

/-- `((R + s)/R)^k → 1` as `R → ∞`. -/
theorem tendsto_shift_ratio_pow (s : ℝ) (k : ℕ) :
    Tendsto (fun R : ℝ => ((R + s) / R) ^ k) atTop (𝓝 1) := by
  have h1 : Tendsto (fun R : ℝ => 1 + s * R⁻¹) atTop (𝓝 1) := by
    have := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul s
    simpa using this.const_add 1
  have h2 : Tendsto (fun R : ℝ => (R + s) / R) atTop (𝓝 1) := by
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    field_simp
  simpa using h2.pow k

/-- **Density at infinity of a cone, seen from a nearby point.** If
`c (R-1)^k ≤ M(R) ≤ c (R+1)^k` for `R ≥ 1` and `ω > 0`, then `M(R)/(ω R^k) → c/ω`. -/
theorem cone_density_at_infty {M : ℝ → ℝ} {c ω : ℝ} {k : ℕ} (hω : 0 < ω)
    (hlow : ∀ R, 1 ≤ R → c * (R - 1) ^ k ≤ M R)
    (hup : ∀ R, 1 ≤ R → M R ≤ c * (R + 1) ^ k) :
    Tendsto (fun R => M R / (ω * R ^ k)) atTop (𝓝 (c / ω)) := by
  have hL : Tendsto (fun R : ℝ => c / ω * ((R + -1) / R) ^ k) atTop (𝓝 (c / ω)) := by
    simpa using (tendsto_shift_ratio_pow (-1) k).const_mul (c / ω)
  have hU : Tendsto (fun R : ℝ => c / ω * ((R + 1) / R) ^ k) atTop (𝓝 (c / ω)) := by
    simpa using (tendsto_shift_ratio_pow 1 k).const_mul (c / ω)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hRk : 0 < ω * R ^ k := mul_pos hω (pow_pos (by linarith) k)
    rw [le_div_iff₀ hRk, div_pow, ← sub_eq_add_neg]
    have hR0 : R ^ k ≠ 0 := pow_ne_zero _ (by linarith)
    calc c / ω * ((R - 1) ^ k / R ^ k) * (ω * R ^ k) = c * (R - 1) ^ k := by
          field_simp
      _ ≤ M R := hlow R hR
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hRk : 0 < ω * R ^ k := mul_pos hω (pow_pos (by linarith) k)
    rw [div_le_iff₀ hRk, div_pow]
    have hR0 : R ^ k ≠ 0 := pow_ne_zero _ (by linarith)
    calc M R ≤ c * (R + 1) ^ k := hup R hR
      _ = c / ω * ((R + 1) ^ k / R ^ k) * (ω * R ^ k) := by field_simp

/-- Data of the stationary cone `CΣ ⊂ ℝⁿ⁺²` over a closed minimal `Σⁿ ⊂ Sⁿ⁺¹`, seen from a
point `p ∈ Σ`. Here `k = n + 1`, `M R = ‖CΣ‖(B_R(p))`, `areaSig = |Σ|`, `areaS = |Sⁿ|`, and
`ω = |Sⁿ| / k` is the volume of the unit `k`-ball. -/
structure StationaryConeData (n : ℕ) where
  areaSig : ℝ
  areaS : ℝ
  M : ℝ → ℝ
  M' : ℝ → ℝ
  areaS_pos : 0 < areaS
  areaSig_nonneg : 0 ≤ areaSig
  /-- `M` is differentiable on `(0, ∞)` (true for a.e. `r`; assumed everywhere here). -/
  hasDeriv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt M (M' r) r
  /-- First variation of a stationary varifold with the radial vector field. -/
  first_variation : ∀ r ∈ Ioi (0 : ℝ), ((n + 1 : ℕ) : ℝ) * M r ≤ r * M' r
  /-- Density one at the regular point `p`. -/
  density_p : Tendsto (fun r => M r / (areaS / (n + 1 : ℕ) * r ^ (n + 1))) (𝓝[>] 0) (𝓝 1)
  /-- `B_{R-1}(0) ⊂ B_R(p) ⊂ B_{R+1}(0)`, with cone mass `|Σ| ρ^{n+1}/(n+1)` in `B_ρ(0)`. -/
  sandwich_low : ∀ R, 1 ≤ R → areaSig / (n + 1 : ℕ) * (R - 1) ^ (n + 1) ≤ M R
  sandwich_up : ∀ R, 1 ≤ R → M R ≤ areaSig / (n + 1 : ℕ) * (R + 1) ^ (n + 1)

/-- **`|Sⁿ| ≤ |Σ|`** for a closed minimal hypersurface of `Sⁿ⁺¹`, from the monotonicity
formula for its cone. -/
theorem area_ge_sphere {n : ℕ} (C : StationaryConeData n) : C.areaS ≤ C.areaSig := by
  have hk : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hω : 0 < C.areaS / (n + 1 : ℕ) := div_pos C.areaS_pos hk
  have hmono := monotoneOn_mass_ratio C.hasDeriv C.first_variation
  have hmono' : MonotoneOn (fun r => C.M r / (C.areaS / (n + 1 : ℕ) * r ^ (n + 1)))
      (Ioi 0) := by
    intro a ha b hb hab
    have := hmono ha hb hab
    simp only at this ⊢
    have e : ∀ r : ℝ, C.M r / (C.areaS / (n + 1 : ℕ) * r ^ (n + 1)) =
        C.M r / r ^ (n + 1) / (C.areaS / (n + 1 : ℕ)) := fun r => by ring
    rw [e a, e b]
    exact div_le_div_of_nonneg_right this hω.le
  have hinf := cone_density_at_infty hω C.sandwich_low C.sandwich_up
  have h := density_le_of_monotone hmono' C.density_p hinf
  rw [le_div_iff₀ hω, one_mul, div_le_div_iff_of_pos_right hk] at h
  exact h

/-- In `S³` (`n = 2`), `|S²| = 4π`, so `|Σ| ≥ 4π`. -/
theorem area_ge_four_pi (C : StationaryConeData 2) (hS : C.areaS = 4 * Real.pi) :
    4 * Real.pi ≤ C.areaSig := hS ▸ area_ge_sphere C

end YauFirstEigenvalue.GMT
