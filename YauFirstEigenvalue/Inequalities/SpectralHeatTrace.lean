/-
Copyright (c) 2026 Monodeep Mukherjee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Heat trace, Minakshisundaram–Pleijel coefficients and the Cheng–Yang step

* `heatSum λ t = 1 + ∑ₖ exp(-λₖ t)` is a finite partial heat trace. If an `(n+2)`-dimensional
  coordinate eigenspace sits at `λ = n` and a further mode `λ₁` is distinct from it, then
  `Z ≥ 1 + e^{-λ₁ t} + (n+2) e^{-n t}`, strictly above the equatorial model when `λ₁ < n`
  (`heatSum_ge_coord`, `heatSum_strict_excess`, `le_lambda_of_heatSum_le`).
* `mpA1 n area totalA2 = (n(n-1)·area - ∫|A|²)/6` is the Minakshisundaram–Pleijel `a₁` of a
  minimal `Σⁿ ⊂ Sⁿ⁺¹` (Gauss: `R = n(n-1) - |A|²`); `a₁ ≤ n(n-1)·area/6` with equality iff
  `|A|² ≡ 0`, and `a₁ = n(n-2)·area/6` on Clifford-type `|A|² ≡ n`.
* `cheng_yang_step`: the Cheng–Yang quadratic inequality forces
  `λₘ₊₁ ≤ (1 + 4/n) (λ₁ + ⋯ + λₘ)/m`.
-/

@[expose] public section

namespace YauFirstEigenvalue.Inequalities.HeatTrace

open Finset

/-- Finite partial heat trace `Z_M(t) = 1 + ∑ₖ exp(-λₖ t)` (the `1` is the constant mode). -/
noncomputable def heatSum {M : ℕ} (lam : Fin M → ℝ) (t : ℝ) : ℝ :=
  1 + ∑ k, Real.exp (-lam k * t)

/-- **Heat-trace multiplicity bound.** A mode `i₀` together with an injective `(n+2)`-frame
`c` of coordinate modes at `λ = n`, none equal to `i₀`, gives
`Z_M(t) ≥ 1 + e^{-λ_{i₀} t} + (n+2) e^{-n t}`. -/
theorem heatSum_ge_coord {M n : ℕ} (lam : Fin M → ℝ) (t : ℝ) (i₀ : Fin M)
    (c : Fin (n + 2) → Fin M) (hc : Function.Injective c) (hcoord : ∀ j, lam (c j) = n)
    (horth : ∀ j, c j ≠ i₀) :
    1 + Real.exp (-lam i₀ * t) + (n + 2) * Real.exp (-n * t) ≤ heatSum lam t := by
  have hnot : i₀ ∉ univ.image c := by
    simp only [mem_image, mem_univ, true_and, not_exists]; exact horth
  have hsub := sum_le_sum_of_subset_of_nonneg (f := fun k => Real.exp (-lam k * t))
    (subset_univ (insert i₀ (univ.image c))) (fun _ _ _ => (Real.exp_pos _).le)
  rw [sum_insert hnot, sum_image (fun a _ b _ h => hc h)] at hsub
  simp only [hcoord, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsub
  unfold heatSum
  push_cast at hsub
  linarith

/-- **Strict heat-trace excess.** If `λ_{i₀} < n` and `t > 0`, the partial heat trace strictly
exceeds the equatorial model `1 + (n+3) e^{-n t}`. -/
theorem heatSum_strict_excess {M n : ℕ} (lam : Fin M → ℝ) {t : ℝ} (ht : 0 < t) (i₀ : Fin M)
    (c : Fin (n + 2) → Fin M) (hc : Function.Injective c) (hcoord : ∀ j, lam (c j) = n)
    (horth : ∀ j, c j ≠ i₀) (hlt : lam i₀ < n) :
    1 + (n + 3) * Real.exp (-n * t) < heatSum lam t := by
  have h := heatSum_ge_coord lam t i₀ c hc hcoord horth
  have : Real.exp (-n * t) < Real.exp (-lam i₀ * t) :=
    Real.exp_lt_exp.2 (by nlinarith)
  linarith

/-- **Heat-trace gap criterion.** If the partial heat trace does not exceed the equatorial model
at some `t > 0`, then `n ≤ λ_{i₀}`. -/
theorem le_lambda_of_heatSum_le {M n : ℕ} (lam : Fin M → ℝ) {t : ℝ} (ht : 0 < t) (i₀ : Fin M)
    (c : Fin (n + 2) → Fin M) (hc : Function.Injective c) (hcoord : ∀ j, lam (c j) = n)
    (horth : ∀ j, c j ≠ i₀) (hZ : heatSum lam t ≤ 1 + (n + 3) * Real.exp (-n * t)) :
    (n : ℝ) ≤ lam i₀ := by
  by_contra h
  push Not at h
  exact (heatSum_strict_excess lam ht i₀ c hc hcoord horth h).not_ge hZ

/-- Gauss equation for a minimal `Σⁿ ⊂ Sⁿ⁺¹`: scalar curvature `R = n(n-1) - |A|²`. -/
def scalarCurv (n normA2 : ℝ) : ℝ := n * (n - 1) - normA2

/-- Minakshisundaram–Pleijel `a₀ = area`. -/
def mpA0 (area : ℝ) : ℝ := area

/-- Minakshisundaram–Pleijel `a₁ = (1/6) ∫ R = (1/6)(n(n-1)·area - ∫|A|²)`. -/
noncomputable def mpA1 (n area totalA2 : ℝ) : ℝ := (1 / 6) * (n * (n - 1) * area - totalA2)

/-- `a₁ ≤ n(n-1)·area/6`, since `∫|A|² ≥ 0`. -/
theorem mpA1_le {n area totalA2 : ℝ} (h : 0 ≤ totalA2) :
    mpA1 n area totalA2 ≤ (1 / 6) * n * (n - 1) * area := by
  unfold mpA1; linarith

/-- For constant `|A|² = s` on positive area, `a₁ = (1/6) R · area` and equality in `mpA1_le`
holds iff `s = 0` (totally geodesic equator). -/
theorem mpA1_eq_iff {n area s : ℝ} (harea : 0 < area) :
    mpA1 n area (s * area) = (1 / 6) * scalarCurv n s * mpA0 area ∧
      (mpA1 n area (s * area) = (1 / 6) * n * (n - 1) * area ↔ s = 0) := by
  unfold mpA1 scalarCurv mpA0
  refine ⟨by ring, ⟨fun h => ?_, fun h => by subst h; ring⟩⟩
  have : s * area = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_right harea.ne'

/-- Clifford-type value: `|A|² ≡ n` gives `a₁ = n(n-2)·area/6`. -/
theorem mpA1_clifford (n area : ℝ) : mpA1 n area (n * area) = (1 / 6) * n * (n - 2) * area := by
  unfold mpA1; ring

/-- **Cheng–Yang step.** If `∑ₖ (λ - λₖ)² ≤ (4/n) ∑ₖ λₖ (λ - λₖ)` over `m ≥ 1` eigenvalues and
`λ ≥ 0`, then `λ ≤ (1 + 4/n)(λ₁ + ⋯ + λₘ)/m`. -/
theorem cheng_yang_step {m : ℕ} (hm : 0 < m) {n : ℝ} (hn : 0 < n) (l : Fin m → ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam)
    (hCY : ∑ k, (lam - l k) ^ 2 ≤ 4 / n * ∑ k, l k * (lam - l k)) :
    lam ≤ (1 + 4 / n) * (∑ k, l k) / m := by
  set c := 4 / n with hc_def
  have hc : 0 ≤ c := by positivity
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set D := ∑ k, (lam - l k) with hD
  set Q := ∑ k, (lam - l k) ^ 2 with hQ
  have h1 : ∑ k, l k * (lam - l k) = lam * D - Q := by
    rw [hD, hQ, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by ring
  have h2 : ∑ k, l k = m * lam - D := by
    rw [hD, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hCS : D ^ 2 ≤ m * Q := by
    have := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun k => lam - l k)
    rwa [card_univ, Fintype.card_fin] at this
  rw [h1] at hCY
  -- `(1 + c) D ≤ c m λ`
  have key : (1 + c) * D ≤ c * m * lam := by
    by_cases hDpos : 0 < D
    · have : (1 + c) * D * D ≤ c * m * lam * D := by nlinarith
      exact le_of_mul_le_mul_right this hDpos
    · push Not at hDpos
      have : 0 ≤ c * m * lam := by positivity
      nlinarith
  rw [h2, le_div_iff₀ hmR]
  nlinarith

end YauFirstEigenvalue.Inequalities.HeatTrace
