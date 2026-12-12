/-
Copyright (c) 2026 Monodeep Mukherjee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Yang–Yau (1980): algebraic core of the gap bound and the area corollary

P. C. Yang, S.-T. Yau, *Eigenvalues of the Laplacian of compact Riemann surfaces and minimal
submanifolds*, Ann. SNS Pisa (4) 7 (1980) 55–63.

* Theorem 1: `λ₁ · A ≤ 8π (g + 1)` for any metric on an orientable surface of genus `g`.
* Theorem 2: for a minimal `Mᵐ ⊂ Sᴺ`, with `Λₖ = λ₁ + ⋯ + λₖ`,
  `λₖ₊₁ - λₖ ≤ m + (√(Λₖ² + 2m²Λₖ(k+1)) + Λₖ) / (m(k+1))`.

The proof of Theorem 2 reduces to `λₖ₊₁ - λₖ - m ≤ min (2Λ/(mA)) (mA/((k+1) - A))` for an
unknown `A ∈ (0, k+1)`; `min_le_yangYau` is that final optimisation, fully proved.

The area corollary `area_le_of_lambda_ge` combines Theorem 1 (as hypothesis) with a lower bound
`c ≤ λ₁`. For a minimal surface in `S³`, Yau's conjecture (`c = 2`) forces `A ≤ 4π(g+1)`, and
Choi–Wang (`c = 1`) gives `A ≤ 8π(g+1)` unconditionally.
-/

@[expose] public section

namespace YauFirstEigenvalue.Inequalities.YangYau

/-- The Yang–Yau common value `(√(Λ² + 2m²ΛK) + Λ)/(mK)`, with `K = k + 1`. -/
noncomputable def gapValue (m K Λ : ℝ) : ℝ :=
  (Real.sqrt (Λ ^ 2 + 2 * m ^ 2 * Λ * K) + Λ) / (m * K)

/-- `c = gapValue` is the positive root of `mK c² - 2Λc - 2Λm = 0`. -/
lemma gapValue_quadratic {m K Λ : ℝ} (hm : 0 < m) (hK : 0 < K) (hΛ : 0 ≤ Λ) :
    m * K * gapValue m K Λ ^ 2 = 2 * Λ * gapValue m K Λ + 2 * Λ * m := by
  have hs := Real.sq_sqrt (show 0 ≤ Λ ^ 2 + 2 * m ^ 2 * Λ * K by positivity)
  have hmK : m * K ≠ 0 := by positivity
  unfold gapValue
  generalize Real.sqrt (Λ ^ 2 + 2 * m ^ 2 * Λ * K) = s at hs ⊢
  field_simp
  nlinarith [hs]

lemma gapValue_pos {m K Λ : ℝ} (hm : 0 < m) (hK : 0 < K) (hΛ : 0 < Λ) :
    0 < gapValue m K Λ := by
  unfold gapValue; positivity

/-- Final step of Yang–Yau Theorem 2: for every `A ∈ (0, K)` the minimum of the decreasing
bound `2Λ/(mA)` and the increasing bound `mA/(K - A)` is at most their crossing value. -/
theorem min_le_yangYau {m K Λ A : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) (hA : 0 < A) (hAK : A < K) :
    min (2 * Λ / (m * A)) (m * A / (K - A)) ≤ gapValue m K Λ := by
  have hK : 0 < K := hA.trans hAK
  set c := gapValue m K Λ with hc
  have hc0 : 0 < c := gapValue_pos hm hK hΛ
  have hq := gapValue_quadratic hm hK hΛ.le
  rw [← hc] at hq
  have hKA : 0 < K - A := by linarith
  by_cases h : m * A ≤ c * (K - A)
  · exact (min_le_right _ _).trans ((div_le_iff₀ hKA).2 h)
  · push Not at h
    refine (min_le_left _ _).trans ((div_le_iff₀ (by positivity)).2 ?_)
    -- `A (m + c) > cK` and `mK c² = 2Λ(c + m)`
    nlinarith [mul_pos hc0 hm, mul_pos hc0 hΛ]

/-- Yang–Yau Theorem 2 in packaged form: from the two estimates of the proof
(with `A ∈ (0, K)`) one gets `λₖ₊₁ - λₖ ≤ m + gapValue`. -/
theorem gap_le {m K Λ A lk lk1 : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) (hA : 0 < A) (hAK : A < K)
    (h₁ : lk1 - lk - m ≤ 2 * Λ / (m * A)) (h₂ : lk1 - lk - m ≤ m * A / (K - A)) :
    lk1 - lk ≤ m + gapValue m K Λ := by
  have := (le_min h₁ h₂).trans (min_le_yangYau hm hΛ hA hAK)
  linarith

/-- Area corollary of Yang–Yau Theorem 1: `λ₁ A ≤ 8π(g+1)` and `c ≤ λ₁` give
`A ≤ 8π(g+1)/c`. -/
theorem area_le_of_lambda_ge {lam A c g : ℝ} (hc : 0 < c) (hA : 0 ≤ A) (hcl : c ≤ lam)
    (hYY : lam * A ≤ 8 * Real.pi * (g + 1)) : A ≤ 8 * Real.pi * (g + 1) / c := by
  rw [le_div_iff₀ hc]
  nlinarith

/-- Yau's conjecture `λ₁ = 2` for embedded minimal `Σ ⊂ S³` forces `|Σ| ≤ 4π(g+1)`. -/
theorem area_le_of_yau {A g : ℝ} (hYY : 2 * A ≤ 8 * Real.pi * (g + 1)) :
    A ≤ 4 * Real.pi * (g + 1) := by
  linarith

/-- For a minimal surface (`m = 2`) in `S³`, the four coordinates give `λ₁ = ⋯ = λ₄ = 2`, so
`Λ₄ = 8`, `K = 5`, and Yang–Yau bounds `λ₅ ≤ 2 + 2 + gapValue 2 5 8` (`gapValue = (8 + 8√6)/10`). -/
lemma gapValue_coord_S3 : gapValue 2 5 8 = (8 + 8 * Real.sqrt 6) / 10 := by
  unfold gapValue
  have : (8 : ℝ) ^ 2 + 2 * 2 ^ 2 * 8 * 5 = 8 ^ 2 * 6 := by norm_num
  rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  ring

end YauFirstEigenvalue.Inequalities.YangYau
