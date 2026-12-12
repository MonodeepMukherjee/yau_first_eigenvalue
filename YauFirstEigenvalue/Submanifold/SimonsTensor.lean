/-
Copyright (c) 2026 Monodeep Mukherjee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.SplitIfs

/-!
# Simons' identity from the Gauss, Codazzi and Ricci equations

For a hypersurface `Σⁿ` of the unit sphere `Sⁿ⁺¹` with second fundamental form `A = (hᵢⱼ)` in an
orthonormal frame, the Gauss equation gives the curvature tensor
`Rᵢⱼₖₗ = δᵢₖδⱼₗ - δᵢₗδⱼₖ + hᵢₖhⱼₗ - hᵢₗhⱼₖ` (`gaussR`).

* `simons_curvature_term` (finite tensor algebra, no hypotheses beyond `hᵢⱼ = hⱼᵢ`):
  `∑ hᵢⱼ (hᵢₘ Rₘₖⱼₖ + hₘₖ Rₘᵢⱼₖ) = n|A|² - H² + H tr A³ - |A|⁴`.
* `SimonsJet.simons_identity`: from Codazzi, the Ricci commutation identity and `H = 0`,
  `Δ|A|² = 2|∇A|² + 2(n - |A|²)|A|²`.

The jet of `A` at a point is data (`SimonsJet`); the structure equations are its fields. That a
smooth hypersurface produces such jets is not formalized.
-/

@[expose] public section

namespace YauFirstEigenvalue.Submanifold

open Finset

variable {n : ℕ}

/-- Kronecker delta. -/
def δ (i j : Fin n) : ℝ := if i = j then 1 else 0

/-- Gauss equation for a hypersurface of the unit sphere. -/
def gaussR (h : Fin n → Fin n → ℝ) (i j k l : Fin n) : ℝ :=
  δ i k * δ j l - δ i l * δ j k + h i k * h j l - h i l * h j k

def trace (h : Fin n → Fin n → ℝ) : ℝ := ∑ i, h i i
def normSq (h : Fin n → Fin n → ℝ) : ℝ := ∑ i, ∑ j, h i j * h i j
def msq (h : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ := ∑ k, h i k * h k j
def tr3 (h : Fin n → Fin n → ℝ) : ℝ := ∑ i, ∑ j, ∑ m, h i j * h i m * h m j
def tr4 (h : Fin n → Fin n → ℝ) : ℝ := ∑ i, ∑ j, ∑ m, ∑ k, h i j * h i m * (h m k * h k j)

theorem ricci_contraction (h : Fin n → Fin n → ℝ) (m j : Fin n) :
    ∑ k, gaussR h m k j k = ((n : ℝ) - 1) * δ m j + trace h * h m j - msq h m j := by
  simp only [gaussR, trace, msq, sum_add_distrib, sum_sub_distrib]
  simp [δ, Finset.sum_ite_eq', ← Finset.mul_sum]
  split_ifs <;> ring

theorem T1_eq (h : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ m, h i j * (h i m * gaussR h m k j k) =
      ((n : ℝ) - 1) * normSq h + trace h * tr3 h - tr4 h := by
  have step : ∀ i j, ∑ k, ∑ m, h i j * (h i m * gaussR h m k j k) =
      ∑ m, h i j * h i m * (((n : ℝ) - 1) * δ m j + trace h * h m j - msq h m j) := by
    intro i j
    rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    rw [← ricci_contraction, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    ring
  simp only [step, normSq, tr3, tr4, msq, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib,
    mul_sum]
  congr 1
  · congr 1
    · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      simp [δ, mul_ite]; ring
    · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun m _ => ?_
      ring

theorem T2_eq (h : Fin n → Fin n → ℝ) (hs : ∀ i j, h i j = h j i) :
    ∑ i, ∑ j, ∑ k, ∑ m, h i j * (h m k * gaussR h m i j k) =
      normSq h - trace h ^ 2 + tr4 h - normSq h ^ 2 := by
  simp only [gaussR, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  have a : ∑ i, ∑ j, ∑ k, ∑ m, h i j * (h m k * (δ m j * δ i k)) = normSq h := by
    unfold normSq
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp [δ, mul_ite, hs j i]
  have b : ∑ i, ∑ j, ∑ k, ∑ m, h i j * (h m k * (δ m k * δ i j)) = trace h ^ 2 := by
    unfold trace
    simp only [δ, mul_ite, mul_one, mul_zero, sum_ite_irrel, sum_ite_eq', mem_univ, ↓reduceIte,
      sum_const_zero, sum_ite_eq]
    rw [pow_two, Finset.sum_mul_sum]
  have c : ∑ i, ∑ j, ∑ k, ∑ m, h i j * (h m k * (h m j * h i k)) = tr4 h := by
    unfold tr4
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    refine sum_congr rfl fun k _ => sum_congr rfl fun m _ => ?_
    rw [hs m k]; ring
  have d : ∑ i, ∑ j, ∑ k, ∑ m, h i j * (h m k * (h m k * h i j)) = normSq h ^ 2 := by
    unfold normSq
    rw [pow_two, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum, sum_comm]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    ring
  rw [a, b, c, d]

/-- **Simons curvature term.** For a symmetric `h` (second fundamental form in an orthonormal
frame) and the Gauss curvature tensor of a hypersurface in the unit sphere,
`∑ hᵢⱼ (hᵢₘ Rₘₖⱼₖ + hₘₖ Rₘᵢⱼₖ) = n|A|² - H² + H tr A³ - |A|⁴`. -/
theorem simons_curvature_term (h : Fin n → Fin n → ℝ) (hs : ∀ i j, h i j = h j i) :
    ∑ i, ∑ j, ∑ k, ∑ m, h i j * (h i m * gaussR h m k j k + h m k * gaussR h m i j k) =
      (n : ℝ) * normSq h - trace h ^ 2 + trace h * tr3 h - normSq h ^ 2 := by
  simp only [mul_add, sum_add_distrib]
  rw [T1_eq, T2_eq h hs]
  ring

/-! ### The pointwise Simons identity -/

/-- Second-order jet of the second fundamental form at a point, in an orthonormal frame that is
geodesic at the point, with the structure equations of a hypersurface in the unit sphere:
Codazzi (first and differentiated) and the Ricci commutation identity with the Gauss curvature
tensor (conventions of Chern–do Carmo–Kobayashi, 1970). -/
structure SimonsJet (n : ℕ) where
  /-- `hᵢⱼ`. -/
  h : Fin n → Fin n → ℝ
  /-- `hᵢⱼ,ₖ`. -/
  h1 : Fin n → Fin n → Fin n → ℝ
  /-- `hᵢⱼ,ₖₗ`. -/
  h2 : Fin n → Fin n → Fin n → Fin n → ℝ
  h_symm : ∀ i j, h i j = h j i
  /-- Codazzi: `hᵢⱼ,ₖ = hᵢₖ,ⱼ`. -/
  codazzi : ∀ i j k, h1 i j k = h1 i k j
  /-- Differentiated Codazzi: `hᵢⱼ,ₖₗ = hᵢₖ,ⱼₗ`. -/
  codazzi2 : ∀ i j k l, h2 i j k l = h2 i k j l
  h2_symm : ∀ i j k l, h2 i j k l = h2 j i k l
  /-- Ricci identity: `hᵢⱼ,ₖₗ - hᵢⱼ,ₗₖ = ∑ₘ hᵢₘ Rₘⱼₖₗ + ∑ₘ hₘⱼ Rₘᵢₖₗ`, where `R` is given by
  the Gauss equation (`gaussR`). -/
  ricci : ∀ i j k l, h2 i j k l - h2 i j l k =
    ∑ m, h i m * gaussR h m j k l + ∑ m, h m j * gaussR h m i k l

namespace SimonsJet

variable (J : SimonsJet n)

/-- `|∇A|² = ∑ hᵢⱼ,ₖ²`. -/
def gradASq : ℝ := ∑ i, ∑ j, ∑ k, J.h1 i j k ^ 2

/-- `∇²H(eᵢ, eⱼ) = ∑ₖ hₖₖ,ᵢⱼ`. -/
def hessH (i j : Fin n) : ℝ := ∑ k, J.h2 k k i j

/-- `Δ|A|² = 2|∇A|² + 2⟨A, ΔA⟩` (second-order product rule at the centre of a geodesic frame). -/
def lapNormSq : ℝ := 2 * J.gradASq + 2 * ∑ i, ∑ j, J.h i j * ∑ k, J.h2 i j k k

/-- **Simons' commutation formula**: `Δhᵢⱼ = (∇²H)ᵢⱼ + ∑ₖₘ (hᵢₘ Rₘₖⱼₖ + hₘₖ Rₘᵢⱼₖ)`,
derived from Codazzi and the Ricci identity. -/
theorem lap_h (i j : Fin n) :
    ∑ k, J.h2 i j k k = J.hessH i j +
      ∑ k, ∑ m, (J.h i m * gaussR J.h m k j k + J.h m k * gaussR J.h m i j k) := by
  unfold hessH
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  have e1 : J.h2 i j k k = J.h2 i k j k := J.codazzi2 i j k k
  have e2 : J.h2 i k k j = J.h2 k k i j := by rw [J.h2_symm i k k j, J.codazzi2 k i k j]
  have e3 := J.ricci i k j k
  rw [sum_add_distrib, e1]
  linarith

/-- **Pointwise Simons identity** for a minimal hypersurface of `Sⁿ⁺¹`:
`Δ|A|² = 2|∇A|² + 2(n - |A|²)|A|²`. The inputs are Gauss, Codazzi and Ricci (fields of
`SimonsJet`), `H = 0` and `∇²H = 0`. -/
theorem simons_identity (hmin : trace J.h = 0) (hHess : ∀ i j, J.hessH i j = 0) :
    J.lapNormSq = 2 * J.gradASq + 2 * ((n : ℝ) - normSq J.h) * normSq J.h := by
  have key : ∑ i, ∑ j, J.h i j * ∑ k, J.h2 i j k k =
      ∑ i, ∑ j, ∑ k, ∑ m, J.h i j *
        (J.h i m * gaussR J.h m k j k + J.h m k * gaussR J.h m i j k) := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [J.lap_h, hHess, zero_add, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]
  unfold lapNormSq
  rw [key, simons_curvature_term J.h J.h_symm, hmin]
  ring

end SimonsJet

end YauFirstEigenvalue.Submanifold
