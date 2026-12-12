module

public import Mathlib.Tactic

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
    simp [δ, mul_ite]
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

end YauFirstEigenvalue.Submanifold
