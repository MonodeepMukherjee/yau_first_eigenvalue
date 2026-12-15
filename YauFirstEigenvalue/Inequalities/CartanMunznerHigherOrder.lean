module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace YauFirstEigenvalue.Inequalities

theorem cm_g4_dimension_curvature (m1 m2 : Real) :
    let n := 2 * (m1 + m2)
    (4 - 1) * n = 6 * (m1 + m2) := by
  intro n
  dsimp [n]
  ring

theorem cm_g4_minimal_level (m1 m2 : Real) (hsum : m1 + m2 ≠ 0) :
    let t := (m2 - m1) / (m1 + m2)
    (m1 + m2) * t + (m1 - m2) = 0 := by
  intro t
  dsimp [t]
  rw [mul_div_cancel₀ _ hsum]
  ring

theorem cm_g6_triple_cot_rational (c : Real) (hd : 3 * c ^ 2 - 1 ≠ 0) :
    ((c ^ 3 - 3 * c) / (3 * c ^ 2 - 1)) * (3 * c ^ 2 - 1) = c ^ 3 - 3 * c := by
  exact div_mul_cancel₀ _ hd

theorem cm_g6_sextuple_cot_identity (c : Real)
    (hd1 : 3 * c ^ 2 - 1 ≠ 0)
    (hd2 : c ^ 3 - 3 * c ≠ 0)
    (hd3 : 6 * c ^ 5 - 20 * c ^ 3 + 6 * c ≠ 0) :
    let cot3 := (c ^ 3 - 3 * c) / (3 * c ^ 2 - 1)
    (cot3 ^ 2 - 1) / (2 * cot3) =
      (c ^ 6 - 15 * c ^ 4 + 15 * c ^ 2 - 1) / (6 * c ^ 5 - 20 * c ^ 3 + 6 * c) := by
  intro cot3
  dsimp [cot3]
  have h2 : 2 * ((c ^ 3 - 3 * c) / (3 * c ^ 2 - 1)) ≠ 0 :=
    mul_ne_zero two_ne_zero (div_ne_zero hd2 hd1)
  rw [div_eq_div_iff h2 hd3]
  have h1 : (((c ^ 3 - 3 * c) / (3 * c ^ 2 - 1)) ^ 2 - 1) * (3 * c ^ 2 - 1) ^ 2 =
      (c ^ 3 - 3 * c) ^ 2 - (3 * c ^ 2 - 1) ^ 2 := by
    rw [div_pow, sub_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hd1), one_mul]
  have h3 : (2 * ((c ^ 3 - 3 * c) / (3 * c ^ 2 - 1))) * (3 * c ^ 2 - 1) ^ 2 =
      2 * (c ^ 3 - 3 * c) * (3 * c ^ 2 - 1) := by
    calc
      (2 * ((c ^ 3 - 3 * c) / (3 * c ^ 2 - 1))) * (3 * c ^ 2 - 1) ^ 2
        = 2 * (((c ^ 3 - 3 * c) / (3 * c ^ 2 - 1)) * (3 * c ^ 2 - 1)) * (3 * c ^ 2 - 1) := by ring
      _ = 2 * (c ^ 3 - 3 * c) * (3 * c ^ 2 - 1) := by rw [div_mul_cancel₀ _ hd1]
  apply mul_right_cancel₀ (pow_ne_zero 2 hd1)
  calc
    (((c ^ 3 - 3 * c) / (3 * c ^ 2 - 1)) ^ 2 - 1) * (6 * c ^ 5 - 20 * c ^ 3 + 6 * c) *
        (3 * c ^ 2 - 1) ^ 2
      = ((((c ^ 3 - 3 * c) / (3 * c ^ 2 - 1)) ^ 2 - 1) * (3 * c ^ 2 - 1) ^ 2) *
          (6 * c ^ 5 - 20 * c ^ 3 + 6 * c) := by ring
    _ = ((c ^ 3 - 3 * c) ^ 2 - (3 * c ^ 2 - 1) ^ 2) *
          (6 * c ^ 5 - 20 * c ^ 3 + 6 * c) := by rw [h1]
    _ = (c ^ 6 - 15 * c ^ 4 + 15 * c ^ 2 - 1) *
          (2 * (c ^ 3 - 3 * c) * (3 * c ^ 2 - 1)) := by ring
    _ = (c ^ 6 - 15 * c ^ 4 + 15 * c ^ 2 - 1) *
          ((2 * ((c ^ 3 - 3 * c) / (3 * c ^ 2 - 1))) * (3 * c ^ 2 - 1) ^ 2) := by rw [h3]
    _ = (c ^ 6 - 15 * c ^ 4 + 15 * c ^ 2 - 1) *
          (2 * ((c ^ 3 - 3 * c) / (3 * c ^ 2 - 1))) * (3 * c ^ 2 - 1) ^ 2 := by ring

theorem cm_g6_minimal_curvature (m : Real) :
    let n := 6 * m
    (6 - 1) * n = 30 * m := by
  intro n
  dsimp [n]
  ring

end YauFirstEigenvalue.Inequalities
