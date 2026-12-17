module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

public section

namespace YauFirstEigenvalue.Conformal

structure ConformalVolumeData where
  dim : ℕ
  lambda1 : ℝ
  area : ℝ
  conformal_vol : ℝ
  mobius_deficit : ℝ
  h_area_pos : (0 : ℝ) < area
  h_dim_pos : (0 : ℝ) < (dim : ℝ)
  upper_coord : lambda1 ≤ (dim : ℝ)
  li_yau_upper : lambda1 * area ≤ (dim : ℝ) * conformal_vol
  min_conformal_vol : area ≤ conformal_vol
  mobius_lower : (dim : ℝ) - mobius_deficit ≤ lambda1

theorem li_yau_saturation_eq_dim (C : ConformalVolumeData)
    (h_sat : (C.dim : ℝ) * C.conformal_vol ≤ C.lambda1 * C.area) :
    C.lambda1 = (C.dim : ℝ) := by
  have h1 : (C.dim : ℝ) * C.area ≤ (C.dim : ℝ) * C.conformal_vol :=
    mul_le_mul_of_nonneg_left C.min_conformal_vol (le_of_lt C.h_dim_pos)
  have h2 : (C.dim : ℝ) * C.area ≤ C.lambda1 * C.area := le_trans h1 h_sat
  have h3 : (C.dim : ℝ) ≤ C.lambda1 := (mul_le_mul_iff_of_pos_right C.h_area_pos).mp h2
  exact le_antisymm C.upper_coord h3

theorem conformal_mobius_closes_yau (C : ConformalVolumeData)
    (h_bal : C.mobius_deficit = 0) :
    C.lambda1 = (C.dim : ℝ) := by
  linarith [C.upper_coord, C.mobius_lower]

end YauFirstEigenvalue.Conformal

end
