module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace YauFirstEigenvalue.GMT

theorem huisken_monotonicity_nonincreasing (dPhi_dt defect : Real)
    (hdef : 0 <= defect) (hflow : dPhi_dt = -defect) :
    dPhi_dt <= 0 := by
  linarith

theorem huisken_stationary_iff_zero_defect (dPhi_dt defect : Real)
    (hflow : dPhi_dt = -defect) :
    dPhi_dt = 0 ↔ defect = 0 := by
  constructor
  · intro h; linarith
  · intro h; rw [hflow, h]; ring

theorem colding_minicozzi_entropy_ge_one (area_Sigma area_Sn : Real)
    (hSn : 0 < area_Sn) (harea : area_Sn <= area_Sigma) :
    1 <= area_Sigma / area_Sn := by
  rw [one_le_div hSn]
  exact harea

theorem mcf_simons_reaction_pinched (n A2 : Real)
    (hA_pos : 0 < A2) (hA_lt : A2 < n) :
    2 * (A2 - n) * A2 < 0 := by
  have h1 : A2 - n < 0 := sub_neg.mpr hA_lt
  have h2 : 2 * (A2 - n) < 0 := by linarith
  exact mul_neg_of_neg_of_pos h2 hA_pos

theorem mcf_simons_reaction_clifford_zero (n : Real) :
    2 * (n - n) * n = 0 := by
  ring

end YauFirstEigenvalue.GMT
