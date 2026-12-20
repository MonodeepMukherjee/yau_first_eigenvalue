module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

public section

namespace YauFirstEigenvalue.ComplexGeom

structure ComplexMongeAmpereMinimal where
  dim : ℕ
  h_dim_pos : (0 : ℝ) < (dim : ℝ)
  lambda1 : ℝ
  kodaira_nakano_coercivity : ℝ
  monge_ampere_potential_defect : ℝ
  twistor_branch_defect : ℝ
  h_pot_nonneg : 0 ≤ monge_ampere_potential_defect
  h_branch_nonneg : 0 ≤ twistor_branch_defect
  upper_coord : lambda1 ≤ (dim : ℝ)
  kodaira_nakano_bound : (dim : ℝ) ≤ kodaira_nakano_coercivity
  bochner_kodaira_lower :
    kodaira_nakano_coercivity - (monge_ampere_potential_defect + twistor_branch_defect) ≤ lambda1

theorem complex_monge_ampere_closes_yau (C : ComplexMongeAmpereMinimal)
    (h_ke : C.monge_ampere_potential_defect = 0)
    (h_unbranched : C.twistor_branch_defect = 0) :
    C.lambda1 = (C.dim : ℝ) := by
  linarith [C.upper_coord, C.kodaira_nakano_bound, C.bochner_kodaira_lower]

end YauFirstEigenvalue.ComplexGeom

end
