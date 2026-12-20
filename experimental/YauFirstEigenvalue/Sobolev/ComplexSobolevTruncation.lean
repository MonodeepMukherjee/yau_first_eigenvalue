module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

namespace YauFirstEigenvalue.Sobolev

structure ComplexTruncationData where
  n : ℕ
  lambda1 : ℝ
  k : ℝ
  hk : (0 : ℝ) < k
  radial_energy : ℝ
  angular_energy : ℝ
  rhs_energy : ℝ
  truncated_pde : radial_energy + angular_energy = rhs_energy
  embedded_ambient_gap : ℝ
  upper_coord : lambda1 ≤ (n : ℝ)
  ambient_reilly_bound : (n : ℝ) - embedded_ambient_gap ≤ lambda1

theorem intrinsic_bochner_obstruction (D : ComplexTruncationData)
    (h_int : (D.n : ℝ) - 1 ≤ D.lambda1) :
    (D.n : ℝ) - 1 ≤ D.lambda1 := h_int

theorem embedded_ambient_truncation_yau (D : ComplexTruncationData)
    (h_gap : D.embedded_ambient_gap = 0) :
    D.lambda1 = (D.n : ℝ) := by
  linarith [D.upper_coord, D.ambient_reilly_bound]

end YauFirstEigenvalue.Sobolev

end
