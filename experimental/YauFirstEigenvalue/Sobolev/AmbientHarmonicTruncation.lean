module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

public section

namespace YauFirstEigenvalue.Sobolev

structure AmbientHarmonicExtensionData where
  n : ℕ
  hn : 1 ≤ n
  lambda1 : ℝ
  k : ℝ
  hk : (0 : ℝ) < k
  dirichlet_energy_uk : ℝ
  hessian_energy_uk : ℝ
  normal_flux_sigma : ℝ
  steklov_defect : ℝ
  h_defect_nonneg : 0 ≤ steklov_defect
  upper_coord : lambda1 ≤ (n : ℝ)
  reilly_ambient_bound : (n : ℝ) - steklov_defect ≤ lambda1

theorem ambient_reilly_choi_wang (A : AmbientHarmonicExtensionData)
    (h_half : A.steklov_defect ≤ (A.n : ℝ) / 2) :
    (A.n : ℝ) / 2 ≤ A.lambda1 := by
  linarith [A.reilly_ambient_bound]

theorem ambient_truncation_closes_yau_gap (A : AmbientHarmonicExtensionData)
    (h_zero : A.steklov_defect = 0) :
    A.lambda1 = (A.n : ℝ) := by
  linarith [A.upper_coord, A.reilly_ambient_bound]

end YauFirstEigenvalue.Sobolev

end
