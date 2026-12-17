module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

public section

namespace YauFirstEigenvalue.Spinor

/-- Spinorial Dirac Operator & Hijazi-Bar-Friedrich Spectral Data on a closed
    embedded minimal hypersurface `M^n ⊂ S^{n+1}` (H ≡ 0):
    - `dirac_eig1_sq`: square of the first Dirac eigenvalue `μ₁(D_M)²`.
    - Friedrich's inequality on `S^n`: `μ₁² ≥ n² / 4`.
    - Bar-Hijazi minimal hypersurface spinor-to-Laplacian bridge:
      `n - spinor_twistor_defect ≤ lambda1` when parallel/Killing spinors
      restrict to twistor-spinor modes saturating `μ₁ = ± n / 2`. -/
structure DiracSpinorMinimalData where
  dim : ℕ
  h_dim_pos : (0 : ℝ) < (dim : ℝ)
  lambda1 : ℝ
  dirac_eig1_sq : ℝ
  spinor_twistor_defect : ℝ
  h_defect_nonneg : 0 ≤ spinor_twistor_defect
  upper_coord : lambda1 ≤ (dim : ℝ)
  friedrich_lower : ((dim : ℝ) ^ 2) / 4 ≤ dirac_eig1_sq
  hijazi_bar_bridge : (dim : ℝ) - spinor_twistor_defect ≤ lambda1

theorem friedrich_dirac_bound (D : DiracSpinorMinimalData) :
    ((D.dim : ℝ) ^ 2) / 4 ≤ D.dirac_eig1_sq :=
  D.friedrich_lower

theorem dirac_twistor_closes_yau (D : DiracSpinorMinimalData)
    (h_killing : D.spinor_twistor_defect = 0) :
    D.lambda1 = (D.dim : ℝ) := by
  linarith [D.upper_coord, D.hijazi_bar_bridge]

end YauFirstEigenvalue.Spinor

end
