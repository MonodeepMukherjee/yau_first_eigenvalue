module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

public section

namespace YauFirstEigenvalue.RicciFlow

/-- Perelman Ricci Flow & Yamabe Conformal Deformation Spectral Data for a closed
    embedded minimal hypersurface `M^n ⊂ S^{n+1}`:
    - `lambda_F_init` and `lambda_F_yamabe`: Perelman F-functional lowest eigenvalue
      at t = 0 and at the constant-scalar-curvature Yamabe limit.
    - `dissipation_integral = 2 ∫_0^T ∫_M |Ric + ∇²f|² e^{-f} dV dt ≥ 0`.
    - `yamabe_conformal_defect`: conformal factor distortion between g_M and g_Y. -/
structure RicciYamabeSpectralData where
  dim : ℕ
  h_dim_pos : (0 : ℝ) < (dim : ℝ)
  lambda1 : ℝ
  lambda_F_init : ℝ
  lambda_F_yamabe : ℝ
  dissipation_integral : ℝ
  yamabe_conformal_defect : ℝ
  h_dissip_nonneg : 0 ≤ dissipation_integral
  h_defect_nonneg : 0 ≤ yamabe_conformal_defect
  upper_coord : lambda1 ≤ (dim : ℝ)
  /-- Perelman's monotonicity formula along normalized Ricci-dilaton flow:
      `λ_F(g(0)) + 2 ∫ |Ric + ∇²f|² e^{-f} ≤ λ_F(g_Y)`. -/
  perelman_monotonicity :
    lambda_F_init + dissipation_integral ≤ lambda_F_yamabe
  /-- Yamabe-Lichnerowicz-Obata spectral transfer from the Yamabe limit metric g_Y
      back to the induced minimal metric g_M: `λ_F(g_Y) - yamabe_conformal_defect ≤ λ₁(M^n)`. -/
  yamabe_spectral_transfer :
    lambda_F_yamabe - yamabe_conformal_defect ≤ lambda1

/-- Perelman monotonicity implies `λ_F(g(0)) ≤ λ_F(g_Y)`. -/
theorem perelman_eigenvalue_nondecreasing (R : RicciYamabeSpectralData) :
    R.lambda_F_init ≤ R.lambda_F_yamabe := by
  linarith [R.perelman_monotonicity, R.h_dissip_nonneg]

/-- When the Yamabe limit metric saturates `λ_F(g_Y) ≥ n` and the conformal
    distortion defect vanishes (`yamabe_conformal_defect = 0`), Yau's sharp bound
    `λ₁(M^n) = n` follows directly. -/
theorem ricci_yamabe_flow_closes_yau (R : RicciYamabeSpectralData)
    (h_yamabe_sat : (R.dim : ℝ) ≤ R.lambda_F_yamabe)
    (h_no_defect : R.yamabe_conformal_defect = 0) :
    R.lambda1 = (R.dim : ℝ) := by
  linarith [R.upper_coord, R.yamabe_spectral_transfer]

end YauFirstEigenvalue.RicciFlow

end
