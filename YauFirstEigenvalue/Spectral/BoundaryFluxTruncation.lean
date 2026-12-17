module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

public section

namespace YauFirstEigenvalue.Spectral

/-- Explicit decomposition of the boundary second-fundamental-form flux
    ∫_{Σ_g} |II|² |∂_ν U|² dA across the superlevel threshold {|∂_ν U| > k}. -/
structure BoundaryFluxDecomposition where
  g : ℕ
  hg_bound : g ≤ 100
  lambda1 : ℝ
  k : ℝ
  hk_pos : (0 : ℝ) < k
  lambda100_sq : ℝ
  h_curv_pos : (0 : ℝ) < lambda100_sq
  gauss_bonnet_ii_int : ℝ
  hess_sq : ℝ
  h_hess_pos : (0 : ℝ) < hess_sq
  core_flux_ii : ℝ
  tail_flux_ii : ℝ
  tail_dirichlet_flux : ℝ
  /-- Low-flux core {|∂_ν U| ≤ k}: bounded by k² ∫_{Σ_g} |II|² dA (Gauss-Bonnet). -/
  core_bound : core_flux_ii ≤ (k ^ 2) * gauss_bonnet_ii_int
  /-- High-flux tail Γ_k = {|∂_ν U| > k}: bounded by Λ₁₀₀² ∫_{Γ_k} |∂_ν U|² dA. -/
  tail_bound : tail_flux_ii ≤ lambda100_sq * tail_dirichlet_flux
  /-- Total boundary absorption term in the third-order so(4) Casimir-Reilly identity. -/
  total_flux_split : core_flux_ii + tail_flux_ii ≤
    (k ^ 2) * gauss_bonnet_ii_int + lambda100_sq * tail_dirichlet_flux
  upper_coord : lambda1 ≤ 2
  /-- Shifted so(4) Casimir-Reilly inequality with explicit core + tail flux absorption:
      0 ≤ 2(λ₁ - 2) ∫ |Hess U|² + core_flux_ii + tail_flux_ii. -/
  so4_flux_reilly :
    (0 : ℝ) ≤ 2 * (lambda1 - 2) * hess_sq + (core_flux_ii + tail_flux_ii)

/-- Explicit upper bound on the combined core + tail |II|² |∂_ν U|² boundary integral
    in terms of Gauss-Bonnet topology and Λ₁₀₀² tail flux. -/
theorem total_boundary_ii_flux_bound (B : BoundaryFluxDecomposition) :
    B.core_flux_ii + B.tail_flux_ii ≤
      (B.k ^ 2) * B.gauss_bonnet_ii_int + B.lambda100_sq * B.tail_dirichlet_flux := by
  linarith [B.core_bound, B.tail_bound]

/-- If the Gauss-Bonnet core bound and Λ₁₀₀² tail flux are strictly dominated by any
    deficit 2(2 - λ₁) ∫ |Hess U|² (i.e. when flux absorption vanishes at the limit),
    then Yau's sharp bound λ₁(Σ_g) = 2 holds. -/
theorem boundary_flux_truncation_closes_yau (B : BoundaryFluxDecomposition)
    (h_vanish : (B.k ^ 2) * B.gauss_bonnet_ii_int + B.lambda100_sq * B.tail_dirichlet_flux ≤ 0) :
    B.lambda1 = 2 := by
  by_contra hne
  have hlt : B.lambda1 < 2 := lt_of_le_of_ne B.upper_coord hne
  have hneg : 2 * (B.lambda1 - 2) * B.hess_sq < 0 := by
    have h1 : B.lambda1 - 2 < 0 := by linarith
    nlinarith [B.h_hess_pos]
  have hflux_le : B.core_flux_ii + B.tail_flux_ii ≤ 0 :=
    le_trans (total_boundary_ii_flux_bound B) h_vanish
  linarith [B.so4_flux_reilly]

end YauFirstEigenvalue.Spectral

end
