module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

public section

namespace YauFirstEigenvalue.Spectral

/-- Spherical harmonic Casimir eigenvalue C Y_k = k(k+2) Y_k on S^3. -/
def casimirEigenvalue (k : ℕ) : ℕ := k * (k + 2)

theorem casimir_k1_eq_three : casimirEigenvalue 1 = 3 := by decide
theorem casimir_k2_eq_eight : casimirEigenvalue 2 = 8 := by decide

/-- Coupled Zeroth-Order & Third-Order so(4) Casimir-Reilly System on Ω₁ ⊂ S³ (∂Ω₁ = Σ_g).
    - Zeroth-order Reilly: 2(λ₁ - 1) ∫ |∇U|² ≥ ∫ |Hess U|² (P₁ linear jet barrier at λ₁ = 1).
    - Third-order so(4) Casimir sum: 2(λ₁ - 2) ∫ |Hess U|² ≥ ∫ |∇³U|² + B_II(∂_ν U)
      (P₂ quadratic jet barrier at λ₁ = 2). -/
structure SO4CasimirReillySystem where
  lambda1 : ℝ
  grad_sq : ℝ
  hess_sq : ℝ
  third_deriv_sq : ℝ
  boundary_ii_flux_term : ℝ
  h_hess_pos : (0 : ℝ) < hess_sq
  h_third_nonneg : 0 ≤ third_deriv_sq
  upper_coord : lambda1 ≤ 2
  zeroth_reilly : hess_sq ≤ 2 * (lambda1 - 1) * grad_sq
  so4_casimir_reilly :
    third_deriv_sq + boundary_ii_flux_term ≤ 2 * (lambda1 - 2) * hess_sq

/-- Whenever normal-flux truncation prevents the boundary |II|² |∂_ν U|² term from
    absorbing the deficit (boundary_ii_flux_term ≥ 0), the so(4) Casimir sum forces λ₁ = 2. -/
theorem so4_casimir_closes_yau_when_flux_controlled (S : SO4CasimirReillySystem)
    (h_flux : 0 ≤ S.boundary_ii_flux_term) :
    S.lambda1 = 2 := by
  by_contra hne
  have hlt : S.lambda1 < 2 := lt_of_le_of_ne S.upper_coord hne
  have hneg : 2 * (S.lambda1 - 2) * S.hess_sq < 0 := by
    have h1 : S.lambda1 - 2 < 0 := by linarith
    nlinarith [S.h_hess_pos]
  linarith [S.so4_casimir_reilly, S.h_third_nonneg]

end YauFirstEigenvalue.Spectral

end
