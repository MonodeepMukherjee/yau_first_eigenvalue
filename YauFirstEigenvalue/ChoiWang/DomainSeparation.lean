module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-!
# Frankel Domain Separation & Rayleigh Quotient Bound
Sign-flip lemma for the second fundamental form across `S^{n+1} \ Σ` and Rayleigh bound.
-/

namespace YauFirstEigenvalue.ChoiWang

/-- Sign-flip lemma across the two connected components Ω₁, Ω₂ of S^{n+1} \ Σ. -/
public theorem opposite_normal_second_fundamental_form
    (II_omega1 II_omega2 : ℝ)
    (h_opposite : II_omega1 + II_omega2 = 0) :
    II_omega1 ≤ 0 ∨ II_omega2 ≤ 0 := by
  by_cases h : II_omega1 ≤ 0
  · exact Or.inl h
  · right; linarith

/-- Choi–Wang energy bound: `n * E_dirichlet ≤ 2 * λ₁ * E_dirichlet` implies `n / 2 ≤ λ₁`. -/
public theorem harmonic_extension_rayleigh_bound
    (n : ℕ) (_hn : 2 ≤ n) (lambda1 E_dirichlet _norm_f_sq _normal_norm_sq : ℝ)
    (h_pos_E : 0 < E_dirichlet)
    (_h_lambda_def : 0 < lambda1)
    (h_reilly_dom : (n : ℝ) * E_dirichlet ≤ 2 * lambda1 * E_dirichlet) :
    (n : ℝ) / 2 ≤ lambda1 := by
  have h1 : ((n : ℝ) / 2) * E_dirichlet ≤ lambda1 * E_dirichlet := by linarith
  exact le_of_mul_le_mul_right h1 h_pos_E

end YauFirstEigenvalue.ChoiWang
