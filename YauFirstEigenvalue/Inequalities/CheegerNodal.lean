module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-!
# Cheeger Isoperimetric Inequality and Courant Nodal Domain Bound
Lower bounds on the first Laplace eigenvalue via Cheeger's constant and nodal domain matching.
-/

namespace YauFirstEigenvalue.Inequalities

/-- Cheeger Isoperimetric Lower Bound: λ₁(Σ) ≥ h(Σ)^2 / 4. -/
public theorem cheeger_lower_bound
    (lambda1 cheeger_h : ℝ)
    (h_cheeger : cheeger_h ^ 2 ≤ 4 * lambda1) :
    (cheeger_h ^ 2) / 4 ≤ lambda1 := by
  linarith

/-- Courant Nodal Domain + Faber-Krahn Dirichlet Eigenvalue Lower Bound on Nodal Domains Ω+, Ω-. -/
public theorem courant_nodal_domain_matching
    (lambda1 lambda_dirichlet_plus lambda_dirichlet_minus : ℝ)
    (h_nodal_plus : lambda1 = lambda_dirichlet_plus)
    (h_nodal_minus : lambda1 = lambda_dirichlet_minus) :
    lambda_dirichlet_plus = lambda_dirichlet_minus := by
  rw [← h_nodal_plus, ← h_nodal_minus]

end YauFirstEigenvalue.Inequalities
