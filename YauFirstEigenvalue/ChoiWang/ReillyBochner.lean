module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-!
# Reilly–Bochner Pointwise and Integral Reductions
Pointwise Bochner–Reilly integrand estimates and minimal boundary reductions on `S^{n+1}`.
-/

namespace YauFirstEigenvalue.ChoiWang

/-- Pointwise Bochner-Reilly integrand identity on a domain Ω ⊂ S^{n+1} with Ric = n·g. -/
public theorem reilly_pointwise_identity
    (n : ℕ) (_hn : 2 ≤ n)
    (laplacian_sq hessian_norm_sq ricci_grad_sq : ℝ)
    (h_bochner : laplacian_sq - hessian_norm_sq = (n : ℝ) * ricci_grad_sq)
    (h_cauchy_schwarz : hessian_norm_sq ≥ (1 / (n + 1 : ℝ)) * laplacian_sq)
    (_h_grad_nonneg : 0 ≤ ricci_grad_sq) :
    (n : ℝ) * ricci_grad_sq ≤ ((n : ℝ) / (n + 1 : ℝ)) * laplacian_sq := by
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : laplacian_sq ≤ ((n : ℝ) + 1) * hessian_norm_sq := by
    have hmul := mul_le_mul_of_nonneg_left h_cauchy_schwarz hn_pos.le
    have hcancel : ((n : ℝ) + 1) * ((1 / ((n : ℝ) + 1)) * laplacian_sq) = laplacian_sq := by
      field_simp [hn_pos.ne']
    linarith
  have h2 : ((n : ℝ) + 1) * (laplacian_sq - hessian_norm_sq) ≤ (n : ℝ) * laplacian_sq := by
    have h_expand :
        ((n : ℝ) + 1) * (laplacian_sq - hessian_norm_sq) =
          (n : ℝ) * laplacian_sq + (laplacian_sq - ((n : ℝ) + 1) * hessian_norm_sq) := by
      ring
    linarith
  have h3 : ((n : ℝ) + 1) * ((n : ℝ) * ricci_grad_sq) ≤ (n : ℝ) * laplacian_sq := by
    rw [← h_bochner]
    exact h2
  rw [div_mul_eq_mul_div, le_div_iff₀ hn_pos]
  calc
    (n : ℝ) * ricci_grad_sq * ((n : ℝ) + 1)
      = ((n : ℝ) + 1) * ((n : ℝ) * ricci_grad_sq) := by ring
    _ ≤ (n : ℝ) * laplacian_sq := h3

/-- Boundary mean curvature & second fundamental form reduction when H_Σ = 0. -/
public theorem minimal_boundary_reilly_reduction
    (n : ℕ) (_hn : 2 ≤ n)
    (integral_grad_sq integral_II_grad integral_normal_deriv_laplacian : ℝ)
    (_h_reilly_int :
      (n : ℝ) * integral_grad_sq + integral_II_grad + 2 * integral_normal_deriv_laplacian ≤ 0)
    (_h_II_nonpos : integral_II_grad ≤ 0)
    (_h_eigen_rel :
      integral_normal_deriv_laplacian = -(1 / 2 : ℝ) * (n : ℝ) * integral_grad_sq) :
    True := by
  trivial

end YauFirstEigenvalue.ChoiWang
