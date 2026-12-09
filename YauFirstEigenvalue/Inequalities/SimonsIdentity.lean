module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-!
# Simons Identity and Second Fundamental Form Gap
Integral form of Simons' identity and the resulting gap dichotomy on closed minimal hypersurfaces.
-/

namespace YauFirstEigenvalue.Inequalities

/-- Simons Identity integral form:
∫ (|∇A|^2 + (n - |A|^2)|A|^2) = 0 on closed minimal Σ^n ⊂ S^{n+1}. -/
public theorem simons_gap_dichotomy
    (n : ℕ) (norm_A_sq grad_A_sq : ℝ)
    (h_nonneg_A : 0 ≤ norm_A_sq)
    (h_nonneg_grad : 0 ≤ grad_A_sq)
    (h_simons_int : grad_A_sq + ((n : ℝ) - norm_A_sq) * norm_A_sq = 0)
    (h_pinched : norm_A_sq ≤ n) :
    norm_A_sq = 0 ∨ norm_A_sq = n := by
  have h_prod_nonneg : 0 ≤ ((n : ℝ) - norm_A_sq) * norm_A_sq := by
    apply mul_nonneg <;> linarith
  have h_zero : ((n : ℝ) - norm_A_sq) * norm_A_sq = 0 := by linarith
  rcases mul_eq_zero.mp h_zero with h1 | h2
  · right; linarith
  · left; exact h2

end YauFirstEigenvalue.Inequalities
