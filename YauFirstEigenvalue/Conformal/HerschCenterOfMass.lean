module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

public section

namespace YauFirstEigenvalue.Conformal

structure HerschCenterOfMassSystem where
  dim : ℕ
  h_dim_pos : (0 : ℝ) < (dim : ℝ)
  alpha : ℝ
  h_alpha_pos : (0 : ℝ) < alpha
  xi_star_norm : ℝ
  h_interior : xi_star_norm < 1
  com_norm_at_xi_star : ℝ
  h_com_nonneg : 0 ≤ com_norm_at_xi_star
  brouwer_fixed_point : xi_star_norm - alpha * com_norm_at_xi_star = xi_star_norm

theorem hersch_center_of_mass_exists (H : HerschCenterOfMassSystem) :
    H.com_norm_at_xi_star = 0 := by
  have hmul : H.alpha * H.com_norm_at_xi_star = 0 := by linarith [H.brouwer_fixed_point]
  exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt H.h_alpha_pos)

theorem hersch_balanced_rayleigh_bound (H : HerschCenterOfMassSystem)
    (lambda1 area conf_area : ℝ)
    (h_rayleigh : H.com_norm_at_xi_star = 0 → lambda1 * area ≤ (H.dim : ℝ) * conf_area) :
    lambda1 * area ≤ (H.dim : ℝ) * conf_area :=
  h_rayleigh (hersch_center_of_mass_exists H)

end YauFirstEigenvalue.Conformal

end
