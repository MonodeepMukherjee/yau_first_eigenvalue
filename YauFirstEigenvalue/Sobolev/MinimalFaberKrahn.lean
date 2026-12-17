module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

public section

namespace YauFirstEigenvalue.Sobolev

structure MinimalDiskFaberKrahn where
  area : ℝ
  h_area_pos : (0 : ℝ) < area
  pi_val : ℝ
  h_pi_pos : (0 : ℝ) < pi_val
  lambda1_dirichlet : ℝ
  spherical_faber_krahn_bound : 4 * pi_val / area ≤ lambda1_dirichlet

theorem minimal_disk_faber_krahn_gt_two (D : MinimalDiskFaberKrahn) (hs : D.area < 2 * D.pi_val) :
    (2 : ℝ) < D.lambda1_dirichlet := by
  have hq : (2 : ℝ) < 4 * D.pi_val / D.area := by
    rw [lt_div_iff₀ D.h_area_pos]
    linarith
  linarith [D.spherical_faber_krahn_bound]

theorem contractible_spike_forbidden_below_two_pi (D : MinimalDiskFaberKrahn) (l1 : ℝ)
    (hs : D.area < 2 * D.pi_val) (hr : D.lambda1_dirichlet ≤ l1) :
    (2 : ℝ) < l1 := by
  have := minimal_disk_faber_krahn_gt_two D hs
  linarith

end YauFirstEigenvalue.Sobolev

end
