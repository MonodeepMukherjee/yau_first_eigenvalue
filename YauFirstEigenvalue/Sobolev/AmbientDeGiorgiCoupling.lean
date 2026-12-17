module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

public section

namespace YauFirstEigenvalue.Sobolev

structure AmbientSurgeryCoupling where
  g : ℕ
  lambda1_g : ℝ
  lambda1_g_prime : ℝ
  k0 : ℝ
  hk0 : (0 : ℝ) < k0
  max_boundary_w : ℝ
  max_ambient_U : ℝ
  ambient_reilly_defect : ℝ
  surgery_steklov_err : ℝ
  max_principle_omega1 : max_ambient_U ≤ max_boundary_w
  upper_coord : lambda1_g ≤ 2
  coupled_reilly_bound : 2 - ambient_reilly_defect ≤ lambda1_g
  coupled_surgery_bound : lambda1_g_prime ≤ lambda1_g + surgery_steklov_err

theorem coupled_caseA_ambient_extinction (C : AmbientSurgeryCoupling)
    (h_flat : C.max_boundary_w ≤ 2 * C.k0)
    (h_reilly_close : C.max_ambient_U ≤ 2 * C.k0 → C.ambient_reilly_defect = 0) :
    C.lambda1_g = 2 := by
  have hU : C.max_ambient_U ≤ 2 * C.k0 := le_trans C.max_principle_omega1 h_flat
  have hd : C.ambient_reilly_defect = 0 := h_reilly_close hU
  linarith [C.upper_coord, C.coupled_reilly_bound]

theorem coupled_caseB_ambient_surgery (C : AmbientSurgeryCoupling) (δ : ℝ)
    (h_ind : 2 ≤ C.lambda1_g_prime)
    (h_err : C.surgery_steklov_err < δ) :
    2 - δ ≤ C.lambda1_g := by
  linarith [C.coupled_surgery_bound]

end YauFirstEigenvalue.Sobolev

end
