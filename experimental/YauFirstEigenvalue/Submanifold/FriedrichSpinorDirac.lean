module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace YauFirstEigenvalue.Submanifold

theorem killing_spinor_dirac_minimal_sq (n H mu : Real)
    (hH : H = 0) (hdirac : mu = n / 2 + (n / 2) * H ∨ mu = -(n / 2) + (n / 2) * H) :
    mu ^ 2 = n ^ 2 / 4 := by
  rcases hdirac with h1 | h2
  · rw [h1, hH]; ring
  · rw [h2, hH]; ring

theorem friedrich_gauss_saturation_equator (n A2 R_sig : Real)
    (hn : 1 < n) (hgauss : R_sig = n * (n - 1) - A2) (hA : A2 = 0) :
    n * R_sig / (4 * (n - 1)) = n ^ 2 / 4 := by
  have hn1 : n - 1 ≠ 0 := by linarith
  rw [hgauss, hA]
  field_simp [hn1]
  ring

theorem schrodinger_lichnerowicz_minimal_defect (n A2 R_sig grad_psi2 : Real)
    (hgauss : R_sig = n * (n - 1) - A2)
    (hsl : n ^ 2 / 4 = grad_psi2 + (1 / 4) * R_sig) :
    grad_psi2 = (n + A2) / 4 := by
  rw [hgauss] at hsl
  linarith

theorem spinor_bilinear_coordinate_eigenvalue (n lam_f u2 : Real)
    (hu : 0 < u2) (hbal : lam_f * u2 = n * u2) :
    lam_f = n := by
  exact mul_right_cancel₀ (ne_of_gt hu) hbal

end YauFirstEigenvalue.Submanifold
