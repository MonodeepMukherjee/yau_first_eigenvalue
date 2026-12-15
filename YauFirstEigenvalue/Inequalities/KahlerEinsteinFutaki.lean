module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace YauFirstEigenvalue.Inequalities

/-- Kahler-Matsushima spectral bound on a Fano Kahler-Einstein manifold `M^{2m}`
    with `Ric(omega) = rho * omega` (`rho = 2 * (m + 1)`):
    the complex Bochner identity gives `2 * rho <= lam_basic`, i.e. `4 * (m + 1) <= lam_basic`. -/
theorem kahler_matsushima_fano_bound (m rho lam_basic : Real)
    (hrho : rho = 2 * (m + 1)) (hboch : 2 * rho <= lam_basic) :
    4 * (m + 1) <= lam_basic := by
  linarith

/-- Futaki invariant obstruction vanishing:
    for a holomorphic vector field with potential `phi` (`Delta_M phi + 2 * rho * phi = 0`)
    and Ricci potential `h_omega`, the Futaki pairing `futaki = int_M phi * h_omega`
    vanishes on Kahler-Einstein metrics (`h_omega = const`, `int_M phi = 0`). -/
theorem futaki_invariant_vanishes_of_ke (futaki c_h int_phi : Real)
    (hke : futaki = c_h * int_phi) (hbal : int_phi = 0) :
    futaki = 0 := by
  rw [hke, hbal]
  ring

/-- Sasaki-Einstein Reeb spectral splitting `lam_Sigma = lam_basic + q^2`
    on `Sigma^{2m+1} in S^{2m+3}` (`n = 2 * m + 1`):
    any Reeb-invariant (`q = 0`) mode satisfies `lam_Sigma >= 4 * (m + 1) > n`. -/
theorem sasaki_einstein_basic_mode_above_n (m lam_basic lam_Sigma : Real)
    (hm : 0 <= m) (hsplit : lam_Sigma = lam_basic)
    (hmats : 4 * (m + 1) <= lam_basic) :
    2 * m + 1 < lam_Sigma := by
  linarith

/-- Sasaki-Einstein charged Reeb saturation:
    a unit-charge (`q^2 = 1`) horizontal holomorphic section (`lam_basic = 2 * m`)
    yields `lam_Sigma = 2 * m + 1 = n`, matching the Yau first eigenvalue target. -/
theorem sasaki_einstein_charged_mode_saturates_n (m lam_basic q_sq lam_Sigma : Real)
    (hbasic : lam_basic = 2 * m) (hq : q_sq = 1)
    (hsplit : lam_Sigma = lam_basic + q_sq) :
    lam_Sigma = 2 * m + 1 := by
  rw [hsplit, hbasic, hq]

end YauFirstEigenvalue.Inequalities
