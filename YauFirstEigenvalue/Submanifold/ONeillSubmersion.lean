module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace YauFirstEigenvalue.Submanifold

/-- O-Neill horizontal sectional curvature boost for a Riemannian submersion `pi : Sigma -> B`:
    `K_B(X_bar, Y_bar) = K_Sigma(X, Y) + 3 * |A_X Y|^2`.
    Since `3 * |A_X Y|^2 >= 0`, the base sectional curvature dominates `K_Sigma(X, Y)`. -/
theorem oneill_horizontal_curvature_ge (K_sig K_base oneill_A_sq : Real)
    (hA : 0 <= oneill_A_sq)
    (honeill : K_base = K_sig + 3 * oneill_A_sq) :
    K_sig <= K_base := by
  linarith

/-- Berard-Bergery-Bourguignon horizontal lift eigenvalue bound:
    for a Riemannian submersion with totally geodesic fibers (`H_fiber = 0`),
    the Laplacian commutes with horizontal lifts (`Delta_Sigma (u o pi) = (Delta_B u) o pi`),
    so `lam_B <= lam_horiz` and `n < lam_B` implies `n < lam_horiz`. -/
theorem submersion_horizontal_mode_above_n (n lam_B lam_horiz : Real)
    (hB : n < lam_B) (hlift : lam_B <= lam_horiz) :
    n < lam_horiz := by
  exact lt_of_lt_of_le hB hlift

/-- Hopf fibration S^1 -> S^3 -> S^2(1/2) spectral splitting:
    base S^2 of radius 1/2 has curvature K_B = 4 and first eigenvalue lam_1(B) = 8 > 2 = n,
    while fiber-charged modes satisfy lam_Sigma = 2 = n. -/
theorem hopf_submersion_base_gap_exceeds_two (lam_horiz : Real)
    (hbase : 8 <= lam_horiz) :
    2 < lam_horiz := by
  linarith

end YauFirstEigenvalue.Submanifold
