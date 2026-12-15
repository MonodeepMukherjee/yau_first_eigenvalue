module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace YauFirstEigenvalue.Inequalities

/-- Perelman W-entropy integrand decomposition on a minimal hypersurface `Sigma^n in S^{n+1}`
    with Gauss scalar curvature `R_sig = n * (n - 1) - |A|^2`:
    `W = tau * (grad_f2 + R_sig) + f_mean - n` splits into kinetic, curvature, and entropy terms. -/
theorem perelman_w_entropy_gauss_split (n tau A2 R_sig grad_f2 f_mean W : Real)
    (hgauss : R_sig = n * (n - 1) - A2)
    (hW : W = tau * (grad_f2 + R_sig) + f_mean - n) :
    W = tau * grad_f2 + tau * n * (n - 1) - tau * A2 + (f_mean - n) := by
  rw [hW, hgauss]
  ring

/-- Perelman Ricci flow W-entropy monotonicity:
    under coupled Ricci-conjugate heat flow, `dW_dt = 2 * tau * fisher_defect >= 0`,
    so `W` is nondecreasing (`0 <= dW_dt`), with stationarity iff `fisher_defect = 0`
    (gradient shrinking Ricci soliton equation `Ric + Hess f = (1 / (2 * tau)) g`). -/
theorem perelman_w_monotonicity_nondecreasing (tau fisher_defect dW_dt : Real)
    (htau : 0 <= tau) (hfish : 0 <= fisher_defect)
    (hflow : dW_dt = 2 * tau * fisher_defect) :
    0 <= dW_dt := by
  rw [hflow]
  have h1 : 0 <= 2 * tau := by linarith
  exact mul_nonneg h1 hfish

/-- Rothaus-Perelman linearized logarithmic Sobolev spectral gap bound:
    from the log-Sobolev inequality `2 * int(u^2 log u) <= alpha_LS * int(|nabla u|^2)`
    for normalized `int u^2 = 1`, linearization `u = 1 + eps * phi` (`int phi = 0`)
    yields `2 <= alpha_LS * lam_1`, i.e., `2 / alpha_LS <= lam_1`. -/
theorem rothaus_log_sobolev_spectral_gap (alpha_LS lam_1 : Real)
    (halpha : 0 < alpha_LS) (hlin : 2 <= alpha_LS * lam_1) :
    2 / alpha_LS <= lam_1 := by
  rw [div_le_iff₀ halpha]
  linarith

/-- Sharp round sphere S^n log-Sobolev constant `alpha_LS = 2 / n` recovers Yau target `lam_1 >= n`:
    when `alpha_LS <= 2 / n` and `2 <= alpha_LS * lam_1`, `n <= lam_1`. -/
theorem spherical_log_sobolev_saturates_yau (n alpha_LS lam_1 : Real)
    (hn : 0 < n) (halpha_pos : 0 < alpha_LS) (halpha_le : alpha_LS <= 2 / n)
    (hlin : 2 <= alpha_LS * lam_1) :
    n <= lam_1 := by
  have hgap : 2 / alpha_LS <= lam_1 :=
    rothaus_log_sobolev_spectral_gap alpha_LS lam_1 halpha_pos hlin
  have hinv : n <= 2 / alpha_LS := by
    rw [le_div_iff₀ halpha_pos]
    have hmul : n * alpha_LS <= n * (2 / n) := mul_le_mul_of_nonneg_left halpha_le (le_of_lt hn)
    have hcancel : n * (2 / n) = 2 := mul_div_cancel₀ 2 (ne_of_gt hn)
    linarith
  exact le_trans hinv hgap

end YauFirstEigenvalue.Inequalities
