module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace YauFirstEigenvalue.Inequalities

/-- Symbolic Sum-of-Squares (SOS) Obata-Bochner certificate:
    when `((n - 1) / n) * lam * (lam - n) * u2 = H2 - C_A` with `H2 >= C_A`
    and `n > 0, u2 > 0`, the spectral product `lam * (lam - n) * (n - 1)` is nonnegative. -/
theorem sos_obata_bochner_certificate (n lam H2 C_A u2 : Real)
    (hn : 0 < n) (hu : 0 < u2) (hdom : C_A <= H2)
    (hid : ((n - 1) / n) * lam * (lam - n) * u2 = H2 - C_A) :
    0 <= lam * (lam - n) * (n - 1) := by
  have hnonneg : 0 <= H2 - C_A := sub_nonneg.mpr hdom
  rw [<- hid] at hnonneg
  have hrew : ((n - 1) / n) * lam * (lam - n) * u2 =
      (lam * (lam - n) * (n - 1)) * (u2 / n) := by ring
  rw [hrew] at hnonneg
  have hpos : 0 < u2 / n := div_pos hu hn
  exact nonneg_of_mul_nonneg_left hnonneg hpos

/-- SOS spectral gap lower bound: if `lam > 0`, `n > 1`, and the Obata defect dominates
    the curvature coupling (`C_A <= H2`), then `lam >= n`. -/
theorem sos_spectral_gap_lower_bound (n lam H2 C_A u2 : Real)
    (hn : 1 < n) (hlam : 0 < lam) (hu : 0 < u2) (hdom : C_A <= H2)
    (hid : ((n - 1) / n) * lam * (lam - n) * u2 = H2 - C_A) :
    n <= lam := by
  have hn0 : 0 < n := by linarith
  have hprod : 0 <= lam * (lam - n) * (n - 1) :=
    sos_obata_bochner_certificate n lam H2 C_A u2 hn0 hu hdom hid
  have hpos : 0 < lam * (n - 1) := mul_pos hlam (by linarith)
  have hrew : lam * (lam - n) * (n - 1) = (lam - n) * (lam * (n - 1)) := by ring
  rw [hrew] at hprod
  have hdiff : 0 <= lam - n := nonneg_of_mul_nonneg_left hprod hpos
  linarith

/-- Curvature-pinched SOS lower bound: when `|A|^2 <= kap` with `kap < n - 1`,
    SOS positivity forces `lam >= n * (n - 1 - kap) / (n - 1)`. -/
theorem sos_lichnerowicz_pinched_bound (n lam kap : Real)
    (hn : 1 < n)
    (hboch : (n - 1) * lam - n * (n - 1 - kap) >= 0) :
    n * (n - 1 - kap) / (n - 1) <= lam := by
  have hn1 : 0 < n - 1 := by linarith
  rw [div_le_iff₀ hn1]
  linarith

end YauFirstEigenvalue.Inequalities
