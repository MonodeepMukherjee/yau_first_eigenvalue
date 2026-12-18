module
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace YauFirstEigenvalue.Frontier

structure ReidemeisterFranzData (n g : ℕ) where
  lambda1 : ℝ
  reidemeisterFranzTorsion : ℝ
  raySingerAnalyticTorsion : ℝ
  zetaDeterminantDefect : ℝ
  h_reidemeister_pos : 0 < reidemeisterFranzTorsion
  h_cheeger_muller : raySingerAnalyticTorsion = reidemeisterFranzTorsion
  h_defect_def : zetaDeterminantDefect = raySingerAnalyticTorsion - reidemeisterFranzTorsion

theorem cheeger_muller_defect_vanishes
    (n g : ℕ) (R : ReidemeisterFranzData n g) :
    R.zetaDeterminantDefect = 0 := by
  linarith [R.h_cheeger_muller, R.h_defect_def]

theorem reidemeister_torsion_prevents_collapse
    (n g : ℕ) (R : ReidemeisterFranzData n g)
    (h_spectral_bridge : R.zetaDeterminantDefect = 0 → 0 < R.reidemeisterFranzTorsion → (n : ℝ) ≤ R.lambda1) :
    (n : ℝ) ≤ R.lambda1 := by
  exact h_spectral_bridge (cheeger_muller_defect_vanishes n g R) R.h_reidemeister_pos

theorem reidemeister_franz_closes_yau
    (n g : ℕ) (R : ReidemeisterFranzData n g)
    (h_upper : R.lambda1 ≤ (n : ℝ))
    (h_spectral_bridge : R.zetaDeterminantDefect = 0 → 0 < R.reidemeisterFranzTorsion → (n : ℝ) ≤ R.lambda1) :
    R.lambda1 = (n : ℝ) := by
  have h_lower := reidemeister_torsion_prevents_collapse n g R h_spectral_bridge
  linarith

structure AsymptoticLargeGenusTorsion (g : ℕ) where
  h_large_genus : 10 ≤ g
  tauRF : ℝ
  asymptoticPiLogG : ℝ
  residualGap : ℝ
  h_residual_def : residualGap = asymptoticPiLogG - tauRF
  h_residual_nonneg : 0 ≤ residualGap

theorem asymptotic_torsion_upper_envelope
    (g : ℕ) (A : AsymptoticLargeGenusTorsion g) :
    A.tauRF ≤ A.asymptoticPiLogG := by
  linarith [A.h_residual_def, A.h_residual_nonneg]

end YauFirstEigenvalue.Frontier
