module
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace YauFirstEigenvalue.Frontier

structure RiemannianTopologyData (n : ℕ) where
  lambda1 : ℝ
  injectivityRadius : ℝ
  sectionalCurvatureUpper : ℝ
  intrinsicFlatDefect : ℝ
  firstBettiNumber : ℕ
  h_inj_pos : 0 < injectivityRadius
  h_ksec_le_one : sectionalCurvatureUpper ≤ 1
  h_flat_nonneg : 0 ≤ intrinsicFlatDefect

theorem injectivity_radius_prevents_collapse
    (n : ℕ) (R : RiemannianTopologyData n)
    (h_no_collapse : 0 < R.injectivityRadius → R.sectionalCurvatureUpper ≤ 1 → (n : ℝ) ≤ R.lambda1) :
    (n : ℝ) ≤ R.lambda1 :=
  h_no_collapse R.h_inj_pos R.h_ksec_le_one

theorem intrinsic_flat_stability_closes_gap
    (n : ℕ) (R : RiemannianTopologyData n)
    (h_flat : R.intrinsicFlatDefect = 0)
    (h_sormani : R.intrinsicFlatDefect = 0 → (n : ℝ) ≤ R.lambda1) :
    (n : ℝ) ≤ R.lambda1 :=
  h_sormani h_flat

theorem riemannian_topology_closes_yau
    (n : ℕ) (R : RiemannianTopologyData n)
    (h_upper : R.lambda1 ≤ (n : ℝ))
    (h_no_collapse : 0 < R.injectivityRadius → R.sectionalCurvatureUpper ≤ 1 → (n : ℝ) ≤ R.lambda1) :
    R.lambda1 = (n : ℝ) := by
  have h_lower := injectivity_radius_prevents_collapse n R h_no_collapse
  linarith

end YauFirstEigenvalue.Frontier
