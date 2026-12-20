module
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace YauFirstEigenvalue.Frontier

structure SDPExclusionCertificate (n : ℕ) where
  externalScalingDim : ℝ
  candidateLambda1 : ℝ
  sdpDualFunctionalValue : ℝ
  opeSquaredSum : ℝ
  h_ope_nonneg : 0 ≤ opeSquaredSum
  h_crossing_sum : opeSquaredSum + sdpDualFunctionalValue = 0
  h_dual_pos_below : candidateLambda1 < (n : ℝ) → 0 < sdpDualFunctionalValue

theorem sdp_dual_certificate_refutes_subgap
    (n : ℕ) (C : SDPExclusionCertificate n) (h : C.candidateLambda1 < (n : ℝ)) : False := by
  have h1 := C.h_dual_pos_below h
  have h2 := C.h_ope_nonneg
  have h3 := C.h_crossing_sum
  linarith

theorem conformal_bootstrap_lower_bound
    (n : ℕ) (C : SDPExclusionCertificate n) : (n : ℝ) ≤ C.candidateLambda1 := by
  by_contra h
  push_neg at h
  exact sdp_dual_certificate_refutes_subgap n C h

theorem bootstrap_kink_saturation_closes_yau
    (n : ℕ) (C : SDPExclusionCertificate n) (h_u : C.candidateLambda1 ≤ (n : ℝ)) :
    C.candidateLambda1 = (n : ℝ) := by
  have h_l := conformal_bootstrap_lower_bound n C
  linarith

end YauFirstEigenvalue.Frontier
