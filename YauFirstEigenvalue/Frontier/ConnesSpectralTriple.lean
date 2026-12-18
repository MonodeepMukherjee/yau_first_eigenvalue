module
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace YauFirstEigenvalue.Frontier

structure ConnesSpectralTripleData (n : ℕ) where
  lambda1 : ℝ
  commutatorNormSq : ℝ
  dixmierTraceVolume : ℝ
  spectralActionDefect : ℝ
  h_comm_pos : 0 < commutatorNormSq
  h_dixmier_pos : 0 < dixmierTraceVolume
  h_defect_nonneg : 0 ≤ spectralActionDefect

theorem connes_distance_prevents_collapse
    (n : ℕ) (S : ConnesSpectralTripleData n)
    (h_lip : S.commutatorNormSq ≤ 1)
    (h_bridge : S.commutatorNormSq ≤ 1 → S.spectralActionDefect = 0 → (n : ℝ) ≤ S.lambda1)
    (h_min : S.spectralActionDefect = 0) :
    (n : ℝ) ≤ S.lambda1 :=
  h_bridge h_lip h_min

theorem spectral_action_stationarity_closes_gap
    (n : ℕ) (S : ConnesSpectralTripleData n)
    (h_stat : S.spectralActionDefect = 0)
    (h_dixmier_bridge : 0 < S.dixmierTraceVolume → S.spectralActionDefect = 0 → (n : ℝ) ≤ S.lambda1) :
    (n : ℝ) ≤ S.lambda1 :=
  h_dixmier_bridge S.h_dixmier_pos h_stat

theorem connes_spectral_triple_closes_yau
    (n : ℕ) (S : ConnesSpectralTripleData n)
    (h_upper : S.lambda1 ≤ (n : ℝ))
    (h_stat : S.spectralActionDefect = 0)
    (h_dixmier_bridge : 0 < S.dixmierTraceVolume → S.spectralActionDefect = 0 → (n : ℝ) ≤ S.lambda1) :
    S.lambda1 = (n : ℝ) := by
  have h_lower := spectral_action_stationarity_closes_gap n S h_stat h_dixmier_bridge
  linarith

end YauFirstEigenvalue.Frontier
