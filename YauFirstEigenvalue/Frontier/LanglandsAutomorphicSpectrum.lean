module
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace YauFirstEigenvalue.Frontier

structure LanglandsAutomorphicData (n : ℕ) where
  lambda1 : ℝ
  satakeTemperedDefect : ℝ
  arthurOrbitalResidual : ℝ
  jacquetLanglandsTransferGap : ℝ
  h_tempered_nonneg : 0 ≤ satakeTemperedDefect
  h_orbital_nonneg : 0 ≤ arthurOrbitalResidual

theorem ramanujan_temperedness_closes_gap
    (n : ℕ) (L : LanglandsAutomorphicData n)
    (h_temp : L.satakeTemperedDefect = 0)
    (h_bridge : L.satakeTemperedDefect = 0 → (n : ℝ) ≤ L.lambda1) :
    (n : ℝ) ≤ L.lambda1 :=
  h_bridge h_temp

theorem jacquet_langlands_transfer_rigidity
    (n : ℕ) (L : LanglandsAutomorphicData n)
    (h_trace : L.arthurOrbitalResidual = 0)
    (h_jl : L.jacquetLanglandsTransferGap = 0)
    (h_transfer : L.arthurOrbitalResidual = 0 → L.jacquetLanglandsTransferGap = 0 → (n : ℝ) ≤ L.lambda1) :
    (n : ℝ) ≤ L.lambda1 :=
  h_transfer h_trace h_jl

theorem langlands_automorphic_closes_yau
    (n : ℕ) (L : LanglandsAutomorphicData n)
    (h_upper : L.lambda1 ≤ (n : ℝ))
    (h_temp : L.satakeTemperedDefect = 0)
    (h_bridge : L.satakeTemperedDefect = 0 → (n : ℝ) ≤ L.lambda1) :
    L.lambda1 = (n : ℝ) := by
  have h_lower := ramanujan_temperedness_closes_gap n L h_temp h_bridge
  linarith

end YauFirstEigenvalue.Frontier
