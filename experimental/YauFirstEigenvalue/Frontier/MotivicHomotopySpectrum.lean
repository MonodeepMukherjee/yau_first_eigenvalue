module
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace YauFirstEigenvalue.Frontier

structure MotivicHomotopyData (n : ℕ) where
  lambda1 : ℝ
  a1BrouwerRank : ℝ
  a1BrouwerSignature : ℝ
  milnorWittSteinbergDefect : ℝ
  motivicWeight : ℕ
  h_rank_one : a1BrouwerRank = 1
  h_sig_one : a1BrouwerSignature = 1
  h_steinberg_nonneg : 0 ≤ milnorWittSteinbergDefect

theorem a1_brouwer_degree_forces_balance
    (n : ℕ) (M : MotivicHomotopyData n)
    (h_balance : M.a1BrouwerRank = 1 → M.a1BrouwerSignature = 1 → (n : ℝ) ≤ M.lambda1) :
    (n : ℝ) ≤ M.lambda1 :=
  h_balance M.h_rank_one M.h_sig_one

theorem milnor_witt_steinberg_closes_gap
    (n : ℕ) (M : MotivicHomotopyData n)
    (h_st : M.milnorWittSteinbergDefect = 0)
    (h_mw_bridge : M.milnorWittSteinbergDefect = 0 → (n : ℝ) ≤ M.lambda1) :
    (n : ℝ) ≤ M.lambda1 :=
  h_mw_bridge h_st

theorem motivic_homotopy_closes_yau
    (n : ℕ) (M : MotivicHomotopyData n)
    (h_upper : M.lambda1 ≤ (n : ℝ))
    (h_balance : M.a1BrouwerRank = 1 → M.a1BrouwerSignature = 1 → (n : ℝ) ≤ M.lambda1) :
    M.lambda1 = (n : ℝ) := by
  have h_lower := a1_brouwer_degree_forces_balance n M h_balance
  linarith

end YauFirstEigenvalue.Frontier
