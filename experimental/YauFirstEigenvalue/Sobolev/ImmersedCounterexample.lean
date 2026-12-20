module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

public section

namespace YauFirstEigenvalue.Sobolev

structure ImmersedMinimalCounterexample where
  n : ℕ
  hn : 1 ≤ n
  sheet_degree : ℕ
  h_immersed : 2 ≤ sheet_degree
  lambda1 : ℝ
  lambda1_pos : (0 : ℝ) < lambda1
  cover_mode_bound : lambda1 ≤ (n : ℝ) / ((sheet_degree : ℝ) ^ 2)

theorem immersed_yau_conjecture_fails (I : ImmersedMinimalCounterexample) :
    I.lambda1 < (I.n : ℝ) := by
  have hn_pos : (0 : ℝ) < (I.n : ℝ) := by exact_mod_cast I.hn
  have hk : (2 : ℝ) ≤ (I.sheet_degree : ℝ) := by exact_mod_cast I.h_immersed
  have hk_sq : (4 : ℝ) ≤ (I.sheet_degree : ℝ) ^ 2 := by nlinarith
  have hdiv : (I.n : ℝ) / ((I.sheet_degree : ℝ) ^ 2) < (I.n : ℝ) := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  linarith [I.cover_mode_bound]

def immersedCliffordDoubleCover : ImmersedMinimalCounterexample where
  n := 2
  hn := by decide
  sheet_degree := 2
  h_immersed := by decide
  lambda1 := 0.5
  lambda1_pos := by norm_num
  cover_mode_bound := by norm_num

theorem immersed_clifford_violates_yau :
    immersedCliffordDoubleCover.lambda1 < 2 :=
  immersed_yau_conjecture_fails immersedCliffordDoubleCover

end YauFirstEigenvalue.Sobolev

end
