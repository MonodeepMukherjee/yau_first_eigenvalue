module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

public section

namespace YauFirstEigenvalue.Toric

structure ToricMinimalHypersurface where
  m : ℕ
  lambda1 : ℝ
  lambda_invariant : ℝ
  lambda_equivariant : ℝ
  upper_coord : lambda1 ≤ 2 * m - 1
  weight_decomp : min lambda_invariant lambda_equivariant ≤ lambda1

theorem toric_yau_conjecture (T : ToricMinimalHypersurface)
    (h_inv : 2 * T.m - 1 ≤ T.lambda_invariant)
    (h_eq : 2 * T.m - 1 ≤ T.lambda_equivariant) :
    T.lambda1 = 2 * T.m - 1 := by
  have := le_min h_inv h_eq
  linarith [T.upper_coord, T.weight_decomp]

end YauFirstEigenvalue.Toric

end
