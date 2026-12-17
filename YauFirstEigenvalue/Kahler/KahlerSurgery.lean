module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

public section

namespace YauFirstEigenvalue.Kahler

structure KahlerSurgery where
  m : ℕ
  lambda1 : ℝ
  lambda_basic : ℝ
  lambda_fiber : ℝ
  neck_loss : ℝ
  upper : lambda1 ≤ 2 * m
  lower : min lambda_basic lambda_fiber - neck_loss ≤ lambda1

theorem kahler_surgery_rigidity (K : KahlerSurgery)
    (hb : 2 * K.m ≤ K.lambda_basic) (hf : 2 * K.m ≤ K.lambda_fiber) (hl : K.neck_loss = 0) :
    K.lambda1 = 2 * K.m := by
  have := le_min hb hf
  linarith [K.upper, K.lower]

end YauFirstEigenvalue.Kahler

end
