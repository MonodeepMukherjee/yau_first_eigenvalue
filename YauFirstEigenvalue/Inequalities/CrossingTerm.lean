module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# The crossing term in Reilly's formula

`Σ` is a closed minimal hypersurface, possibly crossing itself, and `u` an eigenfunction with
eigenvalue `lam`, extended to both sides with the density `φ`. Write `W = ∫ u φ > 0` and `T ≥ 0` for
the integral of the squared trace-free Hessian. Adding Reilly's formula over all regions gives

`(2 lam - n) W = T + 2 X`, `X = ∫_γ φ_A φ_B sin θ`,

where `γ` is the curve in which the sheets `A`, `B` cross at the angle `θ`. The identity is the
hypothesis `hid` here; it is derived and tested in `results_gluing/CROSSING.md`. For embedded `Σ`
one has `X = 0` and `half_le` is the bound of Choi and Wang.
-/

@[expose] public section

namespace YauFirstEigenvalue.Crossing

variable {n lam W T X : ℝ}

/-- Choi-Wang, for surfaces that may cross themselves: if `X ≥ 0`, then `lam ≥ n / 2`. -/
theorem half_le (hW : 0 < W) (hT : 0 ≤ T) (hid : (2 * lam - n) * W = T + 2 * X) (hX : 0 ≤ X) :
    n / 2 ≤ lam := by
  by_contra! h
  have := mul_neg_of_neg_of_pos (show 2 * lam - n < 0 by linarith) hW
  linarith

/-- An eigenvalue below `n / 2` needs a negative crossing term. -/
theorem crossing_neg (hW : 0 < W) (hT : 0 ≤ T) (hid : (2 * lam - n) * W = T + 2 * X)
    (hlam : lam < n / 2) : X < 0 := by
  by_contra! h
  exact absurd (half_le hW hT hid h) (not_le.2 hlam)

/-- The bound with the crossing term. -/
theorem half_add_le (hW : 0 < W) (hT : 0 ≤ T) (hid : (2 * lam - n) * W = T + 2 * X) :
    n / 2 + X / W ≤ lam := by
  have h : 2 * lam - n = T / W + 2 * (X / W) := by
    field_simp
    linarith
  have := div_nonneg hT hW.le
  linarith

/-- `lam < n` means exactly that Hessian and crossing term together stay below `n W`. -/
theorem lt_iff (hW : 0 < W) (hid : (2 * lam - n) * W = T + 2 * X) :
    lam < n ↔ T + 2 * X < n * W := by
  rw [← hid, mul_lt_mul_iff_of_pos_right hW]
  constructor <;> intro h <;> linarith

end YauFirstEigenvalue.Crossing
