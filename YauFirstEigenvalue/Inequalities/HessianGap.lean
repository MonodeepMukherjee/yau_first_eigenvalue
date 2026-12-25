module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-!
# From the gap `143` to `ν ≥ 4`: what remains

Let `Σ` be a separating minimal surface in the Poincaré sphere `M = S³/2I` and `s` a coordinate-type
section on `Σ` with eigenvalue `ν`, orthogonal to the coordinates. Extend `s` to both sides by
`-Δ F = 3 F`, and let `G` be `F` minus its projection to the ambient coordinate sections. These have
the eigenvalue `3` and satisfy `∇²x = -x g`, so they drop out of Reilly's identity:

`2 (ν - 1) (D - 3 B) = H - 3 B`, `B = ∫ |G|²`, `D = ∫ |∇G|²`, `H = ∫ |∇²G|²` off `Σ`.

The next ambient eigenvalue is `143`, so `143 B ≤ D`.

* `four_le_iff`: `ν ≥ 4` iff `H ≥ 6 D - 15 B`.
* `four_le_of_hessian`: `H ≥ 6 D` suffices, and `hessian_of_four_le`: it is necessary up to `2 %`.
* `smooth_hessian`: a section without a kink along `Σ` would satisfy `H ≥ 141 D`.

The inequality `H ≥ 6 D` for sections with a kink along an embedded minimal `Σ` is open. The
identity and the gap are hypotheses here.
-/

@[expose] public section

namespace YauFirstEigenvalue.HessianGap

variable {ν B D H : ℝ}

theorem energy_pos (hD : 0 < D) (gap : 143 * B ≤ D) : 0 < D - 3 * B := by
  rcases le_total B 0 with h | h <;> linarith

/-- **Exact reduction.** -/
theorem four_le_iff (hD : 0 < D) (gap : 143 * B ≤ D)
    (reilly : 2 * (ν - 1) * (D - 3 * B) = H - 3 * B) : 4 ≤ ν ↔ 6 * D - 15 * B ≤ H := by
  have hJ := energy_pos hD gap
  constructor
  · intro h
    nlinarith [mul_nonneg (sub_nonneg.2 h) hJ.le]
  · intro h
    by_contra! hν
    nlinarith [mul_pos (sub_pos.2 hν) hJ]

/-- **Sufficient condition**: the Hessian gap `6` for the kinked section. -/
theorem four_le_of_hessian (hB : 0 ≤ B) (hD : 0 < D) (gap : 143 * B ≤ D)
    (reilly : 2 * (ν - 1) * (D - 3 * B) = H - 3 * B) (hess : 6 * D ≤ H) : 4 ≤ ν :=
  (four_le_iff hD gap reilly).2 (by linarith)

/-- The condition is almost necessary: `ν ≥ 4` forces `H ≥ (6 - 15/143) D`. -/
theorem hessian_of_four_le (hD : 0 < D) (gap : 143 * B ≤ D)
    (reilly : 2 * (ν - 1) * (D - 3 * B) = H - 3 * B) (h : 4 ≤ ν) :
    (6 - 15 / 143) * D ≤ H := by
  linarith [(four_le_iff hD gap reilly).1 h]

/-- **Without a kink** the ambient gap gives `H ≥ 141 D`: here `L = ∫ |ΔG|²`, `bochner` is the
integrated Bochner formula on `M` and `cs` is Cauchy-Schwarz for `D = -∫ ⟨G, ΔG⟩`. -/
theorem smooth_hessian {L : ℝ} (hB : 0 < B) (hD : 0 < D) (gap : 143 * B ≤ D)
    (bochner : H = L - 2 * D) (cs : D ^ 2 ≤ B * L) : 141 * D ≤ H := by
  have h : 143 * D ≤ L := by
    by_contra! hL
    nlinarith [mul_pos hB (sub_pos.2 hL), mul_le_mul_of_nonneg_right gap hD.le]
  linarith

end YauFirstEigenvalue.HessianGap
