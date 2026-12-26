module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The crossing term in Reilly's formula

`Σⁿ ⊂ Sⁿ⁺¹` is a closed minimal hypersurface, possibly crossing itself. For a smooth density `φ` on
`Σ` let `f` solve `-Δf = μ f` off `Σ` with the jump `φ` of the normal derivative, and `S φ = f|_Σ`.
Let `W = ∫ φ S φ`, `F = ∫ f²`, `P = ∫ φ (-Δ_Σ S φ)`, and let `T ≥ 0` be the integral of the squared
trace-free Hessian. Adding Reilly's formula over all regions of `Sⁿ⁺¹ \ Σ` gives

`2 P - n W = T + n μ (1 - μ / (n + 1)) F + 2 X`, `X = ∫_γ φ_A φ_B sin θ`,

where `γ` is the set in which the sheets `A`, `B` cross at the angle `θ`.

* `edge_sum`: the edge terms of the four regions at a crossing add up to `φ_A φ_B sin θ` per sheet.
* `reilly_crossing`: Reilly's formula, Green's formula, kinks and edges combined.
* If `u` is an eigenfunction, take **the density `φ = u`**. Then `P = lam W`, and for `μ = 0`
  `(2 lam - n) W = T + 2 X` with `X = ∫_γ u_A u_B sin θ`: `half_add_le`, `crossing_neg`.

The derivation is in `results_gluing/CROSSING.md`. For embedded `Σ` one has `X = 0`, and `half_le`
is the bound of Choi and Wang.
-/

@[expose] public section

namespace YauFirstEigenvalue.Crossing

variable {n lam W T X : ℝ}

/-- **Edge terms at a crossing.** In the plane normal to `γ`, on the side `ε` of `A` and at the end
`σ` of `A`, `∇f` has the component `gn - ε a / 2 + σ b c / 2` along the normal of `A` and
`gt - σ b s / 2` along `A`; `a, b` are the densities on `A, B` and `c, s` cosine and sine of the angle.
The outward normal is `-ε` and the outward conormal `-σ` times these directions. The products
`f_ν f_η` of the four corners add up to `a b s`. -/
theorem edge_sum (gn gt a b c s : ℝ) :
    ∑ ε ∈ ({1, -1} : Finset ℝ), ∑ σ ∈ ({1, -1} : Finset ℝ),
      (-ε * (gn - ε * a / 2 + σ * b * c / 2)) * (-σ * (gt - σ * b * s / 2)) = a * b * s := by
  have h : (1 : ℝ) ≠ -1 := by norm_num
  rw [Finset.sum_pair h, Finset.sum_pair h, Finset.sum_pair h]
  ring

/-- **The two-sided identity with crossings.** `D, H, E` are the integrals of `(Δf)²`, `|∇²f|²`,
`|∇f|²`; `Pac` is `∫ φ (-Δ_Σ f)` without the point masses of the kinks along `γ`. -/
theorem reilly_crossing {μ D H E F P Pac : ℝ} (hn : n + 1 ≠ 0)
    (reilly : D - H - n * E = -2 * Pac - 2 * X) (kinks : P = Pac + 2 * X) (green : E = W + μ * F)
    (laplace : D = μ ^ 2 * F) (trace : H = T + μ ^ 2 * F / (n + 1)) :
    2 * P - n * W = T + n * μ * (1 - μ / (n + 1)) * F + 2 * X := by
  have h : 2 * P = H + n * E - D + 2 * X := by linarith
  rw [h, laplace, trace, green]
  field_simp
  ring

/-- Choi-Wang, for surfaces that may cross themselves: if `X ≥ 0`, then `lam ≥ n / 2`. -/
theorem half_le (hW : 0 < W) (hT : 0 ≤ T) (hid : (2 * lam - n) * W = T + 2 * X) (hX : 0 ≤ X) :
    n / 2 ≤ lam := by
  by_contra! h
  have := mul_neg_of_neg_of_pos (show 2 * lam - n < 0 by linarith) hW
  linarith

/-- An eigenvalue below `n / 2` needs `∫_γ u_A u_B sin θ < 0`. -/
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
