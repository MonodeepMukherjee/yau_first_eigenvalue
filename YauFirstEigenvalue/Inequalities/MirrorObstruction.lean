module

public import Mathlib.Analysis.Quaternion
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NoncommRing

/-!
# A mirror exchanges the two Gauss maps

Let `Σ ⊂ S³ ⊂ ℍ` be an oriented surface with unit normal `N`. Its Gauss map has a left part
`star x * N` and a right part `N * star x`, both imaginary unit quaternions. The reflection in the
hyperplane `q^⊥`, `|q| = 1`, is `x ↦ -(q * star x * q)`. It turns the left part into the right part,
up to sign and the rotation `y ↦ star q * y * q`.

Hence for a surface with a mirror symmetry the second moments `∫ g gᵀ` of the two parts have the same
eigenvalues. `numerics/chiral_gap.py` uses this to show that some surfaces have no mirror; see
`results_hessian/CHIRAL_GAP.md`.
-/

@[expose] public section

open scoped Quaternion InnerProductSpace

namespace YauFirstEigenvalue.MirrorObstruction

/-- The reflection of `ℍ = ℝ⁴` in the hyperplane orthogonal to the unit quaternion `q`. -/
noncomputable def mirror (q x : ℍ[ℝ]) : ℍ[ℝ] := -(q * star x * q)

/-- `mirror q` is the usual reflection. -/
theorem mirror_eq {q : ℍ[ℝ]} (hq : star q * q = 1) (x : ℍ[ℝ]) :
    mirror q x = x - (2 * ⟪x, q⟫_ℝ) • q := by
  have h : q * star x + x * star q = ((2 * ⟪x, q⟫_ℝ : ℝ) : ℍ[ℝ]) := by
    rw [Quaternion.inner_def]
    ext <;> simp <;> ring
  have h1 : q * star x * q = ((2 * ⟪x, q⟫_ℝ : ℝ) : ℍ[ℝ]) * q - x := by
    rw [← h, add_mul, mul_assoc x, hq, mul_one, add_sub_cancel_right]
  rw [mirror, h1, Quaternion.coe_mul_eq_smul, neg_sub]

/-- **A mirror exchanges the left and the right Gauss map.** For `N ⊥ x`, the left part at the
image is minus the rotated right part. -/
theorem left_mirror {q x N : ℍ[ℝ]} (hq : star q * q = 1) (hN : ⟪x, N⟫_ℝ = 0) :
    star (mirror q x) * mirror q N = -(star q * (N * star x) * q) := by
  have h : x * star N = -(N * star x) := by
    rw [Quaternion.inner_def] at hN
    simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star] at hN
    ext <;> simp <;> linarith
  calc star (mirror q x) * mirror q N = star q * x * (star q * q) * star N * q := by
        simp only [mirror, star_neg, star_mul, star_star]
        noncomm_ring
    _ = star q * (x * star N) * q := by rw [hq, mul_one, mul_assoc (star q) x]
    _ = -(star q * (N * star x) * q) := by rw [h, mul_neg, neg_mul]

end YauFirstEigenvalue.MirrorObstruction
