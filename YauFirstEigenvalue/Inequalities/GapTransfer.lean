module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic

/-!
# Two ways to use a spectral gap for `λ₁` of a quotient surface

Let `Σⁿ → Sⁿ⁺¹` be minimal, invariant under a group `Γ`, and let `u` be an eigenfunction on `Σ/Γ`.

* `transfer`: the section `u x` has energy `λ + n` and is orthogonal to the position `x` and to its
  images `S x`, `S` skew. So if all sections with these orthogonality relations have energy `≥ ν`,
  then `λ ≥ ν - n`. For `2I`, and for all groups of left quaternions that span the quaternions, the
  matrices that commute with `Γ` have the form `c + S`, so `ν` is the next eigenvalue of the
  coordinate sector.
* `reilly_solved`, `reilly_cap`: in Reilly's identity a large gap has the wrong sign. If the
  extension `f` of `u` has Rayleigh quotient `≥ 168`, the part of the bound that is left without
  the Hessian defect is at most `1.0046`, for every choice of the parameter `κ`.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace YauFirstEigenvalue.GapTransfer

/-! ### Transfer of the gap -/

section Transfer

variable {ι T : Type*} [Fintype ι] [NormedAddCommGroup T] [InnerProductSpace ℝ T]

/-- `|∇(u x)|² = |∇u|² + n u²`, with `g = ∇u` and `w i = ∇xᵢ`. -/
theorem energy_mul (x : ι → ℝ) (w : ι → T) (g : T) (u n : ℝ) (h1 : ∑ i, x i ^ 2 = 1)
    (h2 : ∑ i, x i • w i = 0) (h3 : ∑ i, ‖w i‖ ^ 2 = n) :
    ∑ i, ‖x i • g + u • w i‖ ^ 2 = ‖g‖ ^ 2 + n * u ^ 2 := by
  have e : ∀ i, ‖x i • g + u • w i‖ ^ 2 =
      x i ^ 2 * ‖g‖ ^ 2 + 2 * u * ⟪g, x i • w i⟫_ℝ + u ^ 2 * ‖w i‖ ^ 2 := fun i => by
    rw [norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, inner_smul_left, inner_smul_right, inner_smul_right]
    simp only [conj_trivial]
    ring
  simp only [e, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← inner_sum]
  rw [h1, h2, h3, inner_zero_right]
  ring

/-- `⟨x, S x⟩ = 0` for a skew matrix. -/
theorem skew_form (S : ι → ι → ℝ) (hS : ∀ i j, S i j = -S j i) (x : ι → ℝ) :
    ∑ i, x i * ∑ j, S i j * x j = 0 := by
  have h : ∑ i, x i * ∑ j, S i j * x j = -∑ i, x i * ∑ j, S i j * x j := by
    calc ∑ i, x i * ∑ j, S i j * x j = ∑ i, ∑ j, x i * (S i j * x j) := by
          simp only [Finset.mul_sum]
      _ = ∑ j, ∑ i, x i * (S i j * x j) := Finset.sum_comm
      _ = -∑ j, x j * ∑ i, S j i * x i := by
          simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          rw [hS i j]
          ring
  linarith

variable {X : Type*} [MeasurableSpace X]

/-- **Gap transfer.** `x` is the position of a minimal immersion, `w i = ∇xᵢ`, `u` a function of
mean zero with energy `lam`, and `g = ∇u`. If the section `u x` satisfies the gap `ν` of the
sections orthogonal to `x` and to all `S x`, `S` skew, then `ν - n ≤ lam`. -/
theorem transfer (m : Measure X) (x : X → ι → ℝ) (w : X → ι → T) (u : X → ℝ) (g : X → T)
    (n lam ν : ℝ) (h1 : ∀ p, ∑ i, x p i ^ 2 = 1) (h2 : ∀ p, ∑ i, x p i • w p i = 0)
    (h3 : ∀ p, ∑ i, ‖w p i‖ ^ 2 = n) (hu : Integrable (fun p => u p ^ 2) m)
    (hg : Integrable (fun p => ‖g p‖ ^ 2) m) (hmean : ∫ p, u p ∂m = 0)
    (hpos : 0 < ∫ p, u p ^ 2 ∂m) (heig : ∫ p, ‖g p‖ ^ 2 ∂m = lam * ∫ p, u p ^ 2 ∂m)
    (hgap : (∀ (c : ℝ) (S : ι → ι → ℝ), (∀ i j, S i j = -S j i) →
        ∫ p, ∑ i, u p * x p i * (c * x p i + ∑ j, S i j * x p j) ∂m = 0) →
      ν * ∫ p, ∑ i, (u p * x p i) ^ 2 ∂m ≤ ∫ p, ∑ i, ‖x p i • g p + u p • w p i‖ ^ 2 ∂m) :
    ν - n ≤ lam := by
  have horth : ∀ (c : ℝ) (S : ι → ι → ℝ), (∀ i j, S i j = -S j i) →
      ∫ p, ∑ i, u p * x p i * (c * x p i + ∑ j, S i j * x p j) ∂m = 0 := by
    intro c S hS
    have e : ∀ p, ∑ i, u p * x p i * (c * x p i + ∑ j, S i j * x p j) = c * u p := fun p => by
      calc _ = c * u p * ∑ i, x p i ^ 2 + u p * ∑ i, x p i * ∑ j, S i j * x p j := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ = c * u p := by rw [h1, skew_form S hS]; ring
    simp only [e, integral_const_mul, hmean, mul_zero]
  have hG := hgap horth
  have e1 : ∀ p, ∑ i, (u p * x p i) ^ 2 = u p ^ 2 := fun p => by
    simp only [mul_pow, ← Finset.mul_sum, h1, mul_one]
  simp only [e1, fun p => energy_mul (x p) (w p) (g p) (u p) n (h1 p) (h2 p) (h3 p)] at hG
  rw [integral_add hg (hu.const_mul n), integral_const_mul, heig] at hG
  have : (ν - n) * ∫ p, u p ^ 2 ∂m ≤ lam * ∫ p, u p ^ 2 ∂m := by linarith
  exact le_of_mul_le_mul_right this hpos

end Transfer

/-! ### Reilly's identity -/

/-- Reilly's identity on both sides of `Σ² ⊂ M³` with `Ric = 2`, for `f` with `f = u` on `Σ` and
`-Δ f = κ f` off `Σ`, solved for the eigenvalue. `B = ∫ f²`, `D = ∫ |∇f|²`, and
`T = ∫ |∇²f + (κ/3) f g|²` is the Hessian defect. -/
theorem reilly_solved {lam κ B D T : ℝ} (hJ : 0 < D - κ * B)
    (h : 2 * lam * (D - κ * B) = 2 * D - 2 / 3 * κ ^ 2 * B + T) :
    lam = 1 + (κ * (1 - κ / 3) * B) / (D - κ * B) + T / (2 * (D - κ * B)) := by
  field_simp
  linear_combination 3 * h

/-- **The gap has the wrong sign.** If `f` has Rayleigh quotient `D / B ≥ Q`, the term without `T`
is at most `c`, for every `κ`, as soon as `(3 + 3c)² ≤ 12 c Q`. -/
theorem reilly_cap {κ B D Q c : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B) (hQ : Q * B ≤ D)
    (hJ : 0 < D - κ * B) (hcQ : (3 + 3 * c) ^ 2 ≤ 12 * c * Q) :
    (κ * (1 - κ / 3) * B) / (D - κ * B) ≤ c := by
  rw [div_le_iff₀ hJ]
  have h1 : 0 ≤ κ ^ 2 - (3 + 3 * c) * κ + 3 * c * Q := by
    nlinarith [sq_nonneg (2 * κ - (3 + 3 * c))]
  nlinarith [mul_nonneg h1 hB, mul_le_mul_of_nonneg_left hQ hc]

/-- With the gap `168` of the Poincaré sphere, all but `0.0046` of `λ - 1` is Hessian defect. -/
theorem reilly_poincare {lam κ B D T : ℝ} (hB : 0 ≤ B) (hQ : 168 * B ≤ D)
    (hJ : 0 < D - κ * B) (h : 2 * lam * (D - κ * B) = 2 * D - 2 / 3 * κ ^ 2 * B + T) :
    lam - 1.0046 ≤ T / (2 * (D - κ * B)) := by
  have h1 := reilly_solved hJ h
  have h2 := reilly_cap (c := 0.0046) (by norm_num) hB hQ hJ (by norm_num)
  linarith

end YauFirstEigenvalue.GapTransfer
