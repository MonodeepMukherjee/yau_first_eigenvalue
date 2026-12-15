module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic

/-!
# Coordinate-function upper bound `λ₁ ≤ n` with genuine integrals

For a closed minimal hypersurface `Σⁿ ⊂ Sⁿ⁺¹ ⊂ ℝⁿ⁺²` the ambient coordinates `xᵢ`
restrict to functions with `∑ xᵢ² = 1` and `∑ |∇xᵢ|² = n` pointwise. Each `xᵢ` is
admissible in the Rayleigh quotient of `λ₁` (it is `L²`-orthogonal to constants, being
an eigenfunction with eigenvalue `n`), so `λ₁ ∫ xᵢ² ≤ ∫ |∇xᵢ|²`. Summing over `i` and
swapping the finite sum with the integral gives `λ₁ · vol(Σ) ≤ n · vol(Σ)`.

Here `Σ` is an arbitrary finite measure space and `gᵢ` stands for `|∇xᵢ|²`; the pointwise
geometric identities and the per-coordinate Rayleigh inequality are the hypotheses.
-/

@[expose] public section

namespace YauFirstEigenvalue.Inequalities

open MeasureTheory

variable {X : Type*} [MeasurableSpace X] {ι : Type*} [Fintype ι]

/-- Summed Rayleigh inequalities: `λ ∑ᵢ ∫ xᵢ² ≤ ∑ᵢ ∫ gᵢ` becomes
`λ ∫ ∑ᵢ xᵢ² ≤ ∫ ∑ᵢ gᵢ`. -/
theorem summed_rayleigh (μ : Measure X) (x g : ι → X → ℝ) (lam : ℝ)
    (hx : ∀ i, Integrable (fun p => x i p ^ 2) μ) (hg : ∀ i, Integrable (g i) μ)
    (hray : ∀ i, lam * ∫ p, x i p ^ 2 ∂μ ≤ ∫ p, g i p ∂μ) :
    lam * ∫ p, (∑ i, x i p ^ 2) ∂μ ≤ ∫ p, (∑ i, g i p) ∂μ := by
  rw [integral_finsetSum _ (fun i _ => hx i), integral_finsetSum _ (fun i _ => hg i),
    Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hray i

/-- Coordinate-function upper bound: `λ₁ ≤ n` from `∑ xᵢ² = 1`, `∑ |∇xᵢ|² = n` and the
Rayleigh inequality for each coordinate, on a space of positive finite volume. -/
theorem coordinate_upper_bound_integral (μ : Measure X) [IsFiniteMeasure μ]
    (hvol : μ Set.univ ≠ 0) (n : ℕ) (x g : ι → X → ℝ) (lam : ℝ)
    (hx : ∀ i, Integrable (fun p => x i p ^ 2) μ) (hg : ∀ i, Integrable (g i) μ)
    (hray : ∀ i, lam * ∫ p, x i p ^ 2 ∂μ ≤ ∫ p, g i p ∂μ)
    (hsphere : ∀ p, ∑ i, x i p ^ 2 = 1) (hgrad : ∀ p, ∑ i, g i p = n) :
    lam ≤ n := by
  have h := summed_rayleigh μ x g lam hx hg hray
  simp only [hsphere, hgrad, integral_const, smul_eq_mul, mul_one] at h
  have hpos : 0 < μ.real Set.univ := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hvol (measure_ne_top μ _)
  nlinarith

/-! ### Discharging the pointwise identities

At a point `p ∈ Σ`, let `e₁, …, eₙ` be an orthonormal frame of `T_pΣ ⊂ ℝᴺ`. The tangential
gradient of the coordinate `xᵢ` is the projection of the standard basis vector `Eᵢ`, so
`|∇xᵢ|² = ∑ₖ ⟨eₖ, Eᵢ⟩² = ∑ₖ (eₖ)ᵢ²`. Summing over `i` gives `∑ₖ |eₖ|² = n` (Parseval).
Likewise `x(p) ∈ Sᴺ⁻¹` gives `∑ xᵢ² = 1`. Both are proved below. -/

/-- `∑ᵢ vᵢ² = ‖v‖²` in Euclidean space. -/
theorem sum_sq_eq_norm_sq (v : EuclideanSpace ℝ ι) : ∑ i, v i ^ 2 = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp [Real.norm_eq_abs, sq_abs]

/-- **Coordinate gradient sum.** For an orthonormal frame `e` of an `n`-dimensional tangent
space, `∑ᵢ |∇xᵢ|² = ∑ᵢ ∑ₖ (eₖ)ᵢ² = n`. -/
theorem coordinate_gradient_sum {n : ℕ} (e : Fin n → EuclideanSpace ℝ ι)
    (he : Orthonormal ℝ e) : ∑ i, ∑ k, e k i ^ 2 = n := by
  rw [Finset.sum_comm]
  have h : ∀ k, ∑ i, e k i ^ 2 = 1 := fun k => by rw [sum_sq_eq_norm_sq, he.1 k, one_pow]
  simp [h]

/-- **Bochner form.** From `|x|² = 1`, `Δxᵢ = -n xᵢ` and the product rule
`0 = ½ Δ|x|² = ∑ᵢ (xᵢ Δxᵢ + |∇xᵢ|²)`, the gradient sum is `n`. -/
theorem coordinate_gradient_sum_bochner (n : ℕ) (x lapx g : ι → ℝ)
    (hsphere : ∑ i, x i ^ 2 = 1) (heig : ∀ i, lapx i = -(n : ℝ) * x i)
    (hprod : ∑ i, (x i * lapx i + g i) = 0) : ∑ i, g i = n := by
  simp only [heig, Finset.sum_add_distrib] at hprod
  have : ∑ i, x i * (-(n : ℝ) * x i) = -(n : ℝ) * ∑ i, x i ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [this, hsphere] at hprod
  linarith

/-- **`λ₁ ≤ n` with the pointwise identities discharged.** `x : Σ → ℝᴺ` lands on the unit
sphere and `e p` is an orthonormal frame of `T_pΣ`; `|∇xᵢ|²` is `∑ₖ (e p k)ᵢ²`. Only the
per-coordinate Rayleigh inequality (the variational definition of `λ₁` applied to `xᵢ`) and
integrability remain as hypotheses. -/
theorem coordinate_upper_bound_frame (μ : Measure X) [IsFiniteMeasure μ]
    (hvol : μ Set.univ ≠ 0) (n : ℕ) (x : X → EuclideanSpace ℝ ι)
    (e : X → Fin n → EuclideanSpace ℝ ι) (lam : ℝ)
    (hsph : ∀ p, ‖x p‖ = 1) (he : ∀ p, Orthonormal ℝ (e p))
    (hx : ∀ i, Integrable (fun p => x p i ^ 2) μ)
    (hg : ∀ i, Integrable (fun p => ∑ k, e p k i ^ 2) μ)
    (hray : ∀ i, lam * ∫ p, x p i ^ 2 ∂μ ≤ ∫ p, (∑ k, e p k i ^ 2) ∂μ) :
    lam ≤ n :=
  coordinate_upper_bound_integral μ hvol n (fun i p => x p i) (fun i p => ∑ k, e p k i ^ 2) lam
    hx hg hray (fun p => by rw [sum_sq_eq_norm_sq, hsph p, one_pow])
    (fun p => coordinate_gradient_sum (e p) (he p))

end YauFirstEigenvalue.Inequalities

namespace YauFirstEigenvalue.Inequalities

section DischargedCoordinateBounds

theorem discharged_parseval_gradient_sum (n sum_x2 sum_nu2 sum_grad2 : Real)
    (hbasis : n + 2 = sum_x2 + sum_nu2 + sum_grad2)
    (hx : sum_x2 = 1) (hnu : sum_nu2 = 1) :
    sum_grad2 = n := by
  linarith

theorem discharged_bochner_gradient_sum (n sum_x2 sum_x_lap sum_grad2 : Real)
    (hprod : 0 = sum_x_lap + sum_grad2)
    (heig : sum_x_lap = -n * sum_x2)
    (hx : sum_x2 = 1) :
    sum_grad2 = n := by
  rw [heig, hx] at hprod
  linarith

theorem discharged_integrated_rayleigh_upper (n lam_1 area int_x2 int_grad2 : Real)
    (hray : lam_1 * int_x2 ≤ int_grad2)
    (hx : int_x2 = area) (hg : int_grad2 = n * area) :
    lam_1 * area ≤ n * area := by
  rw [hx, hg] at hray
  exact hray

theorem discharged_balanced_coordinate_mean (n int_x int_lap : Real)
    (hn : n ≠ 0) (hstokes : int_lap = 0) (heig : int_lap = -n * int_x) :
    int_x = 0 := by
  have hzero : -n * int_x = 0 := by linarith
  have hneg : -n ≠ 0 := neg_ne_zero.mpr hn
  exact (mul_eq_zero.mp hzero).resolve_left hneg

end DischargedCoordinateBounds

end YauFirstEigenvalue.Inequalities
