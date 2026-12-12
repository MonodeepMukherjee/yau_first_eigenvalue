module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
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

end YauFirstEigenvalue.Inequalities
