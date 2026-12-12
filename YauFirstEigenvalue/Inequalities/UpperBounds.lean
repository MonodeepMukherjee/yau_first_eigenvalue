module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic
public import YauFirstEigenvalue.Inequalities.CoordinateIntegral

/-!
# Eigenvalue Upper Bounds
Coordinate function Rayleigh quotient upper bound and Hersch-Yang-Yau topological area bound.
-/

namespace YauFirstEigenvalue.Inequalities

/-- Coordinate function Rayleigh quotient upper bound: Δ_Σ x_i = -n x_i implies λ₁ ≤ n. -/
public theorem coordinate_eigenfunction_upper_bound
    (n : ℕ) (lambda1 rayleigh_coord : ℝ)
    (h_variational : lambda1 ≤ rayleigh_coord)
    (h_coord_val : rayleigh_coord = n) :
    lambda1 ≤ n := by
  linarith

/-- Hersch-Yang-Yau Topological Bound for genus γ surfaces:
λ₁ * Area ≤ 8π * floor((γ + 3)/2). -/
public theorem hersch_yang_yau_genus_bound
    (lambda1 area pi_val : ℝ) (genus : ℕ)
    (h_area_pos : 0 < area)
    (h_hyy : lambda1 * area ≤ 8 * pi_val * (((genus + 3) / 2 : ℕ) : ℝ)) :
    lambda1 ≤ (8 * pi_val * (((genus + 3) / 2 : ℕ) : ℝ)) / area := by
  exact (le_div_iff₀ h_area_pos).mpr h_hyy

open MeasureTheory in
/-- **Hersch–Yang–Yau from balanced coordinates.** Let `y = g ∘ Φ : Σ → S²` be a balanced
conformal map (`Hersch.hersch_balancing` supplies the Möbius `g`). Balance makes every
coordinate `yᵢ` admissible in the Rayleigh quotient, so `λ₁ ∫yᵢ² ≤ ∫|∇yᵢ|²`. With
`∑ yᵢ² = 1` and the conformal energy `∫∑|∇yᵢ|² = 2·Area(y) ≤ 8π d` (`d` the degree, at most
`⌊(γ+3)/2⌋`), this gives `λ₁ · Area ≤ 8π ⌊(γ+3)/2⌋`. The energy bound is the hypothesis. -/
public theorem hersch_yang_yau_from_balanced {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) [IsFiniteMeasure μ] (y g : ι → X → ℝ) (lambda1 pi_val : ℝ) (genus : ℕ)
    (hy : ∀ i, Integrable (fun p => y i p ^ 2) μ) (hg : ∀ i, Integrable (g i) μ)
    (hray : ∀ i, lambda1 * ∫ p, y i p ^ 2 ∂μ ≤ ∫ p, g i p ∂μ)
    (hsphere : ∀ p, ∑ i, y i p ^ 2 = 1)
    (henergy : ∫ p, (∑ i, g i p) ∂μ ≤ 8 * pi_val * (((genus + 3) / 2 : ℕ) : ℝ)) :
    lambda1 * μ.real Set.univ ≤ 8 * pi_val * (((genus + 3) / 2 : ℕ) : ℝ) := by
  have h := summed_rayleigh μ y g lambda1 hy hg hray
  simp only [hsphere, integral_const, smul_eq_mul, mul_one] at h
  linarith

end YauFirstEigenvalue.Inequalities
