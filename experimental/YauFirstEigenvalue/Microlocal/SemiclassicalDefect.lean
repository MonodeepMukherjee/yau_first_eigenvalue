module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Semiclassical defect measures (abstract interface)

A defect measure on `S*Σ` is modelled by its action on a finite family of test
symbols. Positivity, mass one and flow invariance (Egorov) are *structure fields*:
they are assumed analytic inputs, not proved here.
-/

namespace YauFirstEigenvalue.Microlocal

/-- Abstract defect functional `μ` on symbols indexed by `ι`, with Poisson bracket `{p, ·}`. -/
structure DefectMeasure (ι : Type) where
  μ : (ι → ℝ) → ℝ
  bracket : (ι → ℝ) → (ι → ℝ)
  linear_add : ∀ a b, μ (a + b) = μ a + μ b
  linear_smul : ∀ (c : ℝ) a, μ (c • a) = c * μ a
  positive : ∀ a, (∀ i, 0 ≤ a i) → 0 ≤ μ a
  mass_one : μ (fun _ => 1) = 1
  /-- Egorov / Liouville invariance: `∫ {p, a} dμ = 0` (assumed). -/
  egorov : ∀ a, μ (bracket a) = 0

variable {ι : Type} (D : DefectMeasure ι)

theorem defect_monotone (a b : ι → ℝ) (h : ∀ i, a i ≤ b i) : D.μ a ≤ D.μ b := by
  have hpos := D.positive (b - a) (fun i => by simp [sub_nonneg.mpr (h i)])
  have := D.linear_add a (b - a)
  simp only [add_sub_cancel] at this
  linarith

theorem defect_bounded (a : ι → ℝ) (C : ℝ) (h : ∀ i, a i ≤ C) : D.μ a ≤ C := by
  have hm := defect_monotone D a (C • fun _ => (1 : ℝ)) (fun i => by simpa using h i)
  rw [D.linear_smul, D.mass_one, mul_one] at hm
  exact hm

theorem defect_bracket_invariant (a b : ι → ℝ) (h : b = a + D.bracket a) : D.μ b = D.μ a := by
  rw [h, D.linear_add, D.egorov, add_zero]

end YauFirstEigenvalue.Microlocal
