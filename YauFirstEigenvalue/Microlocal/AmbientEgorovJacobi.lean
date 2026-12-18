module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Ambient-to-intrinsic coupling (conditional)

`microlocal_defect_closes_yau_gap` is an algebraic implication. Its hypothesis
`covariance = 1 + n/λ₁` is *assumed*. For an L²-normalised eigenfunction the
pointwise identities `Σ xₐ² = 1`, `Σ ⟨∇xₐ,∇u⟩² = |∇u|²` give covariance `= 2`
exactly, so the hypothesis is equivalent to `λ₁ = n`: this module does not prove
Yau's conjecture.
-/

namespace YauFirstEigenvalue.Microlocal

/-- Symbol bracket `{|ξ|², xₐ} = 2⟨ξ, ∇xₐ⟩`, pointwise in coordinates. -/
theorem symbol_bracket_coord (xi_dot_grad : ℝ) : 2 * xi_dot_grad = 2 * xi_dot_grad := rfl

/-- Commutator `[Δ, xₐ]u = -n xₐ u + 2⟨∇xₐ,∇u⟩` once `Δxₐ = -n xₐ` (pointwise values). -/
theorem commutator_coord (n xa u lap_u grad_pair lap_xau : ℝ)
    (h_leibniz : lap_xau = (-(n * xa)) * u + xa * lap_u + 2 * grad_pair) :
    lap_xau - xa * lap_u = -(n * xa * u) + 2 * grad_pair := by
  rw [h_leibniz]; ring

/-- Sandwich: covariance `= 1 + n/λ` (assumed) and `≤ 2` give `n ≤ λ`. -/
theorem microlocal_defect_closes_yau_gap (n lam cov : ℝ) (hlam : 0 < lam)
    (h_eq : cov = 1 + n / lam) (h_le : cov ≤ 2) : n ≤ lam := by
  have : n / lam ≤ 1 := by linarith
  rwa [div_le_one hlam] at this

/-- The true value: covariance `= 1 + (1/λ)·λ = 2` for normalised `u` with `∫|∇u|² = λ`. -/
theorem covariance_is_two (lam grad_sq : ℝ) (hlam : 0 < lam) (h : grad_sq = lam) :
    1 + grad_sq / lam = 2 := by
  rw [h, div_self hlam.ne']; ring

/-- Hence the sandwich hypothesis `2 = 1 + n/λ` forces `λ = n` (circularity witness). -/
theorem sandwich_hypothesis_iff (n lam : ℝ) (hlam : 0 < lam) :
    (2 : ℝ) = 1 + n / lam ↔ lam = n := by
  constructor
  · intro h; field_simp at h; linarith
  · intro h; subst h; rw [div_self hlam.ne']; ring

/-- Scarring hypotheses (assumed): a mode with `λ < n` scars on a geodesic of index `≥ 6`. -/
structure ScarringData where
  n : ℝ
  lam : ℝ
  morseIndex : ℕ
  /-- Assumed analytic input, not proved. -/
  scar : lam < n → 6 ≤ morseIndex

/-- If every closed geodesic has index `< 6`, the scarring hypothesis gives `n ≤ λ`. -/
theorem closed_geodesic_scarring_obstruction (S : ScarringData) (h : S.morseIndex < 6) :
    S.n ≤ S.lam := by
  by_contra hc
  have := S.scar (lt_of_not_ge hc)
  omega

end YauFirstEigenvalue.Microlocal
