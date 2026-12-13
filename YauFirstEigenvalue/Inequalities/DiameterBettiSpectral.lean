module

public import Mathlib.Tactic

/-!
# Diameter, Betti Number and Spectral Bounds
Cheng diameter comparison and Bochner–Gallot–Meyer Betti vanishing for minimal
hypersurfaces `Σⁿ ⊂ S^{n+1}`. Analytic inputs (Cheng's comparison, Lichnerowicz, Myers,
Topping, the Bochner identity) are named hypotheses on real numbers; no axioms.

Note: `λ₁ ≤ n` alone does not force `D_int ≥ π`; Cheng's bound `λ₁ ≤ n(π/D)²` instead
gives `D ≤ π` from `λ₁ ≥ n`, and `D = π` once the Cheng maximal-diameter bound `D ≥ π` holds.
-/

namespace YauFirstEigenvalue.Inequalities.DiameterBetti

/-- Gauss equation lower bound: `|AX|² ≤ s|X|²` gives
`Ric(X,X) = (n-1)|X|² - |AX|² ≥ (n-1-s)|X|²`. -/
public theorem gauss_ricci_lower (n s X2 AX2 : ℝ) (hAX : AX2 ≤ s * X2) :
    (n - 1 - s) * X2 ≤ (n - 1) * X2 - AX2 := by
  nlinarith

/-- **Cheng diameter comparison.** With `D_ext ≤ D_int ≤ C|Σ|^{1/n}` (Frankel/Topping),
Cheng's bound `λ₁ ≤ n(π/D)²` and the Lichnerowicz bound `n ≤ λ₁` give `D_int ≤ π`;
with Cheng's maximal-diameter bound `π ≤ D_int` (Ric ≥ n-1) equality `D_int = π` holds,
the totally geodesic equator case, and `λ₁ = n`. -/
public theorem cheng_diameter_rigidity (n : ℕ) (hn : 1 ≤ n)
    (lambda1 Dext Dint C area_pow : ℝ) (hD : 0 < Dint)
    (h_ext : Dext ≤ Dint) (h_topping : Dint ≤ C * area_pow)
    (h_cheng : lambda1 ≤ n * (Real.pi / Dint) ^ 2) (h_lich : (n : ℝ) ≤ lambda1)
    (h_max : Real.pi ≤ Dint) :
    Dint = Real.pi ∧ Dext ≤ Real.pi ∧ Real.pi ≤ C * area_pow ∧ lambda1 = n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : (Real.pi / Dint) ^ 2 ≤ 1 := by
    have h1 : Real.pi / Dint ≤ 1 := (div_le_one hD).2 h_max
    have h0 : 0 ≤ Real.pi / Dint := div_nonneg Real.pi_pos.le hD.le
    nlinarith
  have hq1 : 1 ≤ (Real.pi / Dint) ^ 2 := by nlinarith
  have hsq : (Real.pi / Dint) ^ 2 = 1 := le_antisymm hq hq1
  have hlam : lambda1 = n := by nlinarith
  have hdiv : Real.pi / Dint = 1 := by
    have h0 : 0 ≤ Real.pi / Dint := div_nonneg Real.pi_pos.le hD.le
    nlinarith
  have hDeq : Dint = Real.pi := by
    field_simp at hdiv
    linarith
  exact ⟨hDeq, by linarith, by linarith, hlam⟩

/-- **Bochner–Gallot–Meyer vanishing.** For a harmonic 1-form `ω` with
`∫|∇ω|² + ∫Ric(ω,ω) = 0`, `∫|∇ω|² ≥ 0` and `∫Ric(ω,ω) ≥ (n-1-s)∫|ω|²` (Gauss bound with
`sup|A|² ≤ s`), if `s < n-1` then `∫|ω|² = 0`. Hence `b₁ ≥ 1` (a nonzero harmonic form)
forces `sup|A|² ≥ n-1`, e.g. the Clifford torus in `S³` (`|A|² = 2 ≥ 1`). -/
public theorem bochner_betti_threshold {Ω : Type*} (n : ℕ) (s : ℝ) (b1 : ℕ)
    (gradSq ric normSq : Ω → ℝ)
    (h_grad : ∀ ω, 0 ≤ gradSq ω) (h_norm : ∀ ω, 0 ≤ normSq ω)
    (h_ric : ∀ ω, ((n : ℝ) - 1 - s) * normSq ω ≤ ric ω)
    (h_bochner : ∀ ω, gradSq ω + ric ω = 0)
    (h_hodge : 1 ≤ b1 → ∃ ω, 0 < normSq ω) :
    ((s < (n : ℝ) - 1) → ∀ ω, normSq ω = 0) ∧ (1 ≤ b1 → (n : ℝ) - 1 ≤ s) := by
  have key : s < (n : ℝ) - 1 → ∀ ω, normSq ω = 0 := by
    intro hs ω
    have := h_ric ω; have := h_bochner ω; have := h_grad ω; have := h_norm ω
    nlinarith
  refine ⟨key, fun hb => ?_⟩
  by_contra hlt
  obtain ⟨ω, hω⟩ := h_hodge hb
  have := key (lt_of_not_ge hlt) ω
  linarith

end YauFirstEigenvalue.Inequalities.DiameterBetti
