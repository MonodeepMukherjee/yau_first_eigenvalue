/-
Copyright (c) 2026 Monodeep Mukherjee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Tactic
public import YauFirstEigenvalue.Inequalities.CheegerNodal
public import YauFirstEigenvalue.GMT.VarifoldMonotonicity

/-!
# Cheeger–Buser window and spherical Faber–Krahn bounds on nodal domains

* `cheeger_buser_window`: Cheeger `h²/4 ≤ λ₁` plus Buser `λ₁ ≤ C₁ √κ h + C₂ h²`
  (with `Ric_Σ ≥ -(n-1) κ g`, `κ = 1 + sup|A|²/(n-1)` from the Gauss equation; `κ` here
  denotes the curvature-bound magnitude) give, under `λ₁ = n`, the window
  `n / (C₁ √κ + 2 C₂ √n) ≤ h ≤ 2 √n`.
* `faber_krahn_nodal_half_sphere`: spherical Faber–Krahn `λ₁(U±) ≥ λ₁(B_{r(|U±|)})`, with the
  hemisphere `B_{π/2}` of volume `|Sⁿ|/2` and Dirichlet eigenvalue `n`, gives
  `min(|U₊|, |U₋|) ≥ |Sⁿ|/2` whenever `λ₁(Σ) ≤ n`.
* `faber_krahn_rigid_half`: in the Faber–Krahn equality case with `λ₁ = n`, both nodal
  domains have volume exactly `|Sⁿ|/2`.

Geometric inputs (Cheeger, Buser, Faber–Krahn, nodal matching) enter as hypotheses.
-/

namespace YauFirstEigenvalue.Inequalities

/-- Gauss-equation curvature constant `κ = 1 + sup|A|² / (n - 1)`. -/
public noncomputable def gaussKappa (n : ℕ) (supA : ℝ) : ℝ := 1 + supA / ((n : ℝ) - 1)

/-- **Two-sided Cheeger–Buser window.** If `λ₁ = n`, then `h ≤ 2 √n` and
`h ≥ n / (C₁ √κ + 2 C₂ √n) > 0`. -/
public theorem cheeger_buser_window (n : ℕ) (hn : 0 < n)
    (lambda1 h kappa C1 C2 : ℝ) (hh : 0 ≤ h) (hC1 : 0 ≤ C1) (hC2 : 0 < C2)
    (h_cheeger : h ^ 2 ≤ 4 * lambda1)
    (h_buser : lambda1 ≤ C1 * Real.sqrt kappa * h + C2 * h ^ 2)
    (h_yau : lambda1 = n) :
    h ≤ 2 * Real.sqrt n ∧
      0 < (n : ℝ) / (C1 * Real.sqrt kappa + 2 * C2 * Real.sqrt n) ∧
      (n : ℝ) / (C1 * Real.sqrt kappa + 2 * C2 * Real.sqrt n) ≤ h := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hs := Real.sqrt_pos.2 hnR
  have hss := Real.sq_sqrt hnR.le
  have hk := Real.sqrt_nonneg kappa
  have hlow := cheeger_lower_bound lambda1 h h_cheeger
  have hup : h ≤ 2 * Real.sqrt n := by
    nlinarith [sq_nonneg (h - 2 * Real.sqrt n)]
  have hD : 0 < C1 * Real.sqrt kappa + 2 * C2 * Real.sqrt n := by positivity
  refine ⟨hup, div_pos hnR hD, ?_⟩
  rw [div_le_iff₀ hD]
  have := mul_nonneg (mul_nonneg hC2.le hh) (sub_nonneg.2 hup)
  nlinarith

/-- **Faber–Krahn hemisphere threshold.** `ballEig v` is the first Dirichlet eigenvalue of the
geodesic ball of volume `v` in `Sⁿ` (strictly decreasing in `v`); the hemisphere has
`ballEig (|Sⁿ|/2) = n`. If `λ₁(Σ) ≤ n`, both nodal domains have volume `≥ |Sⁿ|/2`; moreover
`|Sⁿ| ≤ |Σ|` by monotonicity. -/
public theorem faber_krahn_nodal_half_sphere {n : ℕ} (C : GMT.StationaryConeData n)
    (ballEig : ℝ → ℝ) (hanti : StrictAnti ballEig)
    (hhemi : ballEig (C.areaS / 2) = n)
    (lambda1 lamP lamM volP volM : ℝ)
    (_hvol : volP + volM = C.areaSig)
    (hP : lambda1 = lamP) (hM : lambda1 = lamM)
    (hfkP : ballEig volP ≤ lamP) (hfkM : ballEig volM ≤ lamM)
    (hle : lambda1 ≤ n) :
    C.areaS / 2 ≤ min volP volM ∧ C.areaS ≤ C.areaSig ∧ C.areaS ≤ volP + volM := by
  have hPM := courant_nodal_domain_matching lambda1 lamP lamM hP hM
  have h1 : C.areaS / 2 ≤ volP := (hanti.le_iff_ge).1 (by linarith)
  have h2 : C.areaS / 2 ≤ volM := (hanti.le_iff_ge).1 (by linarith)
  have hS := GMT.area_ge_sphere C
  exact ⟨le_min h1 h2, hS, by linarith⟩

/-- **Faber–Krahn rigidity.** If `λ₁ = n` and Faber–Krahn is an equality on a nodal domain,
that domain has volume exactly `|Sⁿ|/2` (a hemisphere). -/
public theorem faber_krahn_rigid_half (n : ℕ) (areaS : ℝ)
    (ballEig : ℝ → ℝ) (hanti : StrictAnti ballEig)
    (hhemi : ballEig (areaS / 2) = n) (lambda1 vol : ℝ)
    (h_yau : lambda1 = n) (h_eq : ballEig vol = lambda1) :
    vol = areaS / 2 :=
  hanti.injective (by rw [h_eq, hhemi, h_yau])

end YauFirstEigenvalue.Inequalities
