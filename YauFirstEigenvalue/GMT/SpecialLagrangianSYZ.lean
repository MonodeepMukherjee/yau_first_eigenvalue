/-
Copyright (c) 2026 Monodeep Mukherjee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import YauFirstEigenvalue.GMT.CalibratedCones
public import YauFirstEigenvalue.CliffordSpectrum
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Tactic

/-!
# Special Lagrangian cones, McLean deformations and SYZ torus spectra

Cones `C(Σ) ⊂ ℂᵐ⁺¹` over Legendrian links `Σᵐ ⊂ S²ᵐ⁺¹`, with Kähler form `ω` and
`Ω = dz₁ ∧ ⋯ ∧ dz_{m+1}`. Pointwise linear algebra only; the analytic inputs are hypotheses.

* `sl_calibrated`: on a tangent plane `P` the value `Ω(P) ∈ ℂ` has `|Ω(P)| ≤ 1`, with
  `|Ω(P)| = 1` when `ω|_P = 0` (Harvey–Lawson, a structure field). Then
  `Re(e^{-iθ}Ω)(P) ≤ 1`, and `= 1` iff `P` is special Lagrangian with phase `θ`; with the
  Stokes flux identity this gives mass-minimality, and `Q ≥ 0` gives Morse index `0`.
* `mclean_nullity`: McLean's `V ↦ ι_V ω` identifies SL deformations with `ℋ¹(Σ)`; with the
  `SU(m+1)` Killing fields (independent of them), `dim ker L ≥ b₁(Σ) + d`. On the
  Harvey–Lawson torus `b₁(Tᵐ) = m`.
* `syz_fiber_gap`: in the flat product Fourier model of the SYZ fiber `Tᵐ` (each circle of
  squared radius `1/m`, as in `CliffordSpectrum`), mode `k ∈ ℤᵐ` has fiber eigenvalue
  `m |k|²`: invariant modes reduce to the base operator, nonzero modes have eigenvalue `≥ m`,
  with equality at unit modes. The exact Harvey–Lawson torus carries the `A_m` lattice metric;
  the product model is an explicit modelling choice.
-/

@[expose] public section

namespace YauFirstEigenvalue.GMT.SpecialLagrangian

open Complex

/-! ### Special Lagrangian calibration -/

/-- Pointwise data of a cone `C(Σ) ⊂ ℂᵐ⁺¹` at one oriented orthonormal tangent `(m+1)`-plane:
the size of `ω|_P` and the value `Ω(P)` of the holomorphic volume form. -/
structure SpecialLagrangianConeData (m : ℕ) where
  /-- Phase `θ` of the calibration `Re(e^{-iθ}Ω)`. -/
  θ : ℝ
  /-- Norm of the Kähler form restricted to the tangent plane. -/
  omegaRestr : ℝ
  /-- Value of `Ω = dz₁ ∧ ⋯ ∧ dz_{m+1}` on the tangent plane. -/
  Omega : ℂ
  /-- Hadamard / comass bound `|Ω(P)| ≤ 1`. -/
  comass : ‖Omega‖ ≤ 1
  /-- Harvey–Lawson: on a Lagrangian plane `|Ω(P)| = 1`. -/
  lagrangian_norm : omegaRestr = 0 → ‖Omega‖ = 1

variable {m : ℕ}

/-- The rotated value `e^{-iθ} Ω(P)`. -/
noncomputable def SpecialLagrangianConeData.rotated (D : SpecialLagrangianConeData m) : ℂ :=
  exp (((-D.θ : ℝ) : ℂ) * I) * D.Omega

theorem norm_rotated (D : SpecialLagrangianConeData m) : ‖D.rotated‖ = ‖D.Omega‖ := by
  unfold SpecialLagrangianConeData.rotated
  rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]

/-- Special Lagrangian conditions: `ω|_P = 0`, `Im(e^{-iθ}Ω)|_P = 0`, correct orientation. -/
def SpecialLagrangianConeData.IsSL (D : SpecialLagrangianConeData m) : Prop :=
  D.omegaRestr = 0 ∧ D.rotated.im = 0 ∧ 0 ≤ D.rotated.re

/-- **SL calibration.** `Re(e^{-iθ}Ω) ≤ 1` on every plane, with equality on SL planes; hence
the cone is mass-minimizing (Stokes: `M(C) = ∫_C φ = ∫_{C'} φ ≤ M(C')`) and a nonnegative
second variation has Morse index `0` (`CalibratedCones`). -/
theorem sl_calibrated (D : SpecialLagrangianConeData m) (hSL : D.IsSL)
    {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : LinearMap.BilinForm ℝ V)
    (hQ : ∀ x, 0 ≤ Q x x) (massC massC' fluxC fluxC' : ℝ)
    (hmC : massC = fluxC) (hstokes : fluxC = fluxC') (hcom : fluxC' ≤ massC') :
    D.rotated.re ≤ 1 ∧ D.rotated.re = 1 ∧ massC ≤ massC' ∧
      JacobiIndex.morseIndex Q = 0 := by
  obtain ⟨hω, him, hre⟩ := hSL
  have hle : D.rotated.re ≤ 1 :=
    (re_le_norm _).trans ((norm_rotated D).le.trans D.comass)
  have hn : ‖D.rotated‖ = 1 := (norm_rotated D).trans (D.lagrangian_norm hω)
  have hsq : ‖D.rotated‖ ^ 2 = D.rotated.re * D.rotated.re + D.rotated.im * D.rotated.im := by
    rw [← normSq_eq_norm_sq, normSq_apply]
  rw [hn, him] at hsq
  refine ⟨hle, by nlinarith, by linarith, ?_⟩
  exact Calibrated.morseIndex_eq_zero_of_nonneg Q hQ

/-! ### McLean deformations and Jacobi nullity -/

/-- **McLean nullity.** `A` (SL deformations, `≃ ℋ¹(Σ)` via `V ↦ ι_V ω`) and `B`
(`SU(m+1)` Killing fields, dimension `d`) are independent subspaces of `ker L`, so
`dim ker L ≥ b₁ + d`. On the Harvey–Lawson torus `b₁ = m`, and a mode of `L = Δ + |A|² + m`
with `Δ`-eigenvalue `λ = |A|² + m` is an exact zero mode. -/
theorem mclean_nullity {N H : Type*} [AddCommGroup N] [Module ℝ N] [FiniteDimensional ℝ N]
    [AddCommGroup H] [Module ℝ H] (kerL A B : Submodule ℝ N) (e : A ≃ₗ[ℝ] H) (b1 d : ℕ)
    (hH : Module.finrank ℝ H = b1) (hB : Module.finrank ℝ B = d) (hAK : A ≤ kerL)
    (hBK : B ≤ kerL) (hdisj : A ⊓ B = ⊥) (hTorus : b1 = m) (lam A2 : ℝ)
    (hmode : lam = A2 + m) :
    b1 + d ≤ Module.finrank ℝ kerL ∧ m + d ≤ Module.finrank ℝ kerL ∧ -lam + A2 + m = 0 := by
  have hA : Module.finrank ℝ A = b1 := e.finrank_eq.trans hH
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [hdisj, finrank_bot, add_zero, hA, hB] at hsum
  have hle : Module.finrank ℝ ↥(A ⊔ B) ≤ Module.finrank ℝ kerL :=
    Submodule.finrank_mono (sup_le hAK hBK)
  refine ⟨by omega, by omega, by linarith⟩

/-! ### SYZ fibration and Fourier modes -/

/-- Fiber eigenvalue of the Fourier mode `k ∈ ℤᵐ` on the product torus of `m` circles of
squared radius `1/m`: `m |k|²` (the `CliffordSpectrum` product structure). -/
noncomputable def fiberEigenvalue (m : ℕ) (k : Fin m → ℤ) : ℝ :=
  (m : ℝ) * ∑ i, ((k i : ℝ)) ^ 2

/-- A nonzero integer vector has `|k|² ≥ 1`. -/
theorem one_le_normSq {k : Fin m → ℤ} (hk : k ≠ 0) : 1 ≤ ∑ i, ((k i : ℝ)) ^ 2 := by
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra h
    push Not at h
    exact hk (funext h)
  have h1 : (1 : ℤ) ≤ (k i) ^ 2 := by nlinarith [Int.one_le_abs hi, sq_abs (k i)]
  have h1' : (1 : ℝ) ≤ ((k i : ℝ)) ^ 2 := by exact_mod_cast h1
  exact h1'.trans (Finset.single_le_sum (f := fun j => ((k j : ℝ)) ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i))

/-- **SYZ fiber gap.** For a submersion `Σ → B` with fiber `Tᵐ` whose spectrum splits as
`λ = λ_B + m|k|²` (hypothesis `hsplit`): invariant modes (`k = 0`) have `λ = λ_B`, the base
Hessian operator; nonzero modes have `λ ≥ m`; a unit mode has fiber eigenvalue exactly `m`. -/
theorem syz_fiber_gap (k : Fin m → ℤ) (lam lamB : ℝ) (hB : 0 ≤ lamB)
    (hsplit : lam = lamB + fiberEigenvalue m k) :
    (k = 0 → lam = lamB) ∧ (k ≠ 0 → (m : ℝ) ≤ lam) ∧
      (∀ i : Fin m, fiberEigenvalue m (Pi.single i 1) = m) := by
  refine ⟨fun h => by simp [hsplit, fiberEigenvalue, h], fun hk => ?_, fun i => ?_⟩
  · have := one_le_normSq hk
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [hsplit]
    unfold fiberEigenvalue
    nlinarith
  · unfold fiberEigenvalue
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj])
      (fun h => absurd (Finset.mem_univ i) h)]
    simp

end YauFirstEigenvalue.GMT.SpecialLagrangian
