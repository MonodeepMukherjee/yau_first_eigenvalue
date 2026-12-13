/-
Copyright (c) 2026 Monodeep Mukherjee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import YauFirstEigenvalue.Inequalities.GaussMapWillmore
public import YauFirstEigenvalue.Submanifold.SimonsTensor
public import Mathlib.Analysis.Complex.Basic

/-!
# Twistor lifts and harmonic maps of minimal surfaces in `S⁴`

Let `Σ² ⊂ S⁴` be an oriented minimal surface. In an adapted orthonormal frame
`e₁, e₂` (tangent), `e₃, e₄` (normal) the second fundamental form is `hᵅᵢⱼ`, `α ∈ {3, 4}`,
each `hᵅ` symmetric and traceless. Write `hᵅ = [[aₐ, bₐ], [bₐ, -aₐ]]` and
`φₐ = aₐ - i bₐ` for its Hopf component.

## What is proved

* **Twistor fibre** (`ocs_sq`, `ocs_skew`): for a quaternionic structure `I, J, K` (`QuatStr`,
  the fields of `Hyperkahler.HyperkahlerStr`) and a unit
  vector `(p, q, r)`, `pI + qJ + rK` is an orthogonal complex structure. This is the fibre
  `CP¹ ≅ S²` of the Penrose–Bryant fibration `CP³ → S⁴`.
* **Eells–Salamon** (`eells_salamon`): the vertical parts of `dJ₊`, `dJ₋` are
  `V± = φ₃ ± iφ₄`, the quartic Hopf differential is `Q = φ₃² + φ₄² = V₊V₋`, and
  `Σ` is superminimal (the curvature ellipse is a circle) iff `V₊ = 0 ∨ V₋ = 0`, i.e. iff one
  twistor lift is horizontal. `V₋ = 0` forces `K⊥ ≥ 0`, `V₊ = 0` forces `K⊥ ≤ 0`.
* **Ruh–Vilms** (`ruh_vilms`): by Codazzi the tension of the Gauss map,
  `τᵅₖ = ∑ᵢ hᵅᵢₖ,ᵢ`, equals `∇ₖ(tr hᵅ)`, so `τ = 0 ↔ ∇⊥H = 0`.
* **Gauss–Ricci decomposition** (`gauss_ricci`): `K = 1 - |A|²/2`, `|K⊥| ≤ |A|²/2 = 1 - K`,
  and in the superminimal case `K + |K⊥| = 1`. `K` is computed from `gaussR` of
  `SimonsTensor` and `gauss_curvature_minimal` of `GaussMapWillmore`.
* **Bryant area quantization** (`bryant_area`): if `K + K⊥ = 1` pointwise,
  `∫K = 2πχ`, `∫K⊥ = 2πχ⊥` and the twistor degree satisfies `2d = χ + χ⊥`, then
  `|Σ| = 4πd`, so `|Σ| ≥ 4π` for `d ≥ 1`, with equality iff `d = 1`.
  The Veronese sphere (`veronese_sphere`) has `K = 1/3`, `|A|² = 4/3`, `|Σ| = 12π`, `d = 3`.

## Corrections to the task statement

* `K + K⊥ = 1 - |A|²/2` is false in general: `K = 1 - |A|²/2` alone (Gauss), and
  `K + |K⊥| = 1` exactly on superminimal surfaces.
* Bryant's formula is `|Σ| = 4πd`, not `4π(d + g - 1)`; genus enters through `χ⊥ = 2d - χ`.
* The minimiser `|Σ| = 4π`, `d = 1` is the totally geodesic `S²` (`|A|² = 0`). The Veronese
  sphere has `|A|² = 4/3` and `|Σ| = 12π`; its image `ℝP²` has area `6π`.
* Only one of the two lifts is horizontal in general: superminimal iff `J₊` **or** `J₋` is.

## What is not proved

Gauss–Bonnet, the normal Euler number, and the Chern–Wolfson identification of
`deg J₊` with `(χ + χ⊥)/2` are hypotheses. The calculus of the twistor lift (that `V±` is its
vertical derivative) is encoded by the definitions, not derived from `CP³`.
-/

@[expose] public section

namespace YauFirstEigenvalue.Submanifold.Twistor

open MeasureTheory

/-! ## The twistor fibre `CP¹` of orthogonal complex structures -/

section Fibre

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- `T` is skew-adjoint (as `Hyperkahler.Skew`). -/
def Skew (T : E →ₗ[ℝ] E) : Prop := ∀ x y, ⟪T x, y⟫ = -⟪x, T y⟫

/-- Quaternionic structure `I, J, K` on `ℝ⁴`. The fields are those of
`Hyperkahler.HyperkahlerStr`; that module cannot be imported here because it transitively
imports `SpectralSandwich`, which imports this file. -/
structure QuatStr (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  I : E →ₗ[ℝ] E
  J : E →ₗ[ℝ] E
  K : E →ₗ[ℝ] E
  I_sq : ∀ x, I (I x) = -x
  J_sq : ∀ x, J (J x) = -x
  K_sq : ∀ x, K (K x) = -x
  IJ : ∀ x, I (J x) = K x
  JK : ∀ x, J (K x) = I x
  KI : ∀ x, K (I x) = J x
  I_skew : Skew I
  J_skew : Skew J
  K_skew : Skew K

/-- The complex structure `pI + qJ + rK` attached to `(p, q, r) ∈ S²`. -/
def ocs (H : QuatStr E) (p q r : ℝ) : E →ₗ[ℝ] E := p • H.I + q • H.J + r • H.K

theorem J_I (H : QuatStr E) (x : E) : H.J (H.I x) = -H.K x := by
  rw [← H.KI (H.I x), H.I_sq, map_neg]

theorem K_J (H : QuatStr E) (x : E) : H.K (H.J x) = -H.I x := by
  rw [← H.IJ (H.J x), H.J_sq, map_neg]

theorem I_K (H : QuatStr E) (x : E) : H.I (H.K x) = -H.J x := by
  rw [← H.JK (H.K x), H.K_sq, map_neg]

/-- **Twistor fibre.** For `p² + q² + r² = 1`, `(pI + qJ + rK)² = -1`. -/
theorem ocs_sq (H : QuatStr E) {p q r : ℝ} (hu : p ^ 2 + q ^ 2 + r ^ 2 = 1) (x : E) :
    ocs H p q r (ocs H p q r x) = -x := by
  simp only [ocs, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
    H.I_sq, H.J_sq, H.K_sq, H.IJ, H.JK, H.KI, J_I H, K_J H, I_K H]
  linear_combination (norm := module) (-hu) • x

/-- `pI + qJ + rK` is skew-adjoint, hence orthogonal once it squares to `-1`. -/
theorem ocs_skew (H : QuatStr E) (p q r : ℝ) : Skew (ocs H p q r) := by
  intro x y
  simp only [ocs, LinearMap.add_apply, LinearMap.smul_apply, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right, H.I_skew x y,
    H.J_skew x y, H.K_skew x y]
  ring

end Fibre

/-! ## Twistor lift data -/

/-- An oriented minimal surface in `S⁴` at a point: the second fundamental form `h α i j` in
an adapted frame (`α` normal, `i, j` tangent), together with the quaternionic structure of
`ℝ⁴` and the fibre points of the two twistor lifts `J₊, J₋ ∈ CP³`. -/
structure TwistorLiftData (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  H : QuatStr E
  h : Fin 2 → Fin 2 → Fin 2 → ℝ
  h_symm : ∀ α i j, h α i j = h α j i
  minimal : ∀ α, trace (h α) = 0
  up : Fin 3 → ℝ
  um : Fin 3 → ℝ
  up_unit : up 0 ^ 2 + up 1 ^ 2 + up 2 ^ 2 = 1
  um_unit : um 0 ^ 2 + um 1 ^ 2 + um 2 ^ 2 = 1

namespace TwistorLiftData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (T : TwistorLiftData E)

/-- The lift `J₊` (positive orientation of the normal plane). -/
def Jp : E →ₗ[ℝ] E := ocs T.H (T.up 0) (T.up 1) (T.up 2)

/-- The lift `J₋` (negative orientation of the normal plane). -/
def Jm : E →ₗ[ℝ] E := ocs T.H (T.um 0) (T.um 1) (T.um 2)

/-- Both lifts are orthogonal complex structures of `ℝ⁴`. -/
theorem lifts_ocs :
    (∀ x, T.Jp (T.Jp x) = -x) ∧ Skew T.Jp ∧ (∀ x, T.Jm (T.Jm x) = -x) ∧ Skew T.Jm :=
  ⟨ocs_sq T.H T.up_unit, ocs_skew T.H _ _ _, ocs_sq T.H T.um_unit, ocs_skew T.H _ _ _⟩

/-- Hopf component `φₐ = h α 0 0 - i h α 0 1`. -/
noncomputable def φ (α : Fin 2) : ℂ := ⟨T.h α 0 0, -T.h α 0 1⟩

/-- Vertical part of `dJ₊`. -/
noncomputable def Vp : ℂ := T.φ 0 + Complex.I * T.φ 1

/-- Vertical part of `dJ₋`. -/
noncomputable def Vm : ℂ := T.φ 0 - Complex.I * T.φ 1

/-- Quartic Hopf differential `Q = φ₃² + φ₄²`. -/
noncomputable def hopf : ℂ := T.φ 0 ^ 2 + T.φ 1 ^ 2

/-- Superminimal: the curvature ellipse is a circle, `|u| = |v|`, `u ⟂ v` with
`u = (h₃₁₁, h₄₁₁)`, `v = (h₃₁₂, h₄₁₂)`. -/
def Superminimal : Prop :=
  T.h 0 0 0 ^ 2 + T.h 1 0 0 ^ 2 = T.h 0 0 1 ^ 2 + T.h 1 0 1 ^ 2 ∧
    T.h 0 0 0 * T.h 0 0 1 + T.h 1 0 0 * T.h 1 0 1 = 0

/-- `|A|² = ∑ (hᵅᵢⱼ)²`. -/
def normSqA : ℝ := ∑ α, normSq (T.h α)

/-- Normal curvature `K⊥ = R⊥₃₄₁₂ = ∑ₖ (h₃₁ₖ h₄₂ₖ - h₄₁ₖ h₃₂ₖ)`. -/
def Kperp : ℝ := ∑ k, (T.h 0 0 k * T.h 1 1 k - T.h 1 0 k * T.h 0 1 k)

/-- Gauss curvature from the Gauss equation in `S⁴`, via `gaussR` of each normal direction. -/
def gaussK : ℝ := gaussR (T.h 0) 0 1 0 1 + gaussR (T.h 1) 0 1 0 1 - 1

theorem hopf_eq : T.hopf = T.Vp * T.Vm := by
  simp only [hopf, Vp, Vm]
  linear_combination (T.φ 1 ^ 2) * Complex.I_sq

theorem superminimal_iff_hopf : T.Superminimal ↔ T.hopf = 0 := by
  simp only [Superminimal, hopf, φ, Complex.ext_iff, pow_two, Complex.mul_re,
    Complex.mul_im, Complex.add_re, Complex.add_im, Complex.zero_re, Complex.zero_im]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> nlinarith
  · rintro ⟨h1, h2⟩; constructor <;> nlinarith

/-- **Eells–Salamon horizontality.** `Q = V₊ V₋`, and `Σ` is superminimal iff one twistor
lift is horizontal (`V₊ = 0` or `V₋ = 0`). -/
theorem eells_salamon :
    T.hopf = T.Vp * T.Vm ∧ (T.Superminimal ↔ T.Vp = 0 ∨ T.Vm = 0) := by
  refine ⟨T.hopf_eq, ?_⟩
  rw [superminimal_iff_hopf, hopf_eq, mul_eq_zero]

/-- Real form of `V₋ = 0`: `h₃₁₁ = h₄₁₂`, `h₄₁₁ = -h₃₁₂`. -/
theorem Vm_eq_zero_iff : T.Vm = 0 ↔ T.h 0 0 0 = T.h 1 0 1 ∧ T.h 1 0 0 = -T.h 0 0 1 := by
  simp only [Vm, φ, Complex.ext_iff, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

/-- Real form of `V₊ = 0`: `h₃₁₁ = -h₄₁₂`, `h₄₁₁ = h₃₁₂`. -/
theorem Vp_eq_zero_iff : T.Vp = 0 ↔ T.h 0 0 0 = -T.h 1 0 1 ∧ T.h 1 0 0 = T.h 0 0 1 := by
  simp only [Vp, φ, Complex.ext_iff, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

/-- Entries of a traceless symmetric `hᵅ`. -/
theorem h_entries (α : Fin 2) : T.h α 1 0 = T.h α 0 1 ∧ T.h α 1 1 = -T.h α 0 0 := by
  have hm := T.minimal α
  simp only [trace, Fin.sum_univ_two] at hm
  exact ⟨T.h_symm α 1 0, by linarith⟩

theorem normSqA_eq : T.normSqA =
    2 * (T.h 0 0 0 ^ 2 + T.h 0 0 1 ^ 2 + T.h 1 0 0 ^ 2 + T.h 1 0 1 ^ 2) := by
  obtain ⟨a1, a2⟩ := T.h_entries 0
  obtain ⟨b1, b2⟩ := T.h_entries 1
  simp only [normSqA, normSq, Fin.sum_univ_two, a1, a2, b1, b2]
  ring

theorem Kperp_eq : T.Kperp = 2 * (T.h 0 0 0 * T.h 1 0 1 - T.h 1 0 0 * T.h 0 0 1) := by
  obtain ⟨a1, a2⟩ := T.h_entries 0
  obtain ⟨b1, b2⟩ := T.h_entries 1
  simp only [Kperp, Fin.sum_univ_two, a1, a2, b1, b2]
  ring

/-- **Gauss–Ricci decomposition in `S⁴`.** `K = 1 - |A|²/2`, `|K⊥| ≤ |A|²/2`, and on a
superminimal point with `J₋` horizontal, `K + K⊥ = 1`; with `J₊` horizontal, `K - K⊥ = 1`. -/
theorem gauss_ricci :
    T.gaussK = 1 - T.normSqA / 2 ∧ |T.Kperp| ≤ T.normSqA / 2 ∧
      (T.Vm = 0 → T.gaussK + T.Kperp = 1 ∧ 0 ≤ T.Kperp) ∧
      (T.Vp = 0 → T.gaussK - T.Kperp = 1 ∧ T.Kperp ≤ 0) := by
  have hK : T.gaussK = 1 - T.normSqA / 2 := by
    have g0 := Inequalities.GaussMap.gauss_curvature_minimal (T.h 0) (T.h_symm 0) (T.minimal 0)
    have g1 := Inequalities.GaussMap.gauss_curvature_minimal (T.h 1) (T.h_symm 1) (T.minimal 1)
    simp only [gaussK, g0, g1, normSqA, Fin.sum_univ_two]
    ring
  rw [Vm_eq_zero_iff, Vp_eq_zero_iff, normSqA_eq, Kperp_eq] at *
  refine ⟨hK, abs_le.2 ⟨?_, ?_⟩, ?_, ?_⟩
  · nlinarith [sq_nonneg (T.h 0 0 0 + T.h 1 0 1), sq_nonneg (T.h 1 0 0 - T.h 0 0 1)]
  · nlinarith [sq_nonneg (T.h 0 0 0 - T.h 1 0 1), sq_nonneg (T.h 1 0 0 + T.h 0 0 1)]
  · rintro ⟨h1, h2⟩
    rw [hK, h1, h2]
    exact ⟨by ring, by nlinarith [sq_nonneg (T.h 1 0 1), sq_nonneg (T.h 0 0 1)]⟩
  · rintro ⟨h1, h2⟩
    rw [hK, h1, h2]
    exact ⟨by ring, by nlinarith [sq_nonneg (T.h 1 0 1), sq_nonneg (T.h 0 0 1)]⟩

end TwistorLiftData

/-! ## Ruh–Vilms: harmonicity of the Gauss map -/

/-- First covariant derivatives `hᵅᵢⱼ,ₖ` of the second fundamental form of `Σ² ⊂ S⁴`. -/
structure CodazziJet where
  h1 : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ
  symm : ∀ α i j k, h1 α i j k = h1 α j i k
  /-- Codazzi (the ambient `S⁴` has constant curvature): `hᵅᵢⱼ,ₖ = hᵅᵢₖ,ⱼ`. -/
  codazzi : ∀ α i j k, h1 α i j k = h1 α i k j

namespace CodazziJet

variable (C : CodazziJet)

/-- Tension of the Gauss map `Σ → Gr₂(ℝ⁵)`: `τᵅₖ = ∑ᵢ hᵅᵢₖ,ᵢ` (divergence of `II`). -/
def tension (α k : Fin 2) : ℝ := ∑ i, C.h1 α i k i

/-- Normal derivative of the mean curvature: `∇ₖ Hᵅ = ∇ₖ tr hᵅ = ∑ᵢ hᵅᵢᵢ,ₖ`. -/
def gradH (α k : Fin 2) : ℝ := trace fun i j => C.h1 α i j k

/-- **Ruh–Vilms.** `τ(γ) = ∇⊥H`; so the Gauss map is harmonic iff `H` is parallel, and in
particular minimal surfaces (`∇⊥H = 0`) have harmonic Gauss lifts. -/
theorem ruh_vilms :
    (∀ α k, C.tension α k = C.gradH α k) ∧
      ((∀ α k, C.tension α k = 0) ↔ ∀ α k, C.gradH α k = 0) := by
  have h : ∀ α k, C.tension α k = C.gradH α k := fun α k => by
    simp only [tension, gradH, trace]
    exact Finset.sum_congr rfl fun i _ => by rw [C.codazzi, C.symm]
  exact ⟨h, by simp only [h]⟩

end CodazziJet

/-! ## Bryant area quantization -/

section Bryant

variable {X : Type*} [MeasurableSpace X]

/-- **Bryant / Chern–Wolfson.** On a superminimal surface with `J₋` horizontal,
`K + K⊥ = 1`. With Gauss–Bonnet `∫K = 2πχ`, `∫K⊥ = 2πχ⊥` and the twistor degree
`2d = χ + χ⊥`, the area is `|Σ| = 4πd`, so `|Σ| ≥ 4π` when `d ≥ 1`, with equality iff
`d = 1`. -/
theorem bryant_area (μ : Measure X) [IsFiniteMeasure μ] (K Kp : X → ℝ) (χ χp d : ℝ)
    (hKi : Integrable K μ) (hKpi : Integrable Kp μ) (hpt : ∀ p, K p + Kp p = 1)
    (hGB : ∫ p, K p ∂μ = 2 * Real.pi * χ) (hN : ∫ p, Kp p ∂μ = 2 * Real.pi * χp)
    (hdeg : 2 * d = χ + χp) (hd : 1 ≤ d) :
    μ.real Set.univ = 4 * Real.pi * d ∧ 4 * Real.pi ≤ μ.real Set.univ ∧
      (μ.real Set.univ = 4 * Real.pi ↔ d = 1) := by
  have harea : μ.real Set.univ = 4 * Real.pi * d := by
    have h1 : ∫ p, (K p + Kp p) ∂μ = ∫ _p, (1 : ℝ) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall hpt)
    rw [integral_add hKi hKpi, hGB, hN, integral_const, smul_eq_mul, mul_one] at h1
    linear_combination -h1 - 2 * Real.pi * hdeg
  have hpi := Real.pi_pos
  refine ⟨harea, by rw [harea]; nlinarith, ?_⟩
  rw [harea]
  constructor
  · intro h; nlinarith
  · rintro rfl; ring

/-- **Veronese sphere.** Constant `K = 1/3` with `∫K = 4π` (`χ = 2`) gives `|Σ| = 12π`;
the Gauss equation gives `|A|² = 2(1 - K) = 4/3`; and `|Σ| = 4πd` gives `d = 3`. -/
theorem veronese_sphere (area normSqA d : ℝ) (hGB : area * (1 / 3) = 4 * Real.pi)
    (hGauss : (1 : ℝ) / 3 = 1 - normSqA / 2) (hBryant : area = 4 * Real.pi * d) :
    area = 12 * Real.pi ∧ normSqA = 4 / 3 ∧ d = 3 := by
  have hpi := Real.pi_pos
  have ha : area = 12 * Real.pi := by linarith
  refine ⟨ha, by linarith, ?_⟩
  rw [ha] at hBryant
  have : Real.pi * (d - 3) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · linarith

end Bryant

end YauFirstEigenvalue.Submanifold.Twistor
