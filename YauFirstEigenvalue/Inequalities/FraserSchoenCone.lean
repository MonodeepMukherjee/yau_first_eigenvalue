/-
Copyright (c) 2026 Monodeep Mukherjee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import YauFirstEigenvalue.Inequalities.JacobiIndexCount
public import YauFirstEigenvalue.GMT.VarifoldMonotonicity
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic

/-!
# Fraser–Schoen: the cone `C(Σ) ⊂ Bⁿ⁺²`, Steklov eigenvalues and free-boundary rigidity

For a closed minimal `Σⁿ ⊂ Sⁿ⁺¹` the radial cone `C(Σ) = {r x : x ∈ Σ, 0 < r ≤ 1}` (the
truncation of the stationary cone of `GMT/VarifoldMonotonicity`) carries `g_C = dr² + r² g_Σ`,
is free-boundary minimal in `Bⁿ⁺²`, and has `∂C(Σ) = Σ`. Its Laplacian in polar form is
`Δ_C f = ∂²_r f + (n/r) ∂_r f + r⁻² Δ_Σ f` (`coneLap`).

What is proved:

* `coneLap_rpow`: `Δ_C(r^α u) = r^(α-2) (α(α+n-1) u + Δ_Σ u)`, with genuine derivatives of
  `r ↦ r^α`; `coneLap_rpow_eq_zero_iff`: harmonicity iff `Δ_Σ u + α(α+n-1) u = 0`.
* `steklov_normal_derivative`: `∂_r (r^α)|_{r=1} = α`, so a homogeneous harmonic extension is a
  Steklov eigenfunction with `σ = α`.
* `steklovOf`, `steklovOf_quadratic`, `eq_steklovOf_iff`: the bijection
  `λ = σ(σ+n-1) ⇔ σ = (-(n-1) + √((n-1)² + 4λ))/2` for `σ ≥ 0`.
* `fraser_schoen_yau_iff_steklov_one`, `..._ge_iff_...`: `λ₁ = n ⇔ σ₁ = 1`, `λ₁ ≥ n ⇔ σ₁ ≥ 1`;
  `choi_wang_steklov`: Choi–Wang `λ₁ ≥ n/2` becomes `σ₁ ≥ σ(n/2)`.
* `coord_cone_harmonic`, `steklov_le_one_of_coordinates`: `r xₐ` is harmonic with `σ = 1`, so
  `σ₁ ≤ 1`, hence `λ₁ ≤ n`.
* `fs_energy_length`, `fs_energy_ge`, `fs_energy_eq_iff`: the Fraser–Schoen energy identity
  `∑ₐ ∫|∇uₐ|² = σ₁ |∂M|` for first Steklov eigenfunctions with `∑ uₐ² = 1` on `∂M`, and the
  lower bound with equality iff every `uₐ` attains the Rayleigh quotient.
* `critical_catenoid_exists`: the critical catenoid parameter, a root of `t sinh t = cosh t`
  (`coth t₀ = t₀`) in `(1, 2)` (intermediate value theorem).
* `fb_minimal_unstable_constant`, `one_le_fbIndex`: `Q_FB(1,1) = -∫|A|² - |∂M| < 0`, so the
  free-boundary Morse index (as in `JacobiIndexCount`) is `≥ 1`.
* `support_function_null`, `support_functions_in_kernel`: a normal field `φ` with
  `Δφ + |A|²φ = 0` and `∂_η φ = φ` on `∂M` is in the kernel of `Q_FB`.

  **Correction to the task statement.** Translation support functions `⟨v, ν⟩` do **not** in
  general satisfy `∂_η φ = φ` on `∂M ⊂ S^{N-1}` (for the critical catenoid the residual is
  `≈ 0.47` for `e₃`, see `numerics/fraser_schoen_cone.py`), so they are not Jacobi fields of the
  free-boundary problem. The rotation fields `⟨K x, ν⟩` (`K` skew) are: they come from
  isometries of `Bᴺ`. The kernel theorems are stated for any family meeting the hypotheses.

What is a **hypothesis**: the polar formula for `Δ_C` (taken as the definition of `coneLap`);
that the Steklov spectrum of `C(Σ)` is exhausted by homogeneous harmonic extensions (separation
of variables, `σ₁ = steklovOf n λ₁`); Green's formula for each Steklov eigenfunction; the
integration by parts behind `Q_FB(⟨v,ν⟩, ψ) = 0`. The conformality of the extremal map and the
equivalence with branched free-boundary minimal immersions are **not** formalized.
-/

@[expose] public section

namespace YauFirstEigenvalue.FraserSchoen

open MeasureTheory

/-! ### 1. Polar separation on the cone -/

/-- Cone Laplacian of `f(r) u(x)` in polar form on `C(Σⁿ)` (dimension `n + 1`):
`f''(r) u + (n/r) f'(r) u + f(r) r⁻² Δ_Σ u`, at a point where `u = u` and `Δ_Σ u = Δu`. -/
noncomputable def coneLap (n : ℕ) (f : ℝ → ℝ) (u Δu r : ℝ) : ℝ :=
  deriv (deriv f) r * u + ((n : ℝ) / r) * deriv f r * u + f r / r ^ 2 * Δu

lemma deriv_rpow (α : ℝ) : deriv (fun s : ℝ => s ^ α) = fun s => α * s ^ (α - 1) := by
  funext s; exact Real.deriv_rpow_const s α

lemma deriv2_rpow (α r : ℝ) (hr : 0 < r) :
    deriv (deriv (fun s : ℝ => s ^ α)) r = α * ((α - 1) * r ^ (α - 2)) := by
  rw [deriv_rpow]
  have h := (Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl hr.ne')).const_mul α
  rw [h.deriv]; congr 3; ring

/-- **Polar separation.** `Δ_C (r^α u) = r^(α-2) (α(α+n-1) u + Δ_Σ u)`. -/
theorem coneLap_rpow (n : ℕ) (α u Δu r : ℝ) (hr : 0 < r) :
    coneLap n (fun s => s ^ α) u Δu r =
      r ^ (α - 2) * (α * (α + n - 1) * u + Δu) := by
  unfold coneLap
  rw [deriv2_rpow α r hr, deriv_rpow]
  beta_reduce
  have h1 : r ^ (α - 1) = r ^ (α - 2) * r := by
    rw [← Real.rpow_add_one hr.ne']; congr 1; ring
  have h2 : r ^ α = r ^ (α - 2) * r ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr]; congr 1; push_cast; ring
  rw [h1, h2]
  have hr0 : r ≠ 0 := hr.ne'
  field_simp
  ring

/-- **Harmonicity.** `r^α u` is harmonic on `C(Σ)` iff `Δ_Σ u + α(α+n-1) u = 0`. -/
theorem coneLap_rpow_eq_zero_iff (n : ℕ) (α u Δu r : ℝ) (hr : 0 < r) :
    coneLap n (fun s => s ^ α) u Δu r = 0 ↔ Δu + α * (α + n - 1) * u = 0 := by
  rw [coneLap_rpow n α u Δu r hr, mul_eq_zero]
  have : r ^ (α - 2) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  constructor
  · rintro (h | h)
    · exact absurd h this
    · linarith
  · intro h; right; linarith

/-! ### 2. Steklov eigenvalues -/

/-- **Steklov condition.** The outward conormal on `Σ = {r = 1}` is `∂_r`, and
`∂_r (r^α u)|_{r=1} = α u`. -/
theorem steklov_normal_derivative (α u : ℝ) :
    deriv (fun s : ℝ => s ^ α * u) 1 = α * u := by
  have h := (Real.hasDerivAt_rpow_const (p := α) (x := 1) (Or.inl one_ne_zero)).mul_const u
  rw [h.deriv]; simp

/-- The Steklov eigenvalue of `C(Σ)` attached to a Laplace eigenvalue `λ` of `Σⁿ`. -/
noncomputable def steklovOf (n : ℕ) (lam : ℝ) : ℝ :=
  (-((n : ℝ) - 1) + Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * lam)) / 2

theorem steklovOf_quadratic (n : ℕ) (lam : ℝ) (h : 0 ≤ ((n : ℝ) - 1) ^ 2 + 4 * lam) :
    steklovOf n lam * (steklovOf n lam + n - 1) = lam := by
  unfold steklovOf
  have hs := Real.sq_sqrt h
  nlinarith [hs]

theorem steklovOf_ge (n : ℕ) (lam : ℝ) : -((n : ℝ) - 1) / 2 ≤ steklovOf n lam := by
  unfold steklovOf
  have := Real.sqrt_nonneg (((n : ℝ) - 1) ^ 2 + 4 * lam)
  linarith

/-- **Spectral bijection.** For `σ ≥ 0`, `λ = σ(σ+n-1)` iff `σ = steklovOf n λ`. -/
theorem eq_steklovOf_iff (n : ℕ) (hn : 1 ≤ n) (lam σ : ℝ) (hlam : 0 ≤ lam) (hσ : 0 ≤ σ) :
    lam = σ * (σ + n - 1) ↔ σ = steklovOf n lam := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · intro h
    unfold steklovOf
    have hsq : ((n : ℝ) - 1) ^ 2 + 4 * lam = (2 * σ + n - 1) ^ 2 := by rw [h]; ring
    rw [hsq, Real.sqrt_sq (by linarith)]
    ring
  · intro h
    rw [h, steklovOf_quadratic n lam (by positivity)]

/-- Key factorization: `λ - n = (σ - 1)(σ + n)` for `σ = steklovOf n λ`. -/
theorem sub_eq_mul (n : ℕ) (lam : ℝ) (h : 0 ≤ ((n : ℝ) - 1) ^ 2 + 4 * lam) :
    lam - n = (steklovOf n lam - 1) * (steklovOf n lam + n) := by
  have := steklovOf_quadratic n lam h
  nlinarith [this]

lemma steklov_add_pos (n : ℕ) (lam : ℝ) : 0 < steklovOf n lam + n := by
  have := steklovOf_ge n lam
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- **Fraser–Schoen / Yau.** With `σ₁(C(Σ)) = steklovOf n λ₁` and `λ₁ > 0`:
`λ₁(Σ) = n ⇔ σ₁(C(Σ)) = 1`. -/
theorem fraser_schoen_yau_iff_steklov_one (n : ℕ) (lam1 sigma1 : ℝ) (hlam : 0 < lam1)
    (hsep : sigma1 = steklovOf n lam1) : lam1 = n ↔ sigma1 = 1 := by
  have hD : 0 ≤ ((n : ℝ) - 1) ^ 2 + 4 * lam1 := by positivity
  have hf := sub_eq_mul n lam1 hD
  have hp := steklov_add_pos n lam1
  subst hsep
  constructor
  · intro h
    have : (steklovOf n lam1 - 1) * (steklovOf n lam1 + n) = 0 := by rw [← hf, h]; ring
    rcases mul_eq_zero.mp this with h' | h'
    · linarith
    · linarith
  · intro h; rw [h] at hf; linarith

/-- `λ₁(Σ) ≥ n ⇔ σ₁(C(Σ)) ≥ 1`. -/
theorem fraser_schoen_yau_ge_iff_steklov_ge_one (n : ℕ) (lam1 sigma1 : ℝ) (hlam : 0 < lam1)
    (hsep : sigma1 = steklovOf n lam1) : (n : ℝ) ≤ lam1 ↔ 1 ≤ sigma1 := by
  have hD : 0 ≤ ((n : ℝ) - 1) ^ 2 + 4 * lam1 := by positivity
  have hf := sub_eq_mul n lam1 hD
  have hp := steklov_add_pos n lam1
  subst hsep
  constructor
  · intro h
    by_contra hc
    have hc := not_le.mp hc
    have : (steklovOf n lam1 - 1) * (steklovOf n lam1 + n) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) hp
    linarith
  · intro h
    have : 0 ≤ (steklovOf n lam1 - 1) * (steklovOf n lam1 + n) :=
      mul_nonneg (by linarith) hp.le
    linarith

/-- `steklovOf n` is monotone in `λ`. -/
theorem steklovOf_mono (n : ℕ) {a b : ℝ} (hab : a ≤ b) : steklovOf n a ≤ steklovOf n b := by
  unfold steklovOf
  have := Real.sqrt_le_sqrt
    (by linarith : ((n : ℝ) - 1) ^ 2 + 4 * a ≤ ((n : ℝ) - 1) ^ 2 + 4 * b)
  linarith

/-- **Choi–Wang translated.** `λ₁ ≥ n/2` gives `σ₁(C(Σ)) ≥ steklovOf n (n/2)`. -/
theorem choi_wang_steklov (n : ℕ) (lam1 sigma1 : ℝ) (hsep : sigma1 = steklovOf n lam1)
    (hcw : (n : ℝ) / 2 ≤ lam1) : steklovOf n ((n : ℝ) / 2) ≤ sigma1 :=
  hsep ▸ steklovOf_mono n hcw

theorem steklovOf_n (n : ℕ) : steklovOf n n = 1 := by
  unfold steklovOf
  have : ((n : ℝ) - 1) ^ 2 + 4 * n = ((n : ℝ) + 1) ^ 2 := by ring
  rw [this, Real.sqrt_sq (by positivity)]; ring

/-- **Coordinates.** `r xₐ` is harmonic on `C(Σ)` (since `Δ_Σ xₐ = -n xₐ`) and is a Steklov
eigenfunction with `σ = 1`. -/
theorem coord_cone_harmonic (n : ℕ) (xa r : ℝ) (hr : 0 < r) :
    coneLap n (fun s => s ^ (1 : ℝ)) xa (-(n : ℝ) * xa) r = 0 ∧
      deriv (fun s : ℝ => s ^ (1 : ℝ) * xa) 1 = 1 * xa := by
  refine ⟨(coneLap_rpow_eq_zero_iff n 1 xa _ r hr).mpr (by ring), ?_⟩
  exact steklov_normal_derivative 1 xa

/-- **`σ₁ ≤ 1` and `λ₁ ≤ n`.** If `σ₁` is at most every positive Steklov eigenvalue and the
coordinate extensions give one at `σ = 1`, then `σ₁ ≤ 1`, hence `λ₁ ≤ n`. -/
theorem steklov_le_one_of_coordinates (n : ℕ) (IsSteklov : ℝ → Prop)
    (lam1 sigma1 : ℝ) (hlam : 0 < lam1) (hsep : sigma1 = steklovOf n lam1)
    (hmin : ∀ σ, 0 < σ → IsSteklov σ → sigma1 ≤ σ)
    (hcoord : IsSteklov 1) : sigma1 ≤ 1 ∧ lam1 ≤ n := by
  have h1 := hmin 1 one_pos hcoord
  refine ⟨h1, ?_⟩
  have hD : 0 ≤ ((n : ℝ) - 1) ^ 2 + 4 * lam1 := by positivity
  have hf := sub_eq_mul n lam1 hD
  have hp := steklov_add_pos n lam1
  subst hsep
  have : (steklovOf n lam1 - 1) * (steklovOf n lam1 + n) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hp.le
  linarith

/-! ### 3. Fraser–Schoen extremal energy -/

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {ι : Type*} [Fintype ι]

/-- **Energy–length identity.** `μ` is area on `M`, `ν` is length on `∂M`, `G a` stands for
`|∇uₐ|²` and `b a` for the trace `uₐ|_{∂M}`. Green's formula for each Steklov eigenfunction
(`∫_M |∇uₐ|² = σ ∫_{∂M} uₐ²`) and `∑ uₐ² = 1` on `∂M` give `∑ₐ ∫|∇uₐ|² = σ |∂M|`. -/
theorem fs_energy_length (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure ν]
    (G : ι → X → ℝ) (b : ι → Y → ℝ) (σ : ℝ)
    (hG : ∀ a, Integrable (G a) μ) (hb : ∀ a, Integrable (fun y => b a y ^ 2) ν)
    (hgreen : ∀ a, ∫ x, G a x ∂μ = σ * ∫ y, b a y ^ 2 ∂ν)
    (hsphere : ∀ y, ∑ a, b a y ^ 2 = 1) :
    ∫ x, (∑ a, G a x) ∂μ = σ * ν.real Set.univ := by
  rw [integral_finsetSum _ (fun a _ => hG a)]
  have : ∫ y, (∑ a, b a y ^ 2) ∂ν = ν.real Set.univ := by simp [hsphere]
  rw [← this, integral_finsetSum _ (fun a _ => hb a), Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => hgreen a

/-- **Extremal lower bound.** If each `uₐ` (mean zero on `∂M`) satisfies the Rayleigh bound
`σ₁ ∫_{∂M} uₐ² ≤ ∫_M |∇uₐ|²` and `∑ uₐ² = 1` on `∂M`, then `∑ₐ ∫|∇uₐ|² ≥ σ₁ |∂M|`. -/
theorem fs_energy_ge (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure ν]
    (G : ι → X → ℝ) (b : ι → Y → ℝ) (σ1 : ℝ)
    (hG : ∀ a, Integrable (G a) μ) (hb : ∀ a, Integrable (fun y => b a y ^ 2) ν)
    (hray : ∀ a, σ1 * ∫ y, b a y ^ 2 ∂ν ≤ ∫ x, G a x ∂μ)
    (hsphere : ∀ y, ∑ a, b a y ^ 2 = 1) :
    σ1 * ν.real Set.univ ≤ ∫ x, (∑ a, G a x) ∂μ := by
  rw [integral_finsetSum _ (fun a _ => hG a)]
  have : ∫ y, (∑ a, b a y ^ 2) ∂ν = ν.real Set.univ := by simp [hsphere]
  rw [← this, integral_finsetSum _ (fun a _ => hb a), Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => hray a

/-- **Equality case.** Equality in `fs_energy_ge` holds iff every `uₐ` attains the Rayleigh
quotient, i.e. is a first Steklov eigenfunction. -/
theorem fs_energy_eq_iff (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure ν]
    (G : ι → X → ℝ) (b : ι → Y → ℝ) (σ1 : ℝ)
    (hG : ∀ a, Integrable (G a) μ) (hb : ∀ a, Integrable (fun y => b a y ^ 2) ν)
    (hray : ∀ a, σ1 * ∫ y, b a y ^ 2 ∂ν ≤ ∫ x, G a x ∂μ)
    (hsphere : ∀ y, ∑ a, b a y ^ 2 = 1) :
    ∫ x, (∑ a, G a x) ∂μ = σ1 * ν.real Set.univ ↔
      ∀ a, ∫ x, G a x ∂μ = σ1 * ∫ y, b a y ^ 2 ∂ν := by
  constructor
  · intro h
    rw [integral_finsetSum _ (fun a _ => hG a)] at h
    have hs : ∫ y, (∑ a, b a y ^ 2) ∂ν = ν.real Set.univ := by simp [hsphere]
    rw [← hs, integral_finsetSum _ (fun a _ => hb a), Finset.mul_sum] at h
    have h0 : ∑ a, (∫ x, G a x ∂μ - σ1 * ∫ y, b a y ^ 2 ∂ν) = 0 := by
      rw [Finset.sum_sub_distrib, h, sub_self]
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ => sub_nonneg.mpr (hray a))).mp h0
    intro a; linarith [hz a (Finset.mem_univ a)]
  · intro h; exact fs_energy_length μ ν G b σ1 hG hb h hsphere

/-- **`n = 2`.** For `Σ² ⊂ S³`, `λ₁ = 2 ⇔ σ₁(C(Σ) ⊂ B⁴) = 1`. -/
theorem steklov_two (lam1 : ℝ) (hlam : 0 < lam1) :
    lam1 = 2 ↔ steklovOf 2 lam1 = 1 := by
  exact_mod_cast fraser_schoen_yau_iff_steklov_one 2 lam1 _ hlam rfl

/-- **Critical catenoid.** There is `t₀ ∈ (1, 2)` with `t₀ sinh t₀ = cosh t₀` (`coth t₀ = t₀`);
the critical catenoid in `B³` is the catenoid rescaled by `t₀ cosh t₀`, with `σ₁ = 1`. -/
theorem critical_catenoid_exists :
    ∃ t ∈ Set.Icc (1 : ℝ) 2, t * Real.sinh t - Real.cosh t = 0 := by
  have hc : ContinuousOn (fun t => t * Real.sinh t - Real.cosh t) (Set.Icc 1 2) :=
    ((continuous_id.mul Real.continuous_sinh).sub Real.continuous_cosh).continuousOn
  have h1 : (1 : ℝ) * Real.sinh 1 - Real.cosh 1 ≤ 0 := by
    rw [one_mul, Real.sinh_eq, Real.cosh_eq]
    have := Real.exp_pos (-1); linarith
  have h2 : 0 ≤ (2 : ℝ) * Real.sinh 2 - Real.cosh 2 := by
    rw [Real.sinh_eq, Real.cosh_eq]
    have e4 : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    have hm : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; simp
    have hp := Real.exp_pos 2
    have hq := Real.exp_pos (-2)
    have h4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    nlinarith
  exact intermediate_value_Icc (by norm_num) hc ⟨h1, h2⟩

/-! ### 4. Free-boundary second variation -/

open YauFirstEigenvalue.JacobiIndex Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Free-boundary Jacobi form `Q_FB = D - P - B`: Dirichlet energy, `|A|²`-weighted mass and the
boundary mass `∫_{∂M} φ²` (from `II_{S^{N-1}}(ν, ν) = -1`). -/
def fbForm (D P B : LinearMap.BilinForm ℝ E) : LinearMap.BilinForm ℝ E := D - P - B

/-- **Constant variation.** `Q_FB(1,1) = -∫|A|² - |∂M| < 0`. -/
theorem fb_minimal_unstable_constant (D P B : LinearMap.BilinForm ℝ E) (one : E)
    (hD : D one one = 0) (hP : 0 ≤ P one one) (hB : 0 < B one one) :
    fbForm D P B one one = -P one one - B one one ∧ fbForm D P B one one < 0 := by
  simp only [fbForm, LinearMap.sub_apply, hD]
  constructor <;> linarith

/-- **Free-boundary index `≥ 1`.** Every compact free-boundary minimal submanifold of `Bᴺ`
is unstable: `span{1}` is negative definite for `Q_FB`. -/
theorem one_le_fbIndex (D P B : LinearMap.BilinForm ℝ E) (one : E) (hone : one ≠ 0)
    (hD : D one one = 0) (hP : 0 ≤ P one one) (hB : 0 < B one one) :
    (1 : ℕ∞) ≤ morseIndex (fbForm D P B) := by
  have hneg := (fb_minimal_unstable_constant D P B one hD hP hB).2
  have hW : NegDefOn (fbForm D P B) (Submodule.span ℝ {one}) := by
    intro w hw hne
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have hc : c ≠ 0 := by rintro rfl; simp at hne
    simp only [LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul]
    have : 0 < c * c := mul_self_pos.mpr hc
    nlinarith
  have := finrank_le_morseIndex hW
  rwa [finrank_span_singleton hone, Nat.cast_one] at this

/-- **Null directions.** If `φ` (e.g. a rotation field `⟨K x, ν⟩`) satisfies
`D(φ, ψ) = P(φ, ψ) + B(φ, ψ)` for all `ψ` (integration by parts with `Δφ + |A|²φ = 0` and
`∂_η φ = φ` on `∂M`), then `φ` lies in the kernel of `Q_FB`; in particular `Q_FB(φ, φ) = 0`. -/
theorem support_function_null (D P B : LinearMap.BilinForm ℝ E) (φ : E)
    (hibp : ∀ ψ, D φ ψ = P φ ψ + B φ ψ) :
    φ ∈ LinearMap.ker (fbForm D P B) ∧ fbForm D P B φ φ = 0 := by
  have h : fbForm D P B φ = 0 := by
    ext ψ; simp [fbForm, hibp ψ]
  exact ⟨h, by rw [h]; rfl⟩

/-- **Nullity.** If a linear family `T : ℝᴺ → E` of normal fields (e.g. `K ↦ ⟨K x, ν⟩` on a
basis of `so(N)`) lands in null directions, its range, of dimension `N - dim ker T`
(`ker T`: the symmetries of `M`), lies in `ker Q_FB`. -/
theorem support_functions_in_kernel {N : ℕ} (D P B : LinearMap.BilinForm ℝ E)
    (T : (Fin N → ℝ) →ₗ[ℝ] E) (hibp : ∀ v ψ, D (T v) ψ = P (T v) ψ + B (T v) ψ) :
    LinearMap.range T ≤ LinearMap.ker (fbForm D P B) ∧
      finrank ℝ (LinearMap.range T) + finrank ℝ (LinearMap.ker T) = N := by
  refine ⟨?_, by simpa using LinearMap.finrank_range_add_finrank_ker T⟩
  rintro _ ⟨v, rfl⟩
  exact (support_function_null D P B (T v) (hibp v)).1

end YauFirstEigenvalue.FraserSchoen
