/-
Copyright (c) 2026 Monodeep Mukherjee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import YauFirstEigenvalue.GMT.SpecialLagrangianSYZ
public import YauFirstEigenvalue.Inequalities.Isoparametric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-!
# Stenzel Calabi–Yau metrics on `T*S^{m+1}` and the quadric link `Σ^{2m+1} ⊂ S^{2m+3}`

The smoothing `X_ε = {∑_{j=1}^{m+2} z_j² = ε²} ≅ T*S^{m+1}` carries Stenzel's Ricci-flat
Kähler metric with potential `K = F(τ)`, `cosh τ = |z|²/ε²`. Its cone at infinity is the
quadric cone `{∑ z_j² = 0}`, with link `Σ^{2m+1} = V₂(ℝ^{m+2}) = SO(m+2)/SO(m)`, a circle
bundle (Reeb orbits) over `Gr₂⁺(ℝ^{m+2}) = SO(m+2)/(SO(m) × SO(2)) = Q^m ⊂ ℂP^{m+1}`.

* `stenzel_ode`, `first_integral`: the Monge–Ampère equation reduces to
  `((F')^{m+1})' = c sinh^m τ`, i.e. `(m+1)(F')^m F'' = c sinh^m τ`, with `F'(0) = 0`.
  `candelas_de_la_ossa` (`m = 1`): `F' = √c (cosh τ - 1)^{1/2}`; `deformed_conifold`
  (`m = 2`): `F' = ((c/4)(sinh 2τ - 2τ))^{1/3}`. Both tend to the cone profile
  (`*_cone`). **Correction:** the variant with an extra `m (F')^{m+1} coth τ` term is not the
  Stenzel equation; the closed forms above do not solve it.
* `focal_dim`, `normASq_eq`, `scalar_curvature`: `Σ` is the codimension-2 focal submanifold of
  the `g = 4`, `(m₁, m₂) = (1, m)` isoparametric family, so each unit normal has shape operator
  eigenvalues `1, 0, -1` with multiplicities `m, 1, m`, and `|A|² = 4m`,
  `R_Σ = n(n-1) - |A|² = 2m(2m-1)` (`n = 2m+1`). **Correction:** `|A|² = (g-1)n = 3n` is the
  formula for minimal isoparametric *hypersurfaces*; here `4m ≠ 3n` (`normASq_ne_three_n`).
  The induced metric is Sasakian but only `η`-Einstein, `Ric = (2m-2) g + 2 η ⊗ η`
  (`not_einstein`); the Sasaki–Einstein metric is the `D`-homothetic Stenzel cone link.
* `ReebModeData`, `matsushima_yau_link`: with `Δ_Σ = Δ_H - ∂_ξ²` on Reeb charge `q` modes,
  Kohn's identity `λ_H = 2μ_b + 2m|q|` and Matsushima on `(Q^m, Ric_T = 2m)` (basic gap
  `≥ 4m`), every nonconstant mode has `λ ≥ 2m+1`, with equality iff `|q| = 1` and `μ_b = 0`
  (the CR-holomorphic coordinates `z_j, z̄_j`, multiplicity `2(m+2)`). Hence `λ₁(Σ) = n`.

**Assumed** (structure fields): the Stenzel reduction of Monge–Ampère to the ODE, the focal
shape-operator spectrum, the Sasakian splitting, Kohn's identity and Matsushima's theorem.
Checked numerically in `numerics/calabi_yau_stenzel_spectrum.py`.
-/

@[expose] public section

namespace YauFirstEigenvalue.GMT.Stenzel

open Real Filter Topology

/-! ### Stenzel's Ricci-flat potential -/

/-- Two functions with the same derivative everywhere that agree at `0` agree everywhere. -/
theorem eq_of_hasDerivAt {f g h : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (h x) x)
    (hg : ∀ x, HasDerivAt g (h x) x) (h0 : f 0 = g 0) (x : ℝ) : f x = g x := by
  have hd : ∀ y, HasDerivAt (fun t => f t - g t) 0 y := fun y => by
    have := (hf y).sub (hg y)
    rwa [sub_self] at this
  have := is_const_of_deriv_eq_zero (fun y => (hd y).differentiableAt)
    (fun y => (hd y).deriv) x 0
  have h' : f x - g x = f 0 - g 0 := this
  linarith

/-- Stenzel data on `T*S^{m+1} = {∑_{j=1}^{m+2} z_j² = ε²} ⊂ ℂ^{m+2}`: the potential profile
`F(τ)`, `cosh τ = |z|²/ε²`, whose Monge–Ampère equation `(i∂∂̄F)^{m+1} = c' Ω ∧ Ω̄` reduces
(Stenzel) to the first-integral form `((F')^{m+1})' = c sinh^m τ`. -/
structure StenzelConifoldData (m : ℕ) where
  /-- Deformation parameter `ε`. -/
  eps : ℝ
  eps_pos : 0 < eps
  /-- Monge–Ampère constant. -/
  c : ℝ
  c_pos : 0 < c
  /-- Kähler potential profile `F(τ)`. -/
  F : ℝ → ℝ
  /-- Its derivative `F'(τ)`. -/
  dF : ℝ → ℝ
  hasDerivAt_F : ∀ τ, HasDerivAt F (dF τ) τ
  /-- Stenzel's reduction of the complex Monge–Ampère equation. -/
  monge_ampere : ∀ τ, HasDerivAt (fun t => dF t ^ (m + 1)) (c * sinh τ ^ m) τ
  /-- Smooth extension over the zero section `S^{m+1}` (`τ = 0`). -/
  dF_zero : dF 0 = 0
  /-- `F` is increasing in `τ` (plurisubharmonicity). -/
  dF_nonneg : ∀ τ, 0 ≤ τ → 0 ≤ dF τ

variable {m : ℕ}

namespace StenzelConifoldData

/-- **Stenzel ODE.** If `F'` is differentiable with derivative `F''`, then
`(m+1) (F')^m F'' = c sinh^m τ`. -/
theorem stenzel_ode (S : StenzelConifoldData m) {d2F : ℝ → ℝ}
    (h2 : ∀ τ, HasDerivAt S.dF (d2F τ) τ) (τ : ℝ) :
    ((m : ℝ) + 1) * S.dF τ ^ m * d2F τ = S.c * sinh τ ^ m := by
  have h := ((h2 τ).pow (m + 1)).unique (S.monge_ampere τ)
  rw [← h, Nat.add_sub_cancel]
  push_cast
  ring

/-- **First integral.** `F'(τ)^{m+1} = c U(τ)` for the antiderivative `U` of `sinh^m` with
`U(0) = 0`. -/
theorem first_integral (S : StenzelConifoldData m) {U : ℝ → ℝ}
    (hU : ∀ τ, HasDerivAt U (sinh τ ^ m) τ) (hU0 : U 0 = 0) (τ : ℝ) :
    S.dF τ ^ (m + 1) = S.c * U τ := by
  refine eq_of_hasDerivAt (f := fun t => S.dF t ^ (m + 1)) (g := fun t => S.c * U t)
    S.monge_ampere (fun x => (hU x).const_mul S.c) ?_ τ
  simp [S.dF_zero, hU0]

end StenzelConifoldData

/-- `cosh τ → ∞`. -/
theorem tendsto_cosh_atTop : Tendsto cosh atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [eventually_ge_atTop 0] with x hx
  have h1 : x ≤ sinh x := self_le_sinh_iff.mpr hx
  have h2 : sinh x < cosh x := sinh_lt_cosh x
  simp only [id]; linarith

/-- `1 / cosh τ → 0`. -/
theorem tendsto_inv_cosh : Tendsto (fun τ => (cosh τ)⁻¹) atTop (𝓝 0) :=
  tendsto_cosh_atTop.inv_tendsto_atTop

namespace StenzelConifoldData

/-- **Candelas–de la Ossa / Eguchi–Hanson-type profile (`m = 1`, `T*S²`).**
`F'² = c (cosh τ - 1)` and `F' = √c (cosh τ - 1)^{1/2}` for `τ ≥ 0`. -/
theorem candelas_de_la_ossa (S : StenzelConifoldData 1) (τ : ℝ) (hτ : 0 ≤ τ) :
    S.dF τ ^ 2 = S.c * (cosh τ - 1) ∧ S.dF τ = √S.c * √(cosh τ - 1) := by
  have h : S.dF τ ^ 2 = S.c * (cosh τ - 1) :=
    S.first_integral (U := fun t => cosh t - 1)
      (fun t => by simpa using (hasDerivAt_cosh t).sub_const 1) (by simp) τ
  refine ⟨h, ?_⟩
  rw [← sqrt_mul S.c_pos.le, ← h, sqrt_sq (S.dF_nonneg τ hτ)]

/-- **Asymptotic cone (`m = 1`).** `F'² / (c cosh τ) → 1`: since `cosh τ = |z|²/ε²`, the
potential becomes the cone potential `∝ |z|` at infinity. -/
theorem candelas_de_la_ossa_cone (S : StenzelConifoldData 1) :
    Tendsto (fun τ => S.dF τ ^ 2 / (S.c * cosh τ)) atTop (𝓝 1) := by
  have h : ∀ τ, S.dF τ ^ 2 = S.c * (cosh τ - 1) := fun τ =>
    S.first_integral (U := fun t => cosh t - 1)
      (fun t => by simpa using (hasDerivAt_cosh t).sub_const 1) (by simp) τ
  have hf : (fun τ => S.dF τ ^ 2 / (S.c * cosh τ)) = fun τ => 1 - (cosh τ)⁻¹ := by
    funext τ
    rw [h τ]
    field_simp [S.c_pos.ne', (cosh_pos τ).ne']
  rw [hf]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_cosh

/-- `(sinh 2τ - 2τ)/4` is an antiderivative of `sinh² τ`. -/
theorem hasDerivAt_conifold (t : ℝ) :
    HasDerivAt (fun t => (sinh (2 * t) - 2 * t) / 4) (sinh t ^ 2) t := by
  have h1 := ((hasDerivAt_id' t).const_mul (2 : ℝ)).sinh
  have h2 := (h1.sub ((hasDerivAt_id' t).const_mul (2 : ℝ))).div_const 4
  convert h2 using 1
  rw [cosh_two_mul, cosh_sq]
  ring

/-- **Deformed conifold (`m = 2`, `T*S³`, Candelas–de la Ossa).**
`F'³ = (c/4)(sinh 2τ - 2τ)` and `F' = ((c/4)(sinh 2τ - 2τ))^{1/3}` for `τ ≥ 0`. -/
theorem deformed_conifold (S : StenzelConifoldData 2) (τ : ℝ) (hτ : 0 ≤ τ) :
    S.dF τ ^ 3 = S.c / 4 * (sinh (2 * τ) - 2 * τ) ∧
      S.dF τ = (S.c / 4 * (sinh (2 * τ) - 2 * τ)) ^ ((3 : ℝ)⁻¹) := by
  have h : S.dF τ ^ 3 = S.c * ((sinh (2 * τ) - 2 * τ) / 4) :=
    S.first_integral hasDerivAt_conifold (by simp) τ
  have h' : S.dF τ ^ 3 = S.c / 4 * (sinh (2 * τ) - 2 * τ) := by rw [h]; ring
  refine ⟨h', ?_⟩
  rw [← h']
  have := pow_rpow_inv_natCast (S.dF_nonneg τ hτ) (by norm_num : (3 : ℕ) ≠ 0)
  exact_mod_cast this.symm

/-- `2τ / sinh 2τ → 0`, squeezed by `1 / cosh τ` via `sinh 2τ = 2 sinh τ cosh τ ≥ 2τ cosh τ`. -/
theorem tendsto_two_mul_div_sinh :
    Tendsto (fun τ : ℝ => 2 * τ / sinh (2 * τ)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_inv_cosh ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with τ hτ
    have : 0 < sinh (2 * τ) := sinh_pos_iff.mpr (by linarith)
    positivity
  · filter_upwards [eventually_gt_atTop 0] with τ hτ
    have hs : τ ≤ sinh τ := self_le_sinh_iff.mpr hτ.le
    have hc : 0 < cosh τ := cosh_pos τ
    have hsp : 0 < sinh τ := sinh_pos_iff.mpr hτ
    rw [sinh_two_mul, div_le_iff₀ (by positivity)]
    have : (cosh τ)⁻¹ * (2 * sinh τ * cosh τ) = 2 * sinh τ := by
      rw [mul_comm, mul_assoc, mul_inv_cancel₀ hc.ne', mul_one]
    rw [this]
    linarith

/-- **Asymptotic cone (`m = 2`).** `F'³ / ((c/4) sinh 2τ) → 1`, so `F ∼ (|z|²)^{2/3}`, the
Ricci-flat cone potential `r² ∝ |z|^{4/3}` of the conifold. -/
theorem deformed_conifold_cone (S : StenzelConifoldData 2) :
    Tendsto (fun τ => S.dF τ ^ 3 / (S.c / 4 * sinh (2 * τ))) atTop (𝓝 1) := by
  have h3 : ∀ τ, S.dF τ ^ 3 = S.c * ((sinh (2 * τ) - 2 * τ) / 4) := fun τ =>
    S.first_integral hasDerivAt_conifold (by simp) τ
  have hEq : (fun τ : ℝ => 1 - 2 * τ / sinh (2 * τ)) =ᶠ[atTop]
      fun τ => S.dF τ ^ 3 / (S.c / 4 * sinh (2 * τ)) := by
    filter_upwards [eventually_gt_atTop 0] with τ hτ
    have hs : 0 < sinh (2 * τ) := sinh_pos_iff.mpr (by linarith)
    rw [h3 τ]
    field_simp [S.c_pos.ne', hs.ne']
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_two_mul_div_sinh
  rw [sub_zero] at this
  exact this.congr' hEq

end StenzelConifoldData

/-! ### The quadric link `Σ^{2m+1} = V₂(ℝ^{m+2})` -/

/-- Dimension `n = 2m + 1` of `Σ = {∑ z_j² = 0} ∩ S^{2m+3}`. -/
def linkDim (m : ℕ) : ℕ := 2 * m + 1

/-- Münzner data of the `g = 4`, `(m₁, m₂) = (1, m)` isoparametric family in `S^{2m+3}`, whose
codimension-`(m₁+1)` focal submanifold is `Σ`. -/
def focalMunzner (m : ℕ) (hm : 1 ≤ m) : Isoparametric.MunznerData where
  g := 4
  m₁ := 1
  m₂ := m
  hg := by norm_num
  hm₁ := le_rfl
  hm₂ := hm
  hodd := by norm_num

/-- The isoparametric hypersurfaces have dimension `2m+2`; the focal submanifold `Σ` has
dimension `m₁ + 2m₂ = 2m+1` and codimension `m₁ + 1 = 2` in `S^{2m+3}`. -/
theorem focal_dim (m : ℕ) (hm : 1 ≤ m) :
    (focalMunzner m hm).dim = linkDim m + 1 ∧
      linkDim m = (focalMunzner m hm).m₁ + 2 * (focalMunzner m hm).m₂ ∧
      (focalMunzner m hm).m₁ + 1 = 2 := by
  refine ⟨?_, ?_, rfl⟩
  · change 4 * (1 + m) / 2 = 2 * m + 1 + 1
    omega
  · change 2 * m + 1 = 1 + 2 * m
    omega

/-- `|A_ν|²` for one unit normal: eigenvalues `1, 0, -1` with multiplicities `m, 1, m`. -/
noncomputable def shapeNormSq (m : ℕ) : ℝ := m * 1 ^ 2 + 1 * 0 ^ 2 + m * (-1) ^ 2

/-- `|A|²` summed over the two unit normals `(x, -y)` and `(y, x)`. -/
noncomputable def normASq (m : ℕ) : ℝ := 2 * shapeNormSq m

/-- Each shape operator is traceless: `Σ` is minimal in `S^{2m+3}`. -/
theorem shape_trace_zero (m : ℕ) : (m : ℝ) * 1 + 1 * 0 + m * (-1) = 0 := by ring

theorem normASq_eq (m : ℕ) : normASq m = 4 * m := by
  unfold normASq shapeNormSq
  ring

/-- **Gauss equation.** `R_Σ = n(n-1) - |A|² = 2m(2m+1) - 4m = 2m(2m-1)`. -/
theorem scalar_curvature (m : ℕ) :
    ((linkDim m : ℝ) * (linkDim m - 1) - normASq m = 2 * m * (2 * m + 1) - 4 * m) ∧
      (linkDim m : ℝ) * (linkDim m - 1) - normASq m = 2 * m * (2 * m - 1) := by
  rw [normASq_eq]
  unfold linkDim
  push_cast
  constructor <;> ring

/-- **Correction.** `|A|² = 4m ≠ 3(2m+1) = (g-1)n`: the hypersurface identity does not apply to
the codimension-2 focal submanifold. -/
theorem normASq_ne_three_n (m : ℕ) : normASq m ≠ (4 - 1) * (linkDim m : ℝ) := by
  rw [normASq_eq]
  unfold linkDim
  push_cast
  intro h
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

/-- Ricci curvature from Gauss: `Ric(X,X) = (n-1)|X|² - ∑_ν |A_ν X|²`. The Reeb field
`ξ = Jx` spans the `0`-eigenspace (`A ξ = 0`); a horizontal unit vector has
`∑_ν |A_ν X|² = 2`. -/
noncomputable def ricciXi (m : ℕ) : ℝ := ((linkDim m : ℝ) - 1) - 0

/-- Horizontal Ricci curvature. -/
noncomputable def ricciH (m : ℕ) : ℝ := ((linkDim m : ℝ) - 1) - 2

/-- **`η`-Einstein.** `Ric = (2m-2) g + 2 η ⊗ η`; trace `= 2m(2m-1)`; the transverse Kähler
metric on `Q^m` has `Ric_T = Ric_H + 2 = 2m` (Kähler–Einstein). -/
theorem eta_einstein (m : ℕ) :
    ricciXi m = 2 * m ∧ ricciH m = 2 * m - 2 ∧ ricciH m + 2 = 2 * m ∧
      2 * m * ricciH m + ricciXi m = (linkDim m : ℝ) * (linkDim m - 1) - normASq m := by
  unfold ricciXi ricciH
  rw [(scalar_curvature m).2]
  unfold linkDim
  push_cast
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- **Correction.** The induced metric is not Einstein (so not Sasaki–Einstein): `Ric(ξ,ξ) = 2m`
but `Ric_H = 2m - 2`. -/
theorem not_einstein (m : ℕ) : ricciH m ≠ ricciXi m := by
  rw [(eta_einstein m).1, (eta_einstein m).2.1]
  intro h
  linarith

/-! ### Matsushima–Yau gap on the Sasakian link -/

/-- A joint eigenmode `u` of `Δ_Σ` and `∂_ξ` on `Σ^{2m+1}`: Reeb charge `q` (`∂_ξ u = i q u`),
the Sasakian splitting `Δ_Σ = Δ_H - ∂_ξ²`, i.e. `λ = λ_H + q²`, Kohn's identity
`λ_H = 2μ_b + 2m|q|` for charged modes (`μ_b ≥ 0` the `□_b`-eigenvalue), and Matsushima on
the Kähler–Einstein base `(Q^m, Ric_T = 2m)`: nonconstant basic modes have `λ_H ≥ 2 · 2m`. -/
structure ReebModeData (m : ℕ) where
  /-- Eigenvalue of `Δ_Σ`. -/
  lam : ℝ
  /-- Horizontal (transverse) eigenvalue. -/
  lamH : ℝ
  /-- Reeb charge. -/
  q : ℤ
  /-- `□_b` eigenvalue. -/
  boxB : ℝ
  boxB_nonneg : 0 ≤ boxB
  split : lam = lamH + (q : ℝ) ^ 2
  kohn : q ≠ 0 → lamH = 2 * boxB + 2 * m * |(q : ℝ)|
  matsushima : q = 0 → lam ≠ 0 → 2 * (2 * (m : ℝ)) ≤ lamH

namespace ReebModeData

/-- **Basic gap.** Nonconstant `q = 0` modes have `λ ≥ 4m` (Matsushima with `Ric_T = 2m`). -/
theorem basic_gap (u : ReebModeData m) (hq : u.q = 0) (hl : u.lam ≠ 0) :
    4 * (m : ℝ) ≤ u.lam := by
  have := u.matsushima hq hl
  rw [u.split, hq]
  push_cast
  linarith

/-- **Charged gap.** `q ≠ 0` gives `λ ≥ 2m + 1`, with equality iff `|q| = 1` and `μ_b = 0`. -/
theorem charged_gap (u : ReebModeData m) (hq : u.q ≠ 0) :
    2 * (m : ℝ) + 1 ≤ u.lam ∧
      (u.lam = 2 * m + 1 ↔ |(u.q : ℝ)| = 1 ∧ u.boxB = 0) := by
  have hq1 : (1 : ℝ) ≤ |(u.q : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hq
  have hl : u.lam = 2 * u.boxB + 2 * m * |(u.q : ℝ)| + |(u.q : ℝ)| ^ 2 := by
    rw [u.split, u.kohn hq, sq_abs]
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hb := u.boxB_nonneg
  refine ⟨by rw [hl]; nlinarith, ⟨fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩⟩
  · have e1 : |(u.q : ℝ)| = 1 := by nlinarith
    exact ⟨e1, by rw [e1] at hl; linarith⟩
  · rw [hl, h1, h2]
    ring

/-- **Gap `λ ≥ n`.** For `m ≥ 1` every nonconstant mode has `λ ≥ 2m + 1`. -/
theorem lambda_ge_n (u : ReebModeData m) (hm : 1 ≤ m) (hl : u.lam ≠ 0) :
    (linkDim m : ℝ) ≤ u.lam := by
  unfold linkDim
  push_cast
  by_cases hq : u.q = 0
  · have := u.basic_gap hq hl
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  · exact (u.charged_gap hq).1

/-- **Coordinate modes saturate.** `z_j` (`q = 1`) and `z̄_j` (`q = -1`) are CR-holomorphic
resp. antiholomorphic (`μ_b = 0`), so `λ = 2m + 1 = n`. -/
theorem coordinate_saturates (u : ReebModeData m) (hq : u.q = 1 ∨ u.q = -1)
    (hb : u.boxB = 0) : u.lam = linkDim m := by
  have hq0 : u.q ≠ 0 := by rcases hq with h | h <;> rw [h] <;> norm_num
  have habs : |(u.q : ℝ)| = 1 := by rcases hq with h | h <;> rw [h] <;> norm_num
  rw [((u.charged_gap hq0).2.mpr ⟨habs, hb⟩)]
  unfold linkDim
  push_cast
  ring

end ReebModeData

/-- The coordinate eigenspace `span{z_j, z̄_j}` has real dimension `2(m+2)`. -/
theorem coordinate_multiplicity (m : ℕ) :
    Fintype.card (Fin (m + 2) ⊕ Fin (m + 2)) = 2 * (m + 2) := by
  simp [Fintype.card_sum]
  ring

/-- **Matsushima–Yau on the quadric link.** If `λ₁` is attained by some mode, bounds every
nonconstant mode from below, and some coordinate mode (`q = ±1`, `μ_b = 0`) exists, then
`λ₁(Σ^{2m+1}) = 2m + 1 = n`. -/
theorem matsushima_yau_link {ι : Type*} (hm : 1 ≤ m) (mode : ι → ReebModeData m) (lam1 : ℝ)
    (hpos : lam1 ≠ 0) (hatt : ∃ i, (mode i).lam = lam1)
    (hmin : ∀ i, (mode i).lam ≠ 0 → lam1 ≤ (mode i).lam)
    (hcoord : ∃ i, ((mode i).q = 1 ∨ (mode i).q = -1) ∧ (mode i).boxB = 0) :
    lam1 = linkDim m := by
  obtain ⟨i, hi⟩ := hatt
  obtain ⟨j, hqj, hbj⟩ := hcoord
  have hge := (mode i).lambda_ge_n hm (hi ▸ hpos)
  have hj := (mode j).coordinate_saturates hqj hbj
  have hn : (0 : ℝ) < linkDim m := by unfold linkDim; positivity
  have hle := hmin j (by rw [hj]; exact hn.ne')
  rw [hi] at hge
  linarith

end YauFirstEigenvalue.GMT.Stenzel
