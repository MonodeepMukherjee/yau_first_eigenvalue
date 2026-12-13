module

public import YauFirstEigenvalue.ChoiWang
public import YauFirstEigenvalue.Submanifold.JacobiOperator
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic

/-!
# Steklov eigenspaces and the Dirichlet-to-Neumann bridge

Let `Σⁿ ⊂ Sⁿ⁺¹` be closed, embedded and minimal. By Frankel, `Sⁿ⁺¹ \ Σ = Ω₊ ⊔ Ω₋`. For
`u ∈ C^∞(Σ)` let `û` be its harmonic extension to `Ω`, `𝒟u = ∂_ν û` the Dirichlet-to-Neumann
(DtN) map, and `R(u) = ∫_Ω |∇û|² / ∫_Σ u²` the Steklov Rayleigh quotient.

## Part A: abstract Steklov framework (`SteklovDomainData`)

`V` is an inner-product space standing for `L²(Σ)` (restricted to smooth functions), `dtn` the DtN
map, `mean u = ∫_Σ u`. Green's formula `∫_Ω |∇û|² = ∫_Σ u ∂_ν û`, symmetry of `𝒟` and
`∫_Σ 𝒟u = ∫_Ω Δû = 0` are fields. **Proved:** `σ₁ ≤ R(u)` (`sigma1_le_rayleigh`), the Dirichlet
principle `σ₁ ∫u² ≤ ∫|∇û|²`, `R = σ` on `E_σ(𝒟)`, and the eigenspace alignment theorem
`minimizer_mem_eigenspace`: a mean-zero minimizer of `R` lies in `E_{σ₁}(𝒟)` (first variation).

## Part B: coordinate functions — with corrections

**Proved:** `Δ_{Sⁿ⁺¹} xₐ = -(n+1) xₐ` and `Hess xₐ = -xₐ g` (`sphere_lap_coord`,
`sphere_hess_coord`, from `FrameJet (n+1)` with `A = 0`), and the boundary relation
`∂_ν xₐ = νₐ` on any `Σ ⊂ Sⁿ⁺¹` (`normal_deriv_coord`).

**Correction to the task statement.** The coordinate functions are *not* harmonic on `Ω`
(`Δxₐ = -(n+1)xₐ ≠ 0`), so they are not harmonic extensions, and they do not span an
`(n+2)`-dimensional Steklov eigenspace at `σ = 1`:
* on the equatorial hemisphere, `x_{n+2}` vanishes on `Σ` but `∂_ν x_{n+2} = ±1`
  (`last_coord_not_steklov`), and the other coordinates satisfy the Neumann condition
  (`coord_neumann_of_perp`), so only `n+1` coordinates survive on `Σ`;
* `numerics/steklov_spectrum.py`: the harmonic extension of the restricted coordinates to the
  hemisphere of `Sⁿ⁺¹` has `σ = 1` only for `n = 1`; `σ = 4/π` for `n = 2`, `3/2` for `n = 3`.
* `Hess û = -û g` together with `Δû = 0` forces `û = 0` (`harmonic_conformal_hessian_zero`),
  so the requested rigidity `Hess û = -û g` cannot hold for a nonzero harmonic extension.

## Part C: Reilly–Steklov bridge (`ReillySteklovData`)

Reilly's formula for harmonic `û` on `Ω ⊂ Sⁿ⁺¹` (`Ric = n g`) with `H = 0` and
`Δ_Σ u = -λ₁ u` gives (`reilly_steklov_identity`, derived from the fields)
`∫_Ω (|Hess û|² + n|∇û|²) = ∫_Σ (2λ₁ u ∂_ν û - II(∇u, ∇u))`. **Proved:**
* Choi–Wang `n ≤ 2λ₁` on the side with `∫ II ≥ 0`;
* the exact criterion `n ≤ λ₁ ↔ n ∫|∇û|² ≤ ∫|Hess û|² + ∫ II(∇u,∇u)` (`lambda1_ge_n_iff`);
* `λ₁ ≥ n` from `σ₁(Ω) ≥ 1` **plus** the Steklov–Hessian comparison
  `σ₁ n ∫|∇û|² ≤ ∫|Hess û|² + ∫ II` (`SteklovHessianComparison`).

**The comparison is an explicit hypothesis, not a theorem.** We could not locate or verify an
Escobar / Xiong / Fraser–Schoen inequality giving it, and `σ₁(Ω±) ≥ 1` alone does not imply
`λ₁ ≥ n` through Reilly. Moreover `σ₁(Ω±) ≥ 1` is **not necessary**: for the Clifford torus in
`S³` (where `λ₁ = 2 = n`) both solid tori have `σ₁ ≈ 0.627` (numerics). So this route cannot
prove Yau's conjecture in general.
-/

@[expose] public section

namespace YauFirstEigenvalue.Steklov

open Submanifold

/-! ## Part A: abstract Steklov framework -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- One Frankel component `Ω` with `∂Ω = Σ`, in DtN form. `V` models `L²(Σ)`. -/
structure SteklovDomainData (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  /-- The Dirichlet-to-Neumann map `u ↦ ∂_ν û`. -/
  dtn : V →ₗ[ℝ] V
  /-- Boundary integral `u ↦ ∫_Σ u`. -/
  mean : V →ₗ[ℝ] ℝ
  /-- Dirichlet energy of the harmonic extension, `∫_Ω |∇û|²`. -/
  energy : V → ℝ
  /-- Green: `∫_Ω |∇û|² = ∫_Σ u ∂_ν û`. -/
  green : ∀ u, energy u = ⟪dtn u, u⟫
  /-- Energy is nonnegative. -/
  energy_nonneg : ∀ u, 0 ≤ energy u
  /-- `𝒟` is symmetric: `∫_Σ v ∂_ν û = ∫_Ω ⟨∇û, ∇v̂⟩ = ∫_Σ u ∂_ν v̂`. -/
  dtn_symm : ∀ u v, ⟪dtn u, v⟫ = ⟪u, dtn v⟫
  /-- Divergence theorem: `∫_Σ ∂_ν û = ∫_Ω Δû = 0`. -/
  mean_dtn : ∀ u, mean (dtn u) = 0
  /-- `mean u = ⟪u, 1⟫` is represented by the constant function. -/
  one : V
  mean_eq : ∀ u, mean u = ⟪u, one⟫

namespace SteklovDomainData

variable (S : SteklovDomainData V)

/-- Steklov Rayleigh quotient `∫_Ω |∇û|² / ∫_Σ u²`. -/
noncomputable def rayleigh (u : V) : ℝ := S.energy u / ‖u‖ ^ 2

/-- Admissible test functions: nonzero with `∫_Σ u = 0`. -/
def admissible : Set V := {u | u ≠ 0 ∧ S.mean u = 0}

/-- First nonzero Steklov eigenvalue `σ₁(Ω) = inf R`. -/
noncomputable def sigma1 : ℝ := sInf (S.rayleigh '' S.admissible)

/-- Steklov eigenspace `E_σ(𝒟) = {u | 𝒟u = σu}`. -/
def eigenspace (σ : ℝ) : Submodule ℝ V := LinearMap.ker (S.dtn - σ • LinearMap.id)

theorem mem_eigenspace {σ : ℝ} {u : V} : u ∈ S.eigenspace σ ↔ S.dtn u = σ • u := by
  simp [eigenspace, sub_eq_zero]

theorem rayleigh_nonneg (u : V) : 0 ≤ S.rayleigh u :=
  div_nonneg (S.energy_nonneg u) (sq_nonneg _)

theorem bddBelow_rayleigh : BddBelow (S.rayleigh '' S.admissible) :=
  ⟨0, by rintro _ ⟨v, _, rfl⟩; exact S.rayleigh_nonneg v⟩

/-- `σ₁ ≤ R(u)` for every admissible `u`. -/
theorem sigma1_le_rayleigh {u : V} (hu : u ∈ S.admissible) : S.sigma1 ≤ S.rayleigh u :=
  csInf_le S.bddBelow_rayleigh ⟨u, hu, rfl⟩

/-- A uniform lower bound on `R` is a lower bound on `σ₁`. -/
theorem le_sigma1 {c : ℝ} (hne : S.admissible.Nonempty)
    (h : ∀ u ∈ S.admissible, c ≤ S.rayleigh u) : c ≤ S.sigma1 :=
  le_csInf (hne.image _) (by rintro _ ⟨u, hu, rfl⟩; exact h u hu)

theorem sigma1_nonneg (hne : S.admissible.Nonempty) : 0 ≤ S.sigma1 :=
  S.le_sigma1 hne fun u _ => S.rayleigh_nonneg u

/-- **Dirichlet principle.** `σ₁ ∫_Σ u² ≤ ∫_Ω |∇û|²` for `∫_Σ u = 0`. -/
theorem dirichlet_principle (u : V) (hmean : S.mean u = 0) :
    S.sigma1 * ‖u‖ ^ 2 ≤ S.energy u := by
  by_cases hu : u = 0
  · simp [hu, S.energy_nonneg]
  have hpos : 0 < ‖u‖ ^ 2 := by positivity
  have h := S.sigma1_le_rayleigh ⟨hu, hmean⟩
  rwa [rayleigh, le_div_iff₀ hpos] at h

/-- On `E_σ(𝒟)`, the energy is `σ ∫_Σ u²`. -/
theorem energy_of_mem_eigenspace {σ : ℝ} {u : V} (h : u ∈ S.eigenspace σ) :
    S.energy u = σ * ‖u‖ ^ 2 := by
  rw [S.green, S.mem_eigenspace.mp h, real_inner_smul_left, real_inner_self_eq_norm_sq]

/-- `R(u) = σ` for a nonzero Steklov eigenfunction. -/
theorem rayleigh_of_mem_eigenspace {σ : ℝ} {u : V} (h : u ∈ S.eigenspace σ) (hu : u ≠ 0) :
    S.rayleigh u = σ := by
  have hpos : 0 < ‖u‖ ^ 2 := by positivity
  rw [rayleigh, S.energy_of_mem_eigenspace h, mul_div_assoc, div_self hpos.ne', mul_one]

/-- Steklov eigenvalues of nonzero eigenfunctions are nonnegative. -/
theorem eigenvalue_nonneg {σ : ℝ} {u : V} (h : u ∈ S.eigenspace σ) (hu : u ≠ 0) : 0 ≤ σ :=
  S.rayleigh_of_mem_eigenspace h hu ▸ S.rayleigh_nonneg u

/-- An admissible eigenfunction bounds `σ₁` from above. -/
theorem sigma1_le_of_mem_eigenspace {σ : ℝ} {u : V} (h : u ∈ S.eigenspace σ)
    (hu : u ∈ S.admissible) : S.sigma1 ≤ σ :=
  S.rayleigh_of_mem_eigenspace h hu.1 ▸ S.sigma1_le_rayleigh hu

/-- Nonzero Steklov eigenfunctions with `σ ≠ 0` are automatically mean-zero. -/
theorem mean_eq_zero_of_mem_eigenspace {σ : ℝ} {u : V} (h : u ∈ S.eigenspace σ)
    (hσ : σ ≠ 0) : S.mean u = 0 := by
  have h0 := S.mean_dtn u
  rw [S.mem_eigenspace.mp h, map_smul, smul_eq_mul] at h0
  exact (mul_eq_zero.mp h0).resolve_left hσ

/-- Expansion of the energy along a line, using symmetry of `𝒟`. -/
theorem energy_add_smul (u v : V) (t : ℝ) :
    S.energy (u + t • v) = S.energy u + 2 * t * ⟪S.dtn u, v⟫ + t ^ 2 * S.energy v := by
  have h1 : ⟪S.dtn v, u⟫ = ⟪S.dtn u, v⟫ := by rw [S.dtn_symm, real_inner_comm]
  have h2 : ⟪v, S.dtn u⟫ = ⟪S.dtn u, v⟫ := real_inner_comm _ _
  simp only [S.green, map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, smul_eq_mul, h1, h2]
  ring

/-- Elementary lemma: `2tb + t²q ≥ 0` for all `t`, with `q ≥ 0`, forces `b = 0`. -/
theorem linear_coeff_zero {b q : ℝ} (hq : 0 ≤ q) (h : ∀ t : ℝ, 0 ≤ 2 * t * b + t ^ 2 * q) :
    b = 0 := by
  have h1 := h (-b / (q + 1))
  have hq1 : 0 < q + 1 := by linarith
  have key : 2 * (-b / (q + 1)) * b + (-b / (q + 1)) ^ 2 * q
      = -(b ^ 2 * (q + 2)) / (q + 1) ^ 2 := by
    field_simp; ring
  rw [key] at h1
  have h2 : b ^ 2 * (q + 2) ≤ 0 := by
    have := div_nonneg_iff.mp h1
    rcases this with ⟨h, _⟩ | ⟨_, h⟩
    · linarith
    · nlinarith [sq_nonneg (q + 1)]
  nlinarith [sq_nonneg b]

/-- **Eigenspace alignment.** If a mean-zero `u` attains `σ₁` (`∫|∇û|² = σ₁ ∫u²`), then
`u ∈ E_{σ₁}(𝒟)`. First variation of `R` within `{∫_Σ = 0}`, using `∫_Σ 𝒟u = 0`. -/
theorem minimizer_mem_eigenspace {u : V} (hmean : S.mean u = 0)
    (hmin : S.energy u = S.sigma1 * ‖u‖ ^ 2) : u ∈ S.eigenspace S.sigma1 := by
  set σ := S.sigma1
  set w := S.dtn u - σ • u
  have hw_mean : S.mean w = 0 := by simp [w, S.mean_dtn, hmean]
  -- `⟪w, v⟫ = 0` for every mean-zero `v`.
  have horth : ∀ v, S.mean v = 0 → ⟪w, v⟫ = 0 := by
    intro v hv
    have hq : 0 ≤ S.energy v - σ * ‖v‖ ^ 2 := by linarith [S.dirichlet_principle v hv]
    refine linear_coeff_zero hq fun t => ?_
    have hdp := S.dirichlet_principle (u + t • v) (by simp [hmean, hv])
    rw [S.energy_add_smul] at hdp
    have hn : ‖u + t • v‖ ^ 2 = ‖u‖ ^ 2 + 2 * t * ⟪u, v⟫ + t ^ 2 * ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm u v]
      ring
    have hw : ⟪w, v⟫ = ⟪S.dtn u, v⟫ - σ * ⟪u, v⟫ := by
      simp [w, inner_sub_left, real_inner_smul_left]
    rw [hn] at hdp
    rw [hw]
    nlinarith [hdp, hmin]
  have hww : ⟪w, w⟫ = 0 := horth w hw_mean
  rw [mem_eigenspace, ← sub_eq_zero]
  exact inner_self_eq_zero.mp hww

end SteklovDomainData

/-! ## Part B: coordinate functions on `Sⁿ⁺¹` -/

/-- **`Δ_{Sⁿ⁺¹} xₐ = -(n+1) xₐ`.** `Sⁿ⁺¹` is a totally geodesic hypersurface of `Sⁿ⁺²`, so a
`FrameJet (n+1)` with `A = 0` computes its coordinate Laplacian. -/
theorem sphere_lap_coord {n : ℕ} (J : FrameJet (n + 1)) (h0 : ∀ i j, J.h i j = 0) :
    J.lapX = -((n : ℝ) + 1) * J.xa := by
  have ht : trace J.h = 0 := by simp [trace, h0]
  rw [J.lap_coord, ht]; push_cast; ring

/-- **`Hess xₐ = -xₐ g`** on `Sⁿ⁺¹` (the conformal-Killing Hessian). -/
theorem sphere_hess_coord {n : ℕ} (J : FrameJet (n + 1)) (h0 : ∀ i j, J.h i j = 0)
    (i j : Fin (n + 1)) : J.d2x i j = -δ i j * J.xa := by
  rw [J.d2x_eq, J.gw_e, h0]; ring

/-- A harmonic function with `Hess f = -f g` vanishes: tracing gives `0 = -(m) f`. -/
theorem harmonic_conformal_hessian_zero {m : ℕ} (hm : 0 < m) (f : ℝ)
    (hess : Fin m → Fin m → ℝ) (hH : ∀ i j, hess i j = -δ i j * f)
    (hΔ : ∑ i, hess i i = 0) : f = 0 := by
  have htr : ∑ i, hess i i = -(m : ℝ) * f := by simp [hH, δ]
  rw [htr] at hΔ
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rcases mul_eq_zero.mp hΔ with h | h
  · exact absurd (neg_eq_zero.mp h) hm'
  · exact h

section Boundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Boundary relation `∂_ν xₐ = νₐ`.** The spherical gradient of `xₐ = ⟨x, a⟩` is
`a - ⟨a, x⟩ x`; the unit normal `ν` of `Σ ⊂ Sⁿ⁺¹` is tangent to the sphere, `⟨x, ν⟩ = 0`. -/
theorem normal_deriv_coord (a x ν : E) (hxν : ⟪x, ν⟫ = 0) :
    ⟪a - ⟪a, x⟫ • x, ν⟫ = ⟪a, ν⟫ := by
  rw [inner_sub_left, real_inner_smul_left, hxν, mul_zero, sub_zero]

/-- Coordinates with `a ⊥ ν` satisfy the Neumann condition `∂_ν xₐ = 0`. -/
theorem coord_neumann_of_perp (a x ν : E) (hxν : ⟪x, ν⟫ = 0) (haν : ⟪a, ν⟫ = 0) :
    ⟪a - ⟪a, x⟫ • x, ν⟫ = 0 := by
  rw [normal_deriv_coord a x ν hxν, haν]

/-- **Correction.** On the equator (`ν` the pole direction, `⟨x, ν⟩ = 0`), the coordinate
`x_ν` vanishes on `Σ` but `∂_ν x_ν = 1`, so it satisfies `∂_ν xₐ = σ xₐ` for no `σ`. -/
theorem last_coord_not_steklov (x ν : E) (hxν : ⟪x, ν⟫ = 0) (hν : ‖ν‖ = 1) (σ : ℝ) :
    ⟪ν - ⟪ν, x⟫ • x, ν⟫ ≠ σ * ⟪ν, x⟫ := by
  rw [normal_deriv_coord ν x ν hxν, real_inner_self_eq_norm_sq, hν, real_inner_comm, hxν]
  norm_num

end Boundary

/-! ## Part C: Reilly–Steklov bridge -/

/-- Integrated quantities for the harmonic extension `û` of a first eigenfunction `u` of `Σ`
to one Frankel component `Ω`. The fields are Reilly's formula, Green's formula and the
eigenvalue equation; nothing about `σ₁` is assumed here. -/
structure ReillySteklovData (n : ℕ) where
  /-- `λ₁(Σ)`. -/
  lambda1 : ℝ
  /-- `∫_Ω |∇û|²`. -/
  energy : ℝ
  /-- `∫_Ω |Hess û|²`. -/
  hessSq : ℝ
  /-- `∫_Σ II(∇u, ∇u)` for the normal pointing out of `Ω`. -/
  bII : ℝ
  /-- `∫_Σ u ∂_ν û`. -/
  flux : ℝ
  /-- `∫_Σ (Δ_Σ u) ∂_ν û`. -/
  lapFlux : ℝ
  /-- Reilly with `Δû = 0`, `H = 0`, `Ric = n g`:
  `∫_Ω |Hess û|² + n ∫_Ω |∇û|² = -∫_Σ (2 Δ_Σu ∂_ν û + II(∇u, ∇u))`. -/
  reilly : hessSq + n * energy = -2 * lapFlux - bII
  /-- Green: `∫_Ω |∇û|² = ∫_Σ u ∂_ν û`. -/
  green : flux = energy
  /-- `Δ_Σ u = -λ₁ u`. -/
  eigen : lapFlux = -lambda1 * flux
  hess_nonneg : 0 ≤ hessSq
  energy_pos : 0 < energy

namespace ReillySteklovData

variable {n : ℕ} (R : ReillySteklovData n)

/-- **Reilly–Steklov identity.**
`∫_Ω (|Hess û|² + n|∇û|²) = ∫_Σ (2 λ₁ u ∂_ν û - II(∇u, ∇u))`. -/
theorem reilly_steklov_identity : R.hessSq + n * R.energy = 2 * R.lambda1 * R.flux - R.bII := by
  rw [R.reilly, R.eigen]; ring

/-- In energy form: `∫|Hess û|² + n ∫|∇û|² = 2 λ₁ ∫|∇û|² - ∫ II`. -/
theorem reilly_energy_form : R.hessSq + n * R.energy = 2 * R.lambda1 * R.energy - R.bII := by
  rw [R.reilly_steklov_identity, R.green]

/-- Choi–Wang on a side with `∫ II(∇u,∇u) ≥ 0`: `n ≤ 2λ₁`. -/
theorem choi_wang (hII : 0 ≤ R.bII) : (n : ℝ) ≤ 2 * R.lambda1 := by
  have h := R.reilly_energy_form
  have : (n : ℝ) * R.energy ≤ 2 * R.lambda1 * R.energy := by linarith [R.hess_nonneg]
  nlinarith [R.energy_pos]

/-- **Exact criterion.** `n ≤ λ₁ ↔ n ∫|∇û|² ≤ ∫|Hess û|² + ∫ II(∇u, ∇u)`. -/
theorem lambda1_ge_n_iff :
    (n : ℝ) ≤ R.lambda1 ↔ (n : ℝ) * R.energy ≤ R.hessSq + R.bII := by
  have h := R.reilly_energy_form
  constructor
  · intro hl; nlinarith [R.energy_pos]
  · intro hc
    have : (n : ℝ) * R.energy ≤ R.lambda1 * R.energy := by linarith
    exact le_of_mul_le_mul_right this R.energy_pos

/-- **Assumed, not proved.** The Steklov–Hessian comparison on `Ω` with constant `σ`:
`σ · n ∫|∇û|² ≤ ∫|Hess û|² + ∫ II(∇u,∇u)`. See the module docstring. -/
def SteklovHessianComparison (σ : ℝ) : Prop := σ * n * R.energy ≤ R.hessSq + R.bII

/-- **Bridge.** `σ₁(Ω) ≥ 1` together with the comparison at `σ₁` gives `λ₁ ≥ n`. -/
theorem lambda1_ge_n_of_steklov {σ₁ : ℝ} (hσ : 1 ≤ σ₁) (hcmp : R.SteklovHessianComparison σ₁) :
    (n : ℝ) ≤ R.lambda1 := by
  refine R.lambda1_ge_n_iff.mpr ?_
  unfold SteklovHessianComparison at hcmp
  have hE : 0 ≤ (n : ℝ) * R.energy := mul_nonneg (Nat.cast_nonneg n) R.energy_pos.le
  nlinarith

/-- **Rigidity (scalar form).** If `λ₁ = n` the Reilly inequality is an equality:
`∫|Hess û|² + ∫ II = n ∫|∇û|²`; with `σ₁ = 1` the comparison is then sharp. -/
theorem rigidity (hl : R.lambda1 = n) : R.hessSq + R.bII = n * R.energy := by
  have h := R.reilly_energy_form; rw [hl] at h; linarith

end ReillySteklovData

/-- **Two-sided bridge (Frankel).** If on some component `Ω₊` or `Ω₋` the first Steklov
eigenvalue is `≥ 1` and the comparison holds there, then `λ₁(Σ) ≥ n`. -/
theorem lambda1_ge_n_of_frankel_side {n : ℕ} (Rp Rm : ReillySteklovData n)
    (hlam : Rp.lambda1 = Rm.lambda1) (σp σm : ℝ)
    (hside : (1 ≤ σp ∧ Rp.SteklovHessianComparison σp) ∨
      (1 ≤ σm ∧ Rm.SteklovHessianComparison σm)) :
    (n : ℝ) ≤ Rp.lambda1 := by
  rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Rp.lambda1_ge_n_of_steklov h1 h2
  · rw [hlam]; exact Rm.lambda1_ge_n_of_steklov h1 h2

/-- The Frankel components carry opposite normals, `II₊ + II₋ = 0`, so one side has
`∫ II ≥ 0` and Choi–Wang `n ≤ 2λ₁` follows from the Reilly–Steklov data. -/
theorem choi_wang_of_frankel {n : ℕ} (Rp Rm : ReillySteklovData n)
    (hlam : Rp.lambda1 = Rm.lambda1) (hopp : Rp.bII + Rm.bII = 0) :
    (n : ℝ) ≤ 2 * Rp.lambda1 := by
  rcases le_total 0 Rp.bII with h | h
  · exact Rp.choi_wang h
  · rw [hlam]; exact Rm.choi_wang (by linarith)

end YauFirstEigenvalue.Steklov
