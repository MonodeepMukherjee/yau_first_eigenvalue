module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Topology.Order.OrderClosed

/-!
# A type-level guard for Rayleigh-quotient arguments

`ZengAudit` refutes the inference "`R[u_β] → n` and `u_β → xᵢ`, hence `λ₁ = n`" by one two-point
example. This module turns the refutation into definitions that make the inference impossible to
state, and into one reusable lemma for each way it can sneak in.

**The types.** `TestFunction` is a function together with proofs that it lies in the form domain, is
orthogonal to the constants, and has *positive mass*. `lambda1` is the infimum of the Rayleigh
quotient over this type. A lower bound can only be stated as a `LowerCertificate`, a bound for every
test function.

**Why each field is needed.**
* no `mass_pos`: in Lean `0 / 0 = 0`, so the infimum drops to `0` (`sInf_unguarded_mass`). The
  condition `u ≠ 0` is not enough: a function that vanishes almost everywhere has mass zero
  (`rayleigh_eq_zero_of_null`).
* no `orth`: the constants give `0` (`sInf_unguarded_orth`).

**What sequences give.** `lambda1_le_of_tendsto`: an upper bound, nothing else.
`not_rayleigh_limit_implies_eigenvalue`: if some test function has a quotient below `c`, no sequence
with quotients tending to `c` makes `lambda1 = c`. `lambda1_eq_iff`: a value that is attained is
`lambda1` exactly if there is a lower certificate. `weak_limit_mass_zero`: under weak convergence the
limit may have mass zero, so that it is not a test function at all.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

namespace YauFirstEigenvalue.RayleighGuard

open LinearMap (BilinForm)

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The data of a Rayleigh quotient: Dirichlet form, mass form, form domain and the constant
function. -/
structure Problem (E : Type*) [AddCommGroup E] [Module ℝ E] where
  /-- the Dirichlet form `∫ ⟨∇u, ∇v⟩` -/
  D : BilinForm ℝ E
  /-- the mass form `∫ u v` -/
  M : BilinForm ℝ E
  /-- the form domain -/
  dom : Submodule ℝ E
  /-- the constant function -/
  one : E
  one_mem : one ∈ dom
  D_nonneg : ∀ u ∈ dom, 0 ≤ D u u
  M_nonneg : ∀ u ∈ dom, 0 ≤ M u u
  D_one : D one one = 0

/-- An admissible test function. A function that is merely nonzero is rejected by `mass_pos`. -/
structure TestFunction (A : Problem E) where
  /-- the function -/
  u : E
  mem : u ∈ A.dom
  orth : A.M u A.one = 0
  mass_pos : 0 < A.M u u

namespace Problem

variable (A : Problem E)

/-- The Rayleigh quotient as a function on `E`, with no guard. -/
noncomputable def quotient (u : E) : ℝ := A.D u u / A.M u u

/-- The Rayleigh quotient of a test function. -/
noncomputable def R (t : TestFunction A) : ℝ := A.quotient t.u

/-- The first eigenvalue, by the variational characterization. -/
noncomputable def lambda1 : ℝ := sInf (Set.range A.R)

/-- The only admissible evidence for `c ≤ lambda1`: a bound for every test function. -/
def LowerCertificate (c : ℝ) : Prop := ∀ t, c ≤ A.R t

variable {A}

theorem R_nonneg (t : TestFunction A) : 0 ≤ A.R t :=
  div_nonneg (A.D_nonneg _ t.mem) t.mass_pos.le

theorem bddBelow : BddBelow (Set.range A.R) := ⟨0, by rintro _ ⟨t, rfl⟩; exact R_nonneg t⟩

theorem lambda1_le (t : TestFunction A) : A.lambda1 ≤ A.R t := csInf_le bddBelow ⟨t, rfl⟩

theorem le_lambda1_iff [Nonempty (TestFunction A)] {c : ℝ} :
    c ≤ A.lambda1 ↔ A.LowerCertificate c :=
  ⟨fun h t => h.trans (lambda1_le t), fun h => le_csInf (Set.range_nonempty _) (by
    rintro _ ⟨t, rfl⟩; exact h t)⟩

/-- To bound the Dirichlet form by the mass form on the test functions is a lower certificate. -/
theorem LowerCertificate.of_forms {c : ℝ}
    (h : ∀ u ∈ A.dom, A.M u A.one = 0 → c * A.M u u ≤ A.D u u) : A.LowerCertificate c := fun t =>
  (le_div_iff₀ t.mass_pos).2 (h t.u t.mem t.orth)

/-! ### Sequences -/

/-- **What a sequence proves:** an upper bound. -/
theorem lambda1_le_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {t : ι → TestFunction A} {c : ℝ}
    (h : Tendsto (fun k => A.R (t k)) l (𝓝 c)) : A.lambda1 ≤ c :=
  ge_of_tendsto' h fun k => lambda1_le (t k)

/-- **`NotRayleighLimitImpliesEigenvalue`.** If one test function has a quotient below `c`, then
`lambda1 ≠ c`, whatever sequence of test functions has quotients tending to `c`. -/
theorem not_rayleigh_limit_implies_eigenvalue {ι : Type*} {l : Filter ι} {c : ℝ}
    (t₀ : TestFunction A) (h₀ : A.R t₀ < c) (t : ι → TestFunction A)
    (_h : Tendsto (fun k => A.R (t k)) l (𝓝 c)) : A.lambda1 ≠ c :=
  ((lambda1_le t₀).trans_lt h₀).ne

/-- Such a sequence always exists as soon as two quotients differ, and it can converge in every
topology: take a constant sequence. So no mode of convergence repairs the inference. -/
theorem exists_misleading_sequence [TopologicalSpace E] (t₀ t₁ : TestFunction A)
    (h : A.R t₀ < A.R t₁) : ∃ t : ℕ → TestFunction A, Tendsto (fun k => (t k).u) atTop (𝓝 t₁.u) ∧
      Tendsto (fun k => A.R (t k)) atTop (𝓝 (A.R t₁)) ∧ A.lambda1 ≠ A.R t₁ :=
  ⟨fun _ => t₁, tendsto_const_nhds, tendsto_const_nhds, ((lambda1_le t₀).trans_lt h).ne⟩

/-- **The correct statement.** The quotient of a test function is `lambda1` if and only if there is
a lower certificate. -/
theorem lambda1_eq_iff (t : TestFunction A) : A.lambda1 = A.R t ↔ A.LowerCertificate (A.R t) := by
  have : Nonempty (TestFunction A) := ⟨t⟩
  rw [← le_lambda1_iff]
  exact ⟨fun h => h.ge, fun h => le_antisymm (lambda1_le t) h⟩

/-! ### What goes wrong without the guard -/

/-- A function of mass zero has quotient `0` in Lean, also if it is not the zero vector. -/
theorem rayleigh_eq_zero_of_null {u : E} (h : A.M u u = 0) : A.quotient u = 0 := by
  rw [quotient, h, div_zero]

theorem quotient_nonneg {u : E} (hu : u ∈ A.dom) : 0 ≤ A.quotient u :=
  div_nonneg (A.D_nonneg u hu) (A.M_nonneg u hu)

/-- Without `mass_pos` the infimum is `0` for every problem. -/
theorem sInf_unguarded_mass :
    sInf {r | ∃ u ∈ A.dom, A.M u A.one = 0 ∧ r = A.quotient u} = 0 := by
  refine IsLeast.csInf_eq ⟨⟨0, zero_mem _, by simp, by simp [quotient]⟩, ?_⟩
  rintro r ⟨u, hu, -, rfl⟩
  exact quotient_nonneg hu

/-- Without `orth` the infimum is `0` for every problem in which the constants have mass. -/
theorem sInf_unguarded_orth (h : 0 < A.M A.one A.one) :
    sInf {r | ∃ u ∈ A.dom, 0 < A.M u u ∧ r = A.quotient u} = 0 := by
  refine IsLeast.csInf_eq ⟨⟨A.one, A.one_mem, h, by simp [quotient, A.D_one]⟩, ?_⟩
  rintro r ⟨u, hu, -, rfl⟩
  exact quotient_nonneg hu

end Problem

/-- **Weak limits lose mass.** An orthonormal sequence has mass one and converges weakly to `0`,
which has mass zero and is not a test function. -/
theorem weak_limit_mass_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {e : ℕ → H} (he : Orthonormal ℝ e) :
    (∀ k, ‖e k‖ = 1) ∧ ∀ x, Tendsto (fun k => ⟪e k, x⟫_ℝ) atTop (𝓝 0) := by
  refine ⟨he.1, fun x => ?_⟩
  have h := (he.inner_products_summable x).tendsto_atTop_zero
  have h1 : Tendsto (fun k => ‖⟪e k, x⟫_ℝ‖) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp h
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using this
  exact tendsto_zero_iff_norm_tendsto_zero.2 h1

end YauFirstEigenvalue.RayleighGuard
