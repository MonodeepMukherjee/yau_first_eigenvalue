module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.Tactic

/-!
# Pillar 1 — Microlocal and derived eigensheaves

A finite-dimensional linear-algebra model of the derived eigensheaf
`𝒦_λ^• = [𝓘⁰ --(Δ_Σ + λ)--> 𝓘¹]`.

* `TwoTermComplex` is a two-term complex of real vector spaces; `H0` is its kernel.
  When `𝓘⁰` stands for (a resolution of) smooth functions and `d = Δ_Σ + λ`, `H0` **is**
  the eigenspace `E_λ` (`h0_eq_eigenspace`, by definition of the kernel).
* `h0_map_of_iso`: an isomorphism of two-term complexes maps `H0` onto `H0`
  (the quasi-isomorphism invariance of `H⁰`, in the special case of isomorphisms).
* `principalSymbol`: `σ₂(Δ + λ)(x, ξ) = -|ξ|²` in an orthonormal coframe (cf.
  `CoordinateIntegral.sum_sq_eq_norm_sq`); `char_eq_zero_section` proves ellipticity,
  `Char(Δ + λ) = {ξ = 0}`, for every `λ`, since `λ` is of order zero.
* `SatoTriangle`: the boundary-value sequence `E_λ → 𝓑₊ ⊕ 𝓑₋ → 𝓒_Σ` as an exact pair of linear
  maps; rank–nullity gives the dimension count. `normal_jump_jacobi` records the Jacobi
  operator `L = Δ + |A|² + n` as the source of the normal-derivative jump.

Sheaves, injective resolutions and Sato hyperfunctions are **not** formalized: they are replaced
by the finite-dimensional vector spaces and linear maps above, and analytic facts are hypotheses.
-/

@[expose] public section

namespace YauFirstEigenvalue.Inequalities.Microlocal

/-- A two-term complex `I0 --d--> I1` of real vector spaces. -/
structure TwoTermComplex (I0 I1 : Type*) [AddCommGroup I0] [Module ℝ I0]
    [AddCommGroup I1] [Module ℝ I1] where
  /-- The differential, modelling `Δ_Σ + λ`. -/
  d : I0 →ₗ[ℝ] I1

variable {I0 I1 J0 J1 : Type*} [AddCommGroup I0] [Module ℝ I0] [AddCommGroup I1] [Module ℝ I1]
  [AddCommGroup J0] [Module ℝ J0] [AddCommGroup J1] [Module ℝ J1]

/-- `H⁰` of a two-term complex: the kernel of the differential. -/
def TwoTermComplex.H0 (K : TwoTermComplex I0 I1) : Submodule ℝ I0 := LinearMap.ker K.d

/-- The eigenspace `E_λ = {u : (Δ + λ) u = 0}` of an operator `Δ` on `I0`. -/
def eigenspace (Δ : I0 →ₗ[ℝ] I0) (lam : ℝ) : Submodule ℝ I0 :=
  LinearMap.ker (Δ + lam • LinearMap.id)

/-- The eigensheaf complex `[I0 --(Δ + λ)--> I0]`. -/
def eigenComplex (Δ : I0 →ₗ[ℝ] I0) (lam : ℝ) : TwoTermComplex I0 I0 :=
  ⟨Δ + lam • LinearMap.id⟩

/-- `H⁰(𝒦_λ^•) = E_λ`. -/
theorem h0_eq_eigenspace (Δ : I0 →ₗ[ℝ] I0) (lam : ℝ) :
    (eigenComplex Δ lam).H0 = eigenspace Δ lam := rfl

theorem mem_eigenspace_iff (Δ : I0 →ₗ[ℝ] I0) (lam : ℝ) (u : I0) :
    u ∈ eigenspace Δ lam ↔ Δ u = -(lam • u) := by
  simp [eigenspace, eq_neg_iff_add_eq_zero]

/-- An isomorphism of two-term complexes carries `H⁰` exactly onto `H⁰`. -/
theorem h0_map_of_iso (K : TwoTermComplex I0 I1) (K' : TwoTermComplex J0 J1)
    (e0 : I0 ≃ₗ[ℝ] J0) (e1 : I1 ≃ₗ[ℝ] J1) (hcomm : ∀ v, K'.d (e0 v) = e1 (K.d v)) (v : I0) :
    v ∈ K.H0 ↔ e0 v ∈ K'.H0 := by
  simp only [TwoTermComplex.H0, LinearMap.mem_ker, hcomm]
  exact ⟨fun h => by simp [h], fun h => by simpa using congrArg e1.symm h⟩

/-- Isomorphic two-term complexes have `H⁰` of equal dimension. -/
theorem finrank_h0_of_iso (K : TwoTermComplex I0 I1) (K' : TwoTermComplex J0 J1)
    (e0 : I0 ≃ₗ[ℝ] J0) (e1 : I1 ≃ₗ[ℝ] J1) (hcomm : ∀ v, K'.d (e0 v) = e1 (K.d v)) :
    Module.finrank ℝ K.H0 = Module.finrank ℝ K'.H0 := by
  have hmap : K.H0.map (e0 : I0 →ₗ[ℝ] J0) = K'.H0 := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (h0_map_of_iso K K' e0 e1 hcomm v).mp hv
    · intro hw
      refine ⟨e0.symm w, ?_, by simp⟩
      exact (h0_map_of_iso K K' e0 e1 hcomm _).mpr (by simpa using hw)
  rw [← hmap]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ e0.injective K.H0))

/-! ### Principal symbol and ellipticity -/

variable {n : ℕ}

/-- Principal symbol of `Δ_Σ + λ` at a covector `ξ` written in an orthonormal coframe. -/
noncomputable def principalSymbol (_lam : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ := -‖ξ‖ ^ 2

/-- `σ₂(Δ + λ)(ξ) = -∑ ξᵢ²`. -/
theorem principalSymbol_eq_sum (lam : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    principalSymbol lam ξ = -∑ i, ξ i ^ 2 := by
  simp [principalSymbol, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg
    (fun i _ => sq_nonneg (ξ i)))]

/-- The symbol does not depend on the zeroth-order term `λ`. -/
theorem principalSymbol_indep (lam lam' : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    principalSymbol lam ξ = principalSymbol lam' ξ := rfl

/-- **Ellipticity.** `Char(Δ + λ) = T*_Σ Σ`: the symbol vanishes only on the zero section. -/
theorem char_eq_zero_section (lam : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    principalSymbol lam ξ = 0 ↔ ξ = 0 := by
  simp [principalSymbol]

/-- Quantitative ellipticity: `|σ₂(ξ)| = |ξ|²`. -/
theorem abs_principalSymbol (lam : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    |principalSymbol lam ξ| = ‖ξ‖ ^ 2 := by
  simp [principalSymbol]

/-! ### Sato's boundary-value sequence across the conormal bundle -/

/-- The sequence `E_λ --b--> 𝓑₊ ⊕ 𝓑₋ --j--> 𝓒_Σ`, exact in the middle, with `b` injective
(unique continuation). `j` is the jump of boundary values / normal derivatives. -/
structure SatoTriangle (E B C : Type*) [AddCommGroup E] [Module ℝ E] [AddCommGroup B]
    [Module ℝ B] [AddCommGroup C] [Module ℝ C] where
  b : E →ₗ[ℝ] B
  j : B →ₗ[ℝ] C
  b_inj : Function.Injective b
  exact : LinearMap.range b = LinearMap.ker j

variable {E B C : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup B] [Module ℝ B]
  [AddCommGroup C] [Module ℝ C]

theorem SatoTriangle.comp_zero (S : SatoTriangle E B C) (v : E) : S.j (S.b v) = 0 := by
  have : S.b v ∈ LinearMap.ker S.j := S.exact ▸ LinearMap.mem_range_self S.b v
  simpa using this

/-- Dimension count: `dim 𝓑₊⊕𝓑₋ = dim E_λ + rank(jump)`. -/
theorem SatoTriangle.finrank_eq [FiniteDimensional ℝ B] (S : SatoTriangle E B C) :
    Module.finrank ℝ B = Module.finrank ℝ E + Module.finrank ℝ (LinearMap.range S.j) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker S.j
  have h2 : Module.finrank ℝ (LinearMap.range S.b) = Module.finrank ℝ E :=
    LinearMap.finrank_range_of_inj S.b_inj
  rw [← S.exact, h2] at h1
  omega

/-- **Normal jump and the Jacobi operator.** For a coordinate-type function with
`Δ f = -n f` on a minimal hypersurface, `L f = (Δ + |A|² + n) f = |A|² f`; the jump of the
normal derivative across `Σ` is governed by `L`. -/
theorem normal_jump_jacobi (lapf f normA_sq : ℝ) (h : lapf = -(n : ℝ) * f) :
    lapf + (normA_sq + n) * f = normA_sq * f := by
  rw [h]; ring

end YauFirstEigenvalue.Inequalities.Microlocal
