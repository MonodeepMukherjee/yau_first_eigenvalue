module

public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Tactic

/-!
# Pillar 4 — Grothendieck–Verdier boundary duality on Frankel domains

For a Frankel component `Ω ⊂ Sⁿ⁺¹` with `∂Ω = Σ`, `j : Ω ↪ Ω̄`, `i : Σ ↪ Ω̄`:

* `RelativeSequence`: the start of the long exact sequence of `j_! j^* 𝓕 → 𝓕 → i_* i^* 𝓕`,
  `0 → H⁰_c(Ω) → H⁰(Ω̄) → H⁰(Σ) --δ--> H¹_c(Ω)`, as exact linear maps;
  `RelativeSequence.finrank_eq` gives `dim H⁰(Σ) = dim H⁰(Ω̄) - dim H⁰_c(Ω) + rank δ`.
* `VerdierPairing`: the boundary flux pairing `⟨u, v⟩ = ∫_Σ u ∂_ν v` as a bilinear map
  `V × W → ℝ`; `nondeg_mod_constants` shows that if its left kernel is exactly the constants,
  the induced map `V ⧸ constants → W*` is injective.
* `lambda_ge_n_of_verdier_coercive`: the Reilly identity on `Ω` (Ric = n g, H = 0), in the
  integrated form `(λ − n) W = defect + boundary`, with vanishing Hessian defect on the Verdier
  dual class and nonnegative boundary flux, gives `λ ≥ n`.

Sheaves, `j_!`, and Verdier duality are **not** formalized; only this linear-algebra shadow is.
-/

@[expose] public section

namespace YauFirstEigenvalue.ChoiWang.Verdier

variable {Hc0 H0bar H0S Hc1 : Type*} [AddCommGroup Hc0] [Module ℝ Hc0] [AddCommGroup H0bar]
  [Module ℝ H0bar] [AddCommGroup H0S] [Module ℝ H0S] [AddCommGroup Hc1] [Module ℝ Hc1]

/-- `0 → H⁰_c(Ω) --a--> H⁰(Ω̄) --r--> H⁰(Σ) --δ--> H¹_c(Ω)`, exact. -/
structure RelativeSequence (Hc0 H0bar H0S Hc1 : Type*) [AddCommGroup Hc0] [Module ℝ Hc0]
    [AddCommGroup H0bar] [Module ℝ H0bar] [AddCommGroup H0S] [Module ℝ H0S]
    [AddCommGroup Hc1] [Module ℝ Hc1] where
  a : Hc0 →ₗ[ℝ] H0bar
  r : H0bar →ₗ[ℝ] H0S
  δ : H0S →ₗ[ℝ] Hc1
  a_inj : Function.Injective a
  exact_bar : LinearMap.range a = LinearMap.ker r
  exact_S : LinearMap.range r = LinearMap.ker δ

theorem RelativeSequence.comp_zero (R : RelativeSequence Hc0 H0bar H0S Hc1) (v : H0bar) :
    R.δ (R.r v) = 0 := by
  have : R.r v ∈ LinearMap.ker R.δ := R.exact_S ▸ LinearMap.mem_range_self R.r v
  simpa using this

theorem RelativeSequence.finrank_eq [FiniteDimensional ℝ H0bar] [FiniteDimensional ℝ H0S]
    (R : RelativeSequence Hc0 H0bar H0S Hc1) :
    Module.finrank ℝ H0S + Module.finrank ℝ Hc0 =
      Module.finrank ℝ H0bar + Module.finrank ℝ (LinearMap.range R.δ) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker R.r
  have h2 := LinearMap.finrank_range_add_finrank_ker R.δ
  rw [← R.exact_bar, LinearMap.finrank_range_of_inj R.a_inj] at h1
  rw [← R.exact_S] at h2
  omega

/-! ### The boundary flux pairing -/

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- `⟨u, v⟩_VD = ∫_Σ u ∂_ν v`, with `const` the constant functions in `V`. -/
structure VerdierPairing (V W : Type*) [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] where
  flux : V →ₗ[ℝ] W →ₗ[ℝ] ℝ
  const : Submodule ℝ V
  /-- Constants pair to zero: `∫_Σ ∂_ν v = 0` for harmonic `v` (divergence theorem). -/
  const_le : const ≤ LinearMap.ker flux
  /-- Nondegeneracy modulo constants (the Poincaré–Lefschetz input, assumed). -/
  ker_le : LinearMap.ker flux ≤ const

theorem VerdierPairing.ker_eq (P : VerdierPairing V W) : LinearMap.ker P.flux = P.const :=
  le_antisymm P.ker_le P.const_le

/-- **Nondegeneracy modulo constants.** If `⟨u, ·⟩ = 0` then `u` is constant. -/
theorem nondeg_mod_constants (P : VerdierPairing V W) (u : V) (hu : ∀ w, P.flux u w = 0) :
    u ∈ P.const := by
  apply P.ker_le
  rw [LinearMap.mem_ker]; ext w; simpa using hu w

/-- The induced map `V ⧸ constants → W*` is injective. -/
theorem quotient_injective (P : VerdierPairing V W) :
    Function.Injective (P.const.liftQ P.flux P.const_le) := by
  rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, P.ker_eq, Submodule.mkQ_map_self]

/-! ### Reilly coercivity -/

/-- **Verdier flux coercivity ⇒ `λ ≥ n`.** Integrated Reilly on `Ω` with `Ric = n g`, `H = 0`:
`(λ - n) W = hessDefect + bdry` with `W > 0` the Dirichlet energy of the Verdier dual class. If
the interior Hessian defect vanishes on that class and the boundary flux is nonnegative, `λ ≥ n`. -/
theorem lambda_ge_n_of_verdier_coercive (n : ℕ) (lam W hessDefect bdry : ℝ) (hW : 0 < W)
    (hreilly : (lam - n) * W = hessDefect + bdry) (hdef : hessDefect = 0) (hb : 0 ≤ bdry) :
    (n : ℝ) ≤ lam := by
  have h : 0 ≤ (lam - n) * W := by rw [hreilly, hdef]; linarith
  have := nonneg_of_mul_nonneg_left h hW
  linarith

end YauFirstEigenvalue.ChoiWang.Verdier
