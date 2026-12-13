module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.Tactic

/-!
# Pillar 3 — Čech-to-derived spectral sequence on hemisphere covers

* `hemisphere a s = {x : s·x_a > 0}` for `s = ±1`; `hemisphere_cover` proves the `2(n+2)`
  open hemispheres cover `Sⁿ⁺¹` (indeed `ℝⁿ⁺² \ {0}`).
* `convex_iInter_hemisphere`: every finite intersection of hemispheres is the trace on the sphere
  of a convex cone, the geometric input to Leray acyclicity (each nonempty intersection is
  geodesically convex, hence contractible). The sheaf-theoretic acyclicity itself is not formalized.
* `FiveTerm`: the low-degree exact sequence
  `0 → Ȟ¹(𝔘, 𝒥) → H¹(𝒥) → Ȟ⁰(𝔘, ℋ¹(𝒥)) --d₂--> Ȟ²(𝔘, 𝒥)` as linear maps with exactness;
  `FiveTerm.finrank_eq` proves `dim H¹ = dim Ȟ¹ + dim ker d₂`, so `d₂ = 0` gives
  `dim H¹ = dim Ȟ¹ + dim Ȟ⁰(ℋ¹)`.
* `restrictCoord`: `ι* : ℝⁿ⁺² → (Σ → ℝ)`, `v ↦ ⟨v, x(·)⟩`. Under the Frankel-type hypothesis that
  `Σ` lies in no hyperplane, `Ȟ⁰(𝔘, 𝒥_Σ) = ker ι* = 0` (`cech_h0_vanish`) and
  `dim range ι* = n + 2`.
* `dim_En_eq` / `lambda1_eq_n_of_cech`: with `d₂ = 0` and acyclicity bounding `dim E_n ≤ n+2`,
  `dim E_n = n + 2`; with the coordinate bound and the assumed Čech lower bound, `λ₁ = n`.
-/

@[expose] public section

namespace YauFirstEigenvalue.Inequalities.CechHemisphere

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin (n + 2))

/-- The open hemisphere `H_a^s = {x : s · x_a > 0}`, `s ∈ {1, -1}`. -/
def hemisphere (a : Fin (n + 2)) (s : ℝ) : Set 𝔼 := {x | 0 < s * x a}

theorem hemisphere_cover (x : 𝔼) (hx : ‖x‖ = 1) :
    ∃ a, x ∈ hemisphere a 1 ∨ x ∈ hemisphere a (-1) := by
  by_contra h
  push Not at h
  have hz : x = 0 := by
    ext a
    have h1 := (h a).1; have h2 := (h a).2
    simp only [hemisphere, Set.mem_ofPred_eq, not_lt, one_mul, neg_one_mul] at h1 h2
    simp only [PiLp.zero_apply]; linarith
  rw [hz, norm_zero] at hx; exact zero_ne_one hx

/-- Every hemisphere is convex in the ambient space. -/
theorem convex_hemisphere (a : Fin (n + 2)) (s : ℝ) : Convex ℝ (hemisphere a s) := by
  intro x hx y hy t r ht hr htr
  simp only [hemisphere, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul] at hx hy ⊢
  rcases ht.eq_or_lt with h | h
  · subst h; simp only [zero_add] at htr; subst htr; nlinarith
  · nlinarith [mul_pos h hx]

/-- **Leray input.** Any intersection of hemispheres of the cover is convex. -/
theorem convex_iInter_hemisphere {κ : Type*} (f : κ → Fin (n + 2) × ℝ) :
    Convex ℝ (⋂ k, hemisphere (f k).1 (f k).2) :=
  convex_iInter (fun _ => convex_hemisphere _ _)

/-- Antipodal hemispheres are disjoint. -/
theorem hemisphere_antipodal_disjoint (a : Fin (n + 2)) :
    Disjoint (hemisphere (n := n) a 1) (hemisphere a (-1)) := by
  rw [Set.disjoint_left]; intro x h1 h2
  simp only [hemisphere, Set.mem_ofPred_eq] at h1 h2; linarith

/-! ### The five-term exact sequence -/

/-- `0 → A --i--> B --p--> C --d₂--> D`, exact. -/
structure FiveTerm (A B C D : Type*) [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup C] [Module ℝ C] [AddCommGroup D] [Module ℝ D] where
  i : A →ₗ[ℝ] B
  p : B →ₗ[ℝ] C
  d2 : C →ₗ[ℝ] D
  i_inj : Function.Injective i
  exact_B : LinearMap.range i = LinearMap.ker p
  exact_C : LinearMap.range p = LinearMap.ker d2

variable {A B C D : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
  [AddCommGroup C] [Module ℝ C] [AddCommGroup D] [Module ℝ D]

theorem FiveTerm.finrank_eq [FiniteDimensional ℝ B] (F : FiveTerm A B C D) :
    Module.finrank ℝ B = Module.finrank ℝ A + Module.finrank ℝ (LinearMap.ker F.d2) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker F.p
  rw [← F.exact_B, F.exact_C, LinearMap.finrank_range_of_inj F.i_inj] at h1
  omega

/-- Vanishing of the Čech obstruction `d₂ = 0`. -/
theorem FiveTerm.finrank_of_d2_zero [FiniteDimensional ℝ B] [FiniteDimensional ℝ C]
    (F : FiveTerm A B C D) (hd : F.d2 = 0) :
    Module.finrank ℝ B = Module.finrank ℝ A + Module.finrank ℝ C := by
  rw [F.finrank_eq, hd, LinearMap.ker_zero, finrank_top]

/-! ### Frankel nondegeneracy and `Ȟ⁰(𝔘, 𝒥_Σ) = 0` -/

/-- Restriction of linear functions: `ι* v = (p ↦ ⟨v, x p⟩)`. -/
noncomputable def restrictCoord {S : Type*} (x : S → 𝔼) : 𝔼 →ₗ[ℝ] (S → ℝ) where
  toFun v p := inner ℝ v (x p)
  map_add' v w := by ext p; simp [inner_add_left]
  map_smul' c v := by ext p; simp [inner_smul_left]

/-- **`Ȟ⁰(𝔘, 𝒥_Σ) = 0`.** If no nonzero linear function vanishes on `Σ` (Frankel: `Σ` meets
every closed hemisphere and lies in no hyperplane), `ι*` is injective. -/
theorem cech_h0_vanish {S : Type*} (x : S → 𝔼) (hfr : ∀ v : 𝔼, v ≠ 0 → ∃ p, inner ℝ v (x p) ≠ 0) :
    LinearMap.ker (restrictCoord x) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro v hv
  by_contra h
  obtain ⟨p, hp⟩ := hfr v h
  exact hp (congrFun hv p)

theorem finrank_range_restrict {S : Type*} (x : S → 𝔼)
    (hfr : ∀ v : 𝔼, v ≠ 0 → ∃ p, inner ℝ v (x p) ≠ 0) :
    Module.finrank ℝ (LinearMap.range (restrictCoord x)) = n + 2 := by
  rw [LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp (cech_h0_vanish x hfr))]
  simp

/-- **`dim E_n = n + 2`.** `ι*` lands in `E_n` and the (assumed) acyclicity + `d₂ = 0` bound
`dim E_n ≤ n + 2` closes the count. -/
theorem dim_En_eq {S : Type*} (x : S → 𝔼) (En : Submodule ℝ (S → ℝ)) [FiniteDimensional ℝ En]
    (hfr : ∀ v : 𝔼, v ≠ 0 → ∃ p, inner ℝ v (x p) ≠ 0)
    (hin : LinearMap.range (restrictCoord x) ≤ En) (hacyc : Module.finrank ℝ En ≤ n + 2) :
    Module.finrank ℝ En = n + 2 := by
  have := Submodule.finrank_mono hin
  rw [finrank_range_restrict x hfr] at this
  omega

/-- **Čech closure.** Coordinate bound `λ₁ ≤ n` plus the lower bound delivered by the vanishing
Čech obstruction (hypothesis `hcech`) give `λ₁ = n`. -/
theorem lambda1_eq_n_of_cech (lambda1 : ℝ) (d2zero : Prop) (hd2 : d2zero)
    (hcech : d2zero → (n : ℝ) ≤ lambda1) (hup : lambda1 ≤ n) : lambda1 = n :=
  le_antisymm hup (hcech hd2)

end YauFirstEigenvalue.Inequalities.CechHemisphere
