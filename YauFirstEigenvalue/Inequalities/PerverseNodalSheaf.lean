module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.SetNotation
public import Mathlib.Tactic

/-!
# Pillar 2 — Perverse sheaves on stratified nodal sets

For an eigenfunction `u` on `Σ` with gradient-vanishing predicate `crit`, `NodalStratification`
splits `Σ` into the nodal domains `U₊ = {u > 0}`, `U₋ = {u < 0}`, the regular nodal stratum
`Γ_reg = {u = 0, ∇u ≠ 0}` and the singular locus `Γ_sing = {u = 0, ∇u = 0}`.

* `strata_cover`, `strata_disjoint`: the four strata partition `Σ` (proved).
* `IntermediateExtension`: the intermediate extension `j_{!*} ℝ_{U₊ ⊔ U₋}[n]` is modelled by its
  `IH⁰`, whose dimension is the number of connected components of `U₊ ⊔ U₋` that survive
  across `Γ_sing` (codimension `≥ 2`, so the intermediate extension does not glue them).
  The vanishing-cycle sheaf `φ_u` is recorded by its support `Γ`.
* `courant_two_domain`: Courant's nodal theorem (`≤ 2` domains, a hypothesis) plus a sign change
  (`U₊, U₋ ≠ ∅`) gives `dim IH⁰ = 2`.
* `lambda1_ge_n_of_two_piece_equators`: **conditional** Hersch-type link. The oscillation
  principle (`λ < n` forces some equatorial cut into `≥ 3` perverse pieces) is a hypothesis,
  not a theorem; with it, two-piece equatorial cuts give `λ₁ ≥ n`.

Constructible/perverse sheaves are **not** formalized in Mathlib; only this combinatorial shadow is.
-/

@[expose] public section

namespace YauFirstEigenvalue.Inequalities.PerverseNodal

/-- The nodal stratification of `Σ` defined by `u` and the critical-point predicate `crit`. -/
structure NodalStratification (S : Type*) where
  u : S → ℝ
  crit : S → Prop

variable {S : Type*} (N : NodalStratification S)

namespace NodalStratification

def Uplus : Set S := {p | 0 < N.u p}
def Uminus : Set S := {p | N.u p < 0}
def Greg : Set S := {p | N.u p = 0 ∧ ¬ N.crit p}
def Gsing : Set S := {p | N.u p = 0 ∧ N.crit p}
/-- The nodal set `Γ = Γ_reg ∪ Γ_sing`, support of the vanishing cycles `φ_u`. -/
def Gamma : Set S := {p | N.u p = 0}

theorem strata_cover : N.Uplus ∪ N.Uminus ∪ N.Greg ∪ N.Gsing = Set.univ := by
  ext p
  simp only [Uplus, Uminus, Greg, Gsing, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ,
    iff_true]
  rcases lt_trichotomy (N.u p) 0 with h | h | h
  · exact Or.inl (Or.inl (Or.inr h))
  · by_cases hc : N.crit p
    · exact Or.inr ⟨h, hc⟩
    · exact Or.inl (Or.inr ⟨h, hc⟩)
  · exact Or.inl (Or.inl (Or.inl h))

theorem strata_disjoint :
    Disjoint N.Uplus N.Uminus ∧ Disjoint (N.Uplus ∪ N.Uminus) N.Gamma ∧
      Disjoint N.Greg N.Gsing := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Set.disjoint_left]; intro p h1 h2
    simp only [Uplus, Uminus, Set.mem_ofPred_eq] at h1 h2; linarith
  · rw [Set.disjoint_left]; intro p h1 h2
    simp only [Uplus, Uminus, Gamma, Set.mem_union, Set.mem_ofPred_eq] at h1 h2
    rcases h1 with h | h <;> linarith
  · rw [Set.disjoint_left]; intro p h1 h2
    exact h1.2 h2.2

theorem gamma_eq : N.Gamma = N.Greg ∪ N.Gsing := by
  ext p; simp only [Gamma, Greg, Gsing, Set.mem_union, Set.mem_ofPred_eq]; tauto

end NodalStratification

/-- `IH⁰(Σ, j_{!*} ℝ_{U₊ ⊔ U₋})` recorded by its dimension: the number of nodal domains. -/
structure IntermediateExtension where
  ih0 : ℕ
  /-- Codimension of the singular stratum, `≥ 2`. -/
  codimSing : ℕ
  codim_ge : 2 ≤ codimSing

/-- **Courant two-domain perverse count.** -/
theorem courant_two_domain (S : Type*) (N : NodalStratification S) (J : IntermediateExtension)
    (hcourant : J.ih0 ≤ 2) (hplus : N.Uplus.Nonempty) (hminus : N.Uminus.Nonempty)
    (hsign : N.Uplus.Nonempty → N.Uminus.Nonempty → 2 ≤ J.ih0) : J.ih0 = 2 :=
  le_antisymm hcourant (hsign hplus hminus)

/-- **Conditional Hersch link.** If every equatorial cut `{x_a = 0}` has `dim IH⁰ = 2`, and the
(assumed) oscillation principle says `λ₁ < n` would force a cut with `≥ 3` pieces, then
`λ₁ ≥ n`. -/
theorem lambda1_ge_n_of_two_piece_equators {ι : Type*} (n : ℕ) (lambda1 : ℝ)
    (cut : ι → IntermediateExtension) (htwo : ∀ a, (cut a).ih0 = 2)
    (hosc : lambda1 < n → ∃ a, 3 ≤ (cut a).ih0) : (n : ℝ) ≤ lambda1 := by
  by_contra h
  obtain ⟨a, ha⟩ := hosc (lt_of_not_ge h)
  have := htwo a
  omega

end YauFirstEigenvalue.Inequalities.PerverseNodal
