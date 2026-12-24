module

public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import YauFirstEigenvalue.Inequalities.NodalBalance

/-!
# One section decides: Yau's bound for symmetric minimal hypersurfaces

`x : Σⁿ → Sⁿ⁺¹ ⊂ E` is closed and minimal, `-Δ u = λ u`. If `0 < λ < n`, every nodal domain of `u`
meets every great sphere `v^⊥` (`NodalDomain.exists_mem_section`), so `u` takes both signs on every
section `Σ ∩ v^⊥`. Also `u` is even under every reflection symmetry of `Σ`
(`eigenfunction_reflection_invariant`). Hence `λ ≥ n` as soon as the symmetries leave a function no
freedom on one section:

* `dim_le_of_const_on_section`: `u` is constant on one section.
* `dim_le_of_reflections`: reflection symmetries join any two points of one section.
* `dim_le_of_one_orbit`: `Σ` is invariant under `O(F₁) × O(F₂)` and one section is a product of two
  spheres. For `E = F₁ ⊕ F₂ ⊕ ℝ v` this says that the profile curve of `Σ` meets the equator
  `v^⊥` once, as it does if `Σ` is embedded and its profile curve is an arc (two-piece property).
* `dim_le_of_exchange`: one section consists of two orbits, exchanged by a further symmetry `τ`.
  For the minimal hypertori `S^(k-1) × S^(k-1) × S¹ ⊂ S^(2k)` of Carlotto and Schulz,
  `τ (y, z, t) = (z, y, t)` and `h = |y| - |z|`, with `-Δ h = (n + (k - 1) / (|y| |z|)) h`.

The Laplacian enters only through Green's identity on nodal domains, a named hypothesis.
`CohomogeneityOne` proves the same bounds from the ordinary differential equation of the profile
curve, without integrals.
-/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace YauFirstEigenvalue.SectionCriterion

open NodalBalance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {A : Measure X} [A.IsOpenPosMeasure] {x : X → E} {n lam : ℝ} {u : X → ℝ}

/-- **One section decides.** An eigenfunction that is constant on one section `Σ ∩ v^⊥` has
`λ ≥ n`. `N₁` and `N₂` are nodal domains of `u` and `-u`. -/
theorem dim_le_of_const_on_section {N₁ N₂ : Set X} (h₁ : NodalDomain A x n lam u N₁)
    (h₂ : NodalDomain A x n lam (fun p => -u p) N₂) (hx : Continuous x) {v : E} (hv : v ≠ 0)
    (hconst : ∀ p q, ⟪x p, v⟫_ℝ = 0 → ⟪x q, v⟫_ℝ = 0 → u p = u q) : n ≤ lam := by
  by_contra! hlam
  obtain ⟨p, hp, hpv⟩ := h₁.exists_mem_section hx hlam hv
  obtain ⟨q, hq, hqv⟩ := h₂.exists_mem_section hx hlam hv
  linarith [h₁.pos p hp, h₂.pos q hq, hconst p q hpv hqv]

/-! ### Reflection symmetries -/

variable {ι : Type*} {s : ι → X → X} {r : ι → E} {V : Submodule ℝ (X → ℝ)}

/-- `p` and `q` are joined by a chain of the maps `s i`. -/
def SameOrbit (s : ι → X → X) : X → X → Prop :=
  Relation.ReflTransGen fun a b => ∃ i, b = s i a

omit [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem SameOrbit.apply_eq (hu : ∀ i, u ∘ s i = u) {p q : X} (h : SameOrbit s p q) :
    u p = u q := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨i, rfl⟩ := h
    exact ih.trans (congrFun (hu i) _).symm

/-- Reflection symmetries `s i` of `Σ`, with mirrors `(r i)^⊥`, that act on the eigenspace `V`.
Points on the mirror are fixed, which is automatic if `Σ` is embedded. -/
structure ReflectionSymmetries (x : X → E) (V : Submodule ℝ (X → ℝ)) (r : ι → E)
    (s : ι → X → X) : Prop where
  ne_zero : ∀ i, r i ≠ 0
  invol : ∀ i p, s i (s i p) = p
  fix : ∀ i p, ⟪x p, r i⟫_ℝ = 0 → s i p = p
  comp_mem : ∀ i, ∀ w ∈ V, w ∘ s i ∈ V

/-- Below `n`, eigenfunctions are constant on the orbits of the reflection symmetries. -/
theorem ReflectionSymmetries.apply_eq (hs : ReflectionSymmetries x V r s) (hx : Continuous x)
    (hlam : lam < n) (hnodal : ∀ w ∈ V, w ≠ 0 → ∃ N, NodalDomain A x n lam w N) (hu : u ∈ V)
    {p q : X} (h : SameOrbit s p q) : u p = u q :=
  h.apply_eq fun i => eigenfunction_reflection_invariant V hx hlam
    (fun w hw h0 => (hnodal w hw h0).imp fun _ => Or.inl) (hs.ne_zero i) (s i) (hs.invol i)
    (hs.fix i) (hs.comp_mem i) hu

/-- **Reflection criterion.** `V` is an eigenspace whose nonzero members have nodal domains (true
for `λ > 0`, as they have mean zero). If reflection symmetries of `Σ` join any two points of one
section `Σ ∩ v^⊥`, then `λ ≥ n`. -/
theorem dim_le_of_reflections (hs : ReflectionSymmetries x V r s) (hx : Continuous x)
    (hnodal : ∀ w ∈ V, w ≠ 0 → ∃ N, NodalDomain A x n lam w N) (hV : V ≠ ⊥) {v : E} (hv : v ≠ 0)
    (hsec : ∀ p q, ⟪x p, v⟫_ℝ = 0 → ⟪x q, v⟫_ℝ = 0 → SameOrbit s p q) : n ≤ lam := by
  by_contra! hlam
  obtain ⟨u, hu, hu0⟩ := V.ne_bot_iff.1 hV
  obtain ⟨N₁, h₁⟩ := hnodal u hu hu0
  obtain ⟨N₂, h₂⟩ := hnodal (-u) (V.neg_mem hu) (neg_ne_zero.2 hu0)
  exact absurd hlam (not_lt.2 (dim_le_of_const_on_section h₁ h₂ hx hv fun p q hp hq =>
    hs.apply_eq hx hlam hnodal hu (hsec p q hp hq)))

/-! ### Hypersurfaces invariant under `O(F₁) × O(F₂)` -/

section TwoFactors

variable {S : Set E} {F₁ F₂ : Submodule ℝ E}

/-- `S` is preserved by the reflections in the nonzero vectors of `F₁` and of `F₂`, which generate
`O(F₁) × O(F₂)`. -/
def Invariant (S : Set E) (F₁ F₂ : Submodule ℝ E) : Prop :=
  ∀ r : {r : E // r ≠ 0 ∧ (r ∈ F₁ ∨ r ∈ F₂)}, ∀ p ∈ S, (ℝ ∙ r.1)ᗮ.reflection p ∈ S

/-- The reflection in the mirror `r^⊥` as a map of `S`. -/
noncomputable def mirror (hS : Invariant S F₁ F₂) (r : {r : E // r ≠ 0 ∧ (r ∈ F₁ ∨ r ∈ F₂)})
    (p : S) : S :=
  ⟨(ℝ ∙ r.1)ᗮ.reflection p, hS r p p.2⟩

theorem reflectionSymmetries_mirror (hS : Invariant S F₁ F₂) {V : Submodule ℝ (S → ℝ)}
    (hV : ∀ r, ∀ w ∈ V, w ∘ mirror hS r ∈ V) :
    ReflectionSymmetries ((↑) : S → E) V Subtype.val (mirror hS) where
  ne_zero r := r.2.1
  invol _ _ := Subtype.ext (Submodule.reflection_reflection _ _)
  fix _ _ h := Subtype.ext (Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_left.2 h))
  comp_mem := hV

/-- The reflection that exchanges `a` and `a'` fixes `b ⟂ a - a'`. -/
theorem reflection_add {a a' b : E} (h : ‖a‖ = ‖a'‖) (hb : ⟪b, a - a'⟫_ℝ = 0) :
    (ℝ ∙ (a - a'))ᗮ.reflection (a + b) = a' + b := by
  rw [map_add, Submodule.reflection_sub h, Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_left.2 hb)]

/-- Reflections join `a + b` to `a' + b` if `a`, `a'` have the same length and `b ⟂ a - a'`. -/
theorem sameOrbit_mirror (hS : Invariant S F₁ F₂) {p q : S} {a a' b : E}
    (haa' : a - a' ∈ F₁ ∨ a - a' ∈ F₂) (hb : ⟪b, a - a'⟫_ℝ = 0) (h : ‖a‖ = ‖a'‖)
    (hp : (p : E) = a + b) (hq : (q : E) = a' + b) : SameOrbit (mirror hS) p q := by
  by_cases h0 : a - a' = 0
  · have : p = q := Subtype.ext (by rw [hp, hq, sub_eq_zero.1 h0])
    exact this ▸ Relation.ReflTransGen.refl
  · refine Relation.ReflTransGen.single ⟨⟨a - a', h0, haa'⟩, Subtype.ext ?_⟩
    change (q : E) = (ℝ ∙ (a - a'))ᗮ.reflection p
    rw [hp, hq, reflection_add h hb]

/-- **Yau's lower bound for hypersurfaces invariant under `O(F₁) × O(F₂)` whose section by one
great sphere is one product of spheres.** `S` is the hypersurface, `V` an eigenspace that is
preserved by the symmetries and whose nonzero members have nodal domains. -/
theorem dim_le_of_one_orbit [MeasurableSpace S] [OpensMeasurableSpace S] {A : Measure S}
    [A.IsOpenPosMeasure] (hF : F₁ ⟂ F₂) (hS : Invariant S F₁ F₂) {V : Submodule ℝ (S → ℝ)}
    (hV : ∀ r, ∀ w ∈ V, w ∘ mirror hS r ∈ V) (hV0 : V ≠ ⊥)
    (hnodal : ∀ w ∈ V, w ≠ 0 → ∃ N, NodalDomain A ((↑) : S → E) n lam w N) {v : E} (hv : v ≠ 0)
    {ρ₁ ρ₂ : ℝ} (hsec : ∀ p ∈ S, ⟪p, v⟫_ℝ = 0 →
      ∃ a ∈ F₁, ∃ b ∈ F₂, p = a + b ∧ ‖a‖ = ρ₁ ∧ ‖b‖ = ρ₂) : n ≤ lam := by
  refine dim_le_of_reflections (reflectionSymmetries_mirror hS hV) continuous_subtype_val hnodal
    hV0 hv fun p q hp hq => ?_
  obtain ⟨a, ha, b, hb, hpab, h1, h2⟩ := hsec p p.2 hp
  obtain ⟨a', ha', b', hb', hqab, h1', h2'⟩ := hsec q q.2 hq
  have hab : ⟪b, a - a'⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.isOrtho_iff_inner_eq.1 hF) _ (F₁.sub_mem ha ha') _ hb
  have hba : ⟪a', b - b'⟫_ℝ = 0 :=
    (Submodule.isOrtho_iff_inner_eq.1 hF) _ ha' _ (F₂.sub_mem hb hb')
  -- the intermediate point `a' + b`
  have hmid : a' + b ∈ S := by
    by_cases h0 : a - a' = 0
    · rw [← sub_eq_zero.1 h0, ← hpab]
      exact p.2
    · have := hS ⟨a - a', h0, Or.inl (F₁.sub_mem ha ha')⟩ p p.2
      rwa [hpab, reflection_add (h1.trans h1'.symm) hab] at this
  exact (sameOrbit_mirror hS (q := ⟨a' + b, hmid⟩) (Or.inl (F₁.sub_mem ha ha')) hab
    (h1.trans h1'.symm) hpab rfl).trans (sameOrbit_mirror hS (Or.inr (F₂.sub_mem hb hb')) hba
    (h2.trans h2'.symm) (add_comm _ _) (hqab.trans (add_comm _ _)))

end TwoFactors

/-! ### Sections with two orbits -/

/-- Green's identity on a nodal domain `N` of `u`, `-Δ u = lam u`, against `h` with `-Δ h = P h`.
`σ` is the boundary measure `|∂_ν u| ds`. -/
def GreenIdentity (A : Measure X) (lam : ℝ) (u : X → ℝ) (N : Set X) (h P : X → ℝ) : Prop :=
  IntegrableOn (fun p => (P p - lam) * u p * h p) N A ∧ ∃ σ : Measure X,
    (∀ᵐ p ∂σ, p ∈ closure N) ∧ ∫ p in N, (P p - lam) * u p * h p ∂A + ∫ p, h p ∂σ = 0

omit [OpensMeasurableSpace X] [A.IsOpenPosMeasure] in
theorem GreenIdentity.neg {N : Set X} {h P : X → ℝ} (H : GreenIdentity A lam u N h P) :
    GreenIdentity A lam u N (fun p => -h p) P := by
  obtain ⟨hint, σ, hσ, hG⟩ := H
  refine ⟨by simpa using hint.neg, σ, hσ, ?_⟩
  simp only [mul_neg, integral_neg]
  linarith

/-- A function with `-Δ h = P h` and `P > λ` is not positive on a nodal domain. -/
theorem GreenIdentity.not_pos {N : Set X} {h P : X → ℝ} (H : GreenIdentity A lam u N h P)
    (hN : IsOpen N) (hne : N.Nonempty) (hu : ∀ p ∈ N, 0 < u p) (hh : Continuous h)
    (hP : ∀ p, lam < P p) : ¬ ∀ p ∈ N, 0 < h p := by
  intro hpos
  obtain ⟨hint, σ, hσ, hG⟩ := H
  obtain ⟨p, hp⟩ := hne
  have h1 := setIntegral_mul_pos hN hh (fun q hq => mul_pos (sub_pos.2 (hP q)) (hu q hq))
    (fun q hq => (hpos q hq).le) ⟨p, hp, (hpos p hp).ne'⟩ hint
  linarith [integral_closure_nonneg hh hσ fun q hq => (hpos q hq).le]

/-- **Exchange criterion.** Suppose the reflections join any two points of a section only up to a
further symmetry `τ`. The part of an eigenfunction that is even under `τ` is still constant on the
section. The odd part vanishes where `h = 0`, if there `p` and `τ p` lie in one orbit, so a nodal
domain lies on one side of `h = 0`; this is impossible if `-Δ h = P h` with `P ≥ n`. -/
theorem dim_le_of_exchange (hs : ReflectionSymmetries x V r s) (hx : Continuous x)
    (hnodal : ∀ w ∈ V, w ≠ 0 → ∃ N, NodalDomain A x n lam w N) (hV : V ≠ ⊥) {v : E} (hv : v ≠ 0)
    {τ : X → X} (hτ : ∀ p, τ (τ p) = p) (hVτ : ∀ w ∈ V, w ∘ τ ∈ V)
    (hsec : ∀ p q, ⟪x p, v⟫_ℝ = 0 → ⟪x q, v⟫_ℝ = 0 → SameOrbit s p q ∨ SameOrbit s p (τ q))
    {h P : X → ℝ} (hh : Continuous h) (hP : ∀ p, n ≤ P p)
    (hgreen : ∀ w ∈ V, ∀ N, NodalDomain A x n lam w N → GreenIdentity A lam w N h P)
    (hzero : ∀ p, h p = 0 → SameOrbit s p (τ p)) : n ≤ lam := by
  by_contra! hlam
  obtain ⟨u, hu, hu0⟩ := V.ne_bot_iff.1 hV
  have horb : ∀ w ∈ V, ∀ p q, SameOrbit s p q → w p = w q := fun w hw p q =>
    hs.apply_eq hx hlam hnodal hw
  -- the even part vanishes
  have heven : u + u ∘ τ = 0 := by
    by_contra hw0
    have hw := V.add_mem hu (hVτ u hu)
    obtain ⟨N₁, h₁⟩ := hnodal _ hw hw0
    obtain ⟨N₂, h₂⟩ := hnodal _ (V.neg_mem hw) (neg_ne_zero.2 hw0)
    refine absurd hlam (not_lt.2 (dim_le_of_const_on_section h₁ h₂ hx hv fun p q hp hq => ?_))
    rcases hsec p q hp hq with H | H
    · exact horb _ hw p q H
    · rw [horb _ hw p _ H]
      simp [hτ, add_comm]
  -- so `u` is odd and vanishes where `h` does
  have hu_zero : ∀ p, h p = 0 → u p = 0 := fun p hp => by
    have h1 := horb u hu _ _ (hzero p hp)
    have h2 := congrFun heven p
    simp only [Pi.add_apply, Function.comp_apply, Pi.zero_apply] at h2
    linarith
  obtain ⟨N, hN⟩ := hnodal u hu hu0
  obtain ⟨p, hp, -⟩ := hN.full v hv
  have hG := hgreen u hu N hN
  have hP' : ∀ p, lam < P p := fun p => hlam.trans_le (hP p)
  have hne : ∀ q ∈ N, h q ≠ 0 := fun q hq h0 => (hN.pos q hq).ne' (hu_zero q h0)
  -- `h` has one sign on `N`
  rcases lt_or_gt_of_ne (hne p hp) with h0 | h0
  · refine hG.neg.not_pos hN.isOpen ⟨p, hp⟩ hN.pos hh.neg hP' fun q hq => neg_pos.2 ?_
    by_contra! hq0
    obtain ⟨t, ht, ht0⟩ := hN.isPreconnected.intermediate_value hp hq hh.continuousOn ⟨h0.le, hq0⟩
    exact hne t ht ht0
  · refine hG.not_pos hN.isOpen ⟨p, hp⟩ hN.pos hh hP' fun q hq => ?_
    by_contra! hq0
    obtain ⟨t, ht, ht0⟩ := hN.isPreconnected.intermediate_value hq hp hh.continuousOn ⟨hq0, h0.le⟩
    exact hne t ht ht0

end YauFirstEigenvalue.SectionCriterion
