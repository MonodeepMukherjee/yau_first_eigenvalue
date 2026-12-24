module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic

/-!
# Nodal domains of a counterexample surround the origin

Let `x : Σⁿ → Sⁿ⁺¹ ⊂ E` be closed and minimal and let `-Δ u = λ u` with `λ < n`. On a nodal
domain `N` (`u > 0`) Green's identity with the coordinates, `-Δ x = n x`, reads

`(n - λ) ∫_N u x + ∫_∂N |∂_ν u| x = 0`,

a *positive* measure on the closure of `N` with barycentre `0`. Consequences:

* `NodalDomain.exists_neg`, `NodalDomain.zero_mem_interior`: `N` lies in no closed hemisphere, and
  `0` is interior to the convex hull of `x(N)`. No embeddedness is used.
* `NodalDomain.exists_mem_section`: so `N` meets every great sphere, and `u` takes both signs on
  every section `Σ ∩ v^⊥`. `SectionCriterion` draws the consequences for symmetric `Σ`.
* `nodalSet_surrounds`: if every open hemisphere cuts `Σ` in a connected set (Ros' two-piece
  property, where embeddedness enters), the *nodal set* also surrounds the origin.
* `odd_eigenfunction_false`, `eigenfunction_reflection_invariant`: an eigenfunction with `λ < n` is
  even under every reflection symmetry. No fundamental domain and no Courant theorem is needed.
-/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace YauFirstEigenvalue.NodalBalance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Convex geometry -/

/-- If no closed half-space through `0` contains `S`, then `0` is interior to its convex hull. -/
theorem zero_mem_interior_convexHull [FiniteDimensional ℝ E] {S : Set E} (hne : S.Nonempty)
    (h : ∀ v : E, v ≠ 0 → ∃ s ∈ S, ⟪s, v⟫_ℝ < 0) : (0 : E) ∈ interior (convexHull ℝ S) := by
  have hvec : vectorSpan ℝ S = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro v hv
    by_contra hv0
    obtain ⟨s, hs, hsv⟩ := h v hv0
    obtain ⟨t, ht, htv⟩ := h (-v) (neg_ne_zero.2 hv0)
    have h0 := (Submodule.mem_orthogonal _ v).1 hv _ (vsub_mem_vectorSpan ℝ hs ht)
    rw [vsub_eq_sub, inner_sub_left] at h0
    rw [inner_neg_right] at htv
    linarith
  have hint : (interior (convexHull ℝ S)).Nonempty := by
    rw [interior_convexHull_nonempty_iff_affineSpan_eq_top]
    exact (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ E E hne).2 hvec
  by_contra h0
  have hconv := convex_convexHull ℝ S
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hconv.interior isOpen_interior h0
  rw [map_zero] at hf
  have hfS : ∀ s ∈ S, f s ≤ 0 := by
    intro s hs
    have hs' : s ∈ closure (interior (convexHull ℝ S)) := by
      rw [hconv.closure_interior_eq_closure_of_nonempty_interior hint]
      exact subset_closure (subset_convexHull ℝ S hs)
    exact closure_minimal (fun a ha => (hf a ha).le)
      (isClosed_le f.continuous continuous_const) hs'
  set w := (InnerProductSpace.toDual ℝ E).symm f with hw
  have hwf : ∀ s, ⟪s, w⟫_ℝ = f s := fun s => by
    rw [real_inner_comm, hw, InnerProductSpace.toDual_symm_apply]
  have hw0 : w ≠ 0 := by
    intro hz
    obtain ⟨a, ha⟩ := hint
    have h1 := hf a ha
    rw [← hwf a, hz, inner_zero_right] at h1
    exact lt_irrefl _ h1
  obtain ⟨s, hs, hsv⟩ := h (-w) (neg_ne_zero.2 hw0)
  rw [inner_neg_right, hwf] at hsv
  linarith [hfS s hs]

/-! ### Nodal domains -/

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- `N` is a nodal domain on which `u > 0`, for an eigenvalue `lam` on a minimal `x : Σⁿ → Sⁿ⁺¹`.
`green` is Green's identity on `N` against the coordinates (a classical input): `σ` is the
boundary measure `|∂_ν u| ds`. `full` says that `N` lies in no great sphere. -/
structure NodalDomain (A : Measure X) (x : X → E) (n lam : ℝ) (u : X → ℝ) (N : Set X) : Prop where
  isOpen : IsOpen N
  isPreconnected : IsPreconnected N
  pos : ∀ p ∈ N, 0 < u p
  integrable : ∀ v, IntegrableOn (fun p => u p * ⟪x p, v⟫_ℝ) N A
  full : ∀ v : E, v ≠ 0 → ∃ p ∈ N, ⟪x p, v⟫_ℝ ≠ 0
  green : ∃ σ : Measure X, (∀ᵐ p ∂σ, p ∈ closure N) ∧
    ∀ v, (n - lam) * ∫ p in N, u p * ⟪x p, v⟫_ℝ ∂A + ∫ p, ⟪x p, v⟫_ℝ ∂σ = 0

variable [OpensMeasurableSpace X] {A : Measure X} [A.IsOpenPosMeasure] {x : X → E} {n lam : ℝ}
  {u : X → ℝ} {N : Set X}

/-- Interior term of Green's identity: a positive weight `w` integrates `h ≥ 0`, `h ≢ 0`, to a
positive number. -/
theorem setIntegral_mul_pos {w h : X → ℝ} (hN : IsOpen N) (hh : Continuous h)
    (hw : ∀ p ∈ N, 0 < w p) (hge : ∀ p ∈ N, 0 ≤ h p) (hne : ∃ p ∈ N, h p ≠ 0)
    (hint : IntegrableOn (fun p => w p * h p) N A) : 0 < ∫ p in N, w p * h p ∂A := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' hN.measurableSet).2 (Filter.Eventually.of_forall
      fun q hq => mul_nonneg (hw q hq).le (hge q hq))) hint]
  obtain ⟨p, hp, hp0⟩ := hne
  have hopen : IsOpen ({q | 0 < h q} ∩ N) := (isOpen_lt continuous_const hh).inter hN
  refine (hopen.measure_pos A ⟨p, (hge p hp).lt_of_ne' hp0, hp⟩).trans_le (measure_mono ?_)
  exact fun q hq => ⟨(mul_pos (hw q hq.2) hq.1).ne', hq.2⟩

omit [A.IsOpenPosMeasure] [OpensMeasurableSpace X] in
/-- Boundary term of Green's identity: `h ≥ 0` on `N` integrates to `≥ 0` over `∂N`. -/
theorem integral_closure_nonneg {σ : Measure X} {h : X → ℝ} (hh : Continuous h)
    (hσ : ∀ᵐ p ∂σ, p ∈ closure N) (hge : ∀ p ∈ N, 0 ≤ h p) : 0 ≤ ∫ p, h p ∂σ :=
  integral_nonneg_of_ae (hσ.mono fun _ hp => closure_minimal (t := {q | 0 ≤ h q})
    (fun q hq => hge q hq) (isClosed_le continuous_const hh) hp)

/-- **A nodal domain with `λ < n` lies in no closed hemisphere.** -/
theorem NodalDomain.exists_neg (hN : NodalDomain A x n lam u N) (hx : Continuous x)
    (hlam : lam < n) {v : E} (hv : v ≠ 0) : ∃ p ∈ N, ⟪x p, v⟫_ℝ < 0 := by
  by_contra! hge
  have hc : Continuous fun p => ⟪x p, v⟫_ℝ := hx.inner continuous_const
  obtain ⟨σ, hσ, hG⟩ := hN.green
  have hpos := setIntegral_mul_pos hN.isOpen hc hN.pos hge (hN.full v hv) (hN.integrable v)
  linarith [hG v, mul_pos (sub_pos.2 hlam) hpos, integral_closure_nonneg hc hσ hge]

/-- **A nodal domain with `λ < n` meets every great sphere `v^⊥`.** -/
theorem NodalDomain.exists_mem_section (hN : NodalDomain A x n lam u N) (hx : Continuous x)
    (hlam : lam < n) {v : E} (hv : v ≠ 0) : ∃ p ∈ N, ⟪x p, v⟫_ℝ = 0 := by
  obtain ⟨p, hp, hpv⟩ := hN.exists_neg hx hlam hv
  obtain ⟨q, hq, hqv⟩ := hN.exists_neg hx hlam (neg_ne_zero.2 hv)
  rw [inner_neg_right, neg_lt_zero] at hqv
  have hc : Continuous fun p => ⟪x p, v⟫_ℝ := hx.inner continuous_const
  exact hN.isPreconnected.intermediate_value hp hq hc.continuousOn ⟨hpv.le, hqv.le⟩

/-- **Nodal domains surround the origin**: `0` is interior to the convex hull of `x(N)`. -/
theorem NodalDomain.zero_mem_interior [FiniteDimensional ℝ E] [Nontrivial E]
    (hN : NodalDomain A x n lam u N) (hx : Continuous x) (hlam : lam < n) :
    (0 : E) ∈ interior (convexHull ℝ (x '' N)) := by
  have h : ∀ v : E, v ≠ 0 → ∃ s ∈ x '' N, ⟪s, v⟫_ℝ < 0 := fun v hv => by
    obtain ⟨p, hp, h⟩ := hN.exists_neg hx hlam hv
    exact ⟨x p, mem_image_of_mem x hp, h⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨s, hs, -⟩ := h v hv
  exact zero_mem_interior_convexHull ⟨s, hs⟩ h

/-- **The nodal set of a counterexample surrounds the origin.** `htwo` is Ros' two-piece property
of embedded minimal hypersurfaces. `N₁` and `N₂` are nodal domains of `u` and `-u`. -/
theorem nodalSet_surrounds [FiniteDimensional ℝ E] [Nontrivial E] {N₁ N₂ : Set X}
    (h₁ : NodalDomain A x n lam u N₁) (h₂ : NodalDomain A x n lam (fun p => -u p) N₂)
    (hx : Continuous x) (hu : Continuous u) (hlam : lam < n)
    (htwo : ∀ v : E, v ≠ 0 → IsPreconnected {p | ⟪x p, v⟫_ℝ < 0}) :
    (0 : E) ∈ interior (convexHull ℝ (x '' {p | u p = 0})) := by
  have h : ∀ v : E, v ≠ 0 → ∃ s ∈ x '' {p | u p = 0}, ⟪s, v⟫_ℝ < 0 := by
    intro v hv
    obtain ⟨p, hp, hpv⟩ := h₁.exists_neg hx hlam hv
    obtain ⟨q, hq, hqv⟩ := h₂.exists_neg hx hlam hv
    by_contra! hno
    obtain ⟨r, -, hr1, hr2⟩ := htwo v hv {p | 0 < u p} {p | u p < 0}
      (isOpen_lt continuous_const hu) (isOpen_lt hu continuous_const)
      (fun r hr => by
        rcases lt_trichotomy (u r) 0 with h | h | h
        · exact Or.inr h
        · exact absurd hr (hno (x r) (mem_image_of_mem x h)).not_gt
        · exact Or.inl h)
      ⟨p, hpv, h₁.pos p hp⟩ ⟨q, hqv, neg_pos.1 (h₂.pos q hq)⟩
    rw [mem_ofPred_eq] at hr1 hr2
    exact lt_asymm hr1 hr2
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨s, hs, -⟩ := h v hv
  exact zero_mem_interior_convexHull ⟨s, hs⟩ h

/-! ### Reflection symmetries -/

/-- **No odd eigenfunction below `n`.** `s` is a symmetry of `Σ` that fixes the points on the
mirror `v^⊥` (automatic for a reflection symmetry of an embedded `Σ`). If `u ∘ s = -u`, a nodal
domain cannot cross the mirror, so it lies in a hemisphere. -/
theorem odd_eigenfunction_false (hN : NodalDomain A x n lam u N) (hx : Continuous x)
    (hlam : lam < n) {v : E} (hv : v ≠ 0) (s : X → X) (hfix : ∀ p, ⟪x p, v⟫_ℝ = 0 → s p = p)
    (hodd : ∀ p, u (s p) = -u p) : False := by
  obtain ⟨r, hr, hr0⟩ := hN.exists_mem_section hx hlam hv
  have h1 := hodd r
  rw [hfix r hr0] at h1
  linarith [hN.pos r hr]

/-- **Eigenfunctions below `n` are even under every reflection symmetry.** `V` is the
`lam`-eigenspace; `hnodal` says that a nonzero eigenfunction has a nodal domain up to sign. This
proves, for `λ < n`, the step that `ChoeSoret.choeSoret_invariant` takes as a hypothesis. -/
theorem eigenfunction_reflection_invariant (V : Submodule ℝ (X → ℝ)) (hx : Continuous x)
    (hlam : lam < n)
    (hnodal : ∀ w ∈ V, w ≠ 0 → ∃ N, NodalDomain A x n lam w N ∨
      NodalDomain A x n lam (fun p => -w p) N)
    {v : E} (hv : v ≠ 0) (s : X → X) (hs : ∀ p, s (s p) = p)
    (hfix : ∀ p, ⟪x p, v⟫_ℝ = 0 → s p = p) (hV : ∀ w ∈ V, w ∘ s ∈ V) (hu : u ∈ V) :
    u ∘ s = u := by
  by_contra hne
  have hodd : ∀ p, (u - u ∘ s) (s p) = -(u - u ∘ s) p := fun p => by simp [hs p]
  obtain ⟨N, h | h⟩ := hnodal (u - u ∘ s) (V.sub_mem hu (hV u hu)) (sub_ne_zero.2 (Ne.symm hne))
  · exact odd_eigenfunction_false h hx hlam hv s hfix hodd
  · exact odd_eigenfunction_false h hx hlam hv s hfix fun p => by rw [hodd p]

end YauFirstEigenvalue.NodalBalance
