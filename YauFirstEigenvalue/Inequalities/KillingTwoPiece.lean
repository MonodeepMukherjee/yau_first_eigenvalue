module

public import YauFirstEigenvalue.Inequalities.KillingBalance

/-!
# Rotations and the two-piece property

Let `-Δ f = λ f` on a closed minimal `Σ`, with `λ < n`, nodal domains `N₁` (`f > 0`), `N₂`
(`f < 0`) and nodal set `Z = {f = 0}`. For a rotation `A` let `u = ⟨A x, ν⟩`. By `KillingBalance`
both nodal domains meet `{u > 0}` and `{u < 0}`. This file adds connectedness.

* `both_signs_on_zero_set`: `f` takes both signs on `{u = 0}`. Hence `dim_le_of_const_on_axis`:
  if `f` is constant on `{u = 0}` for *one* rotation, then `λ ≥ n`. No two-piece property is used.
* `zero_set_meets_side`: if `{u > 0}` is connected, then `Z` meets it.
* `gauss_nodalSet_surrounds`: if this holds for all rotations, the bivector `x ∧ ν` of the nodal
  *set* surrounds the origin.
* `zero_set_meets_both`: with Ros' two-piece property for one great sphere and connectedness for
  one rotation, `Z` meets both sides of both.

Ros' theorem gives connectedness for the coordinates only. For rotations it is a hypothesis, and
numerically it fails for some rotations of embedded surfaces.
-/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace YauFirstEigenvalue.Killing

open NodalBalance

section Topology

variable {X : Type*} [TopologicalSpace X] {f w : X → ℝ} {P : Set X}

/-- A continuous `f` that takes both signs on a connected set has a zero there. -/
theorem exists_zero_of_signs (hf : Continuous f) (hP : IsPreconnected P)
    (hpos : ∃ p ∈ P, 0 < f p) (hneg : ∃ p ∈ P, f p < 0) : ∃ p ∈ P, f p = 0 := by
  obtain ⟨p, hp, hp0⟩ := hpos
  obtain ⟨q, hq, hq0⟩ := hneg
  exact hP.intermediate_value hq hp hf.continuousOn ⟨hq0.le, hp0.le⟩

end Topology

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [μ.IsOpenPosMeasure] {f a u : X → ℝ} {n lam : ℝ} {N N₁ N₂ : Set X}

/-- `N` is a nodal domain of `f` (`f > 0` on `N`), with Green's identity between `f` and the
normal part `u` of one rotation. `σ = |∂_η f| ds` is the boundary measure. -/
structure RotationDomain (μ : Measure X) (a u : X → ℝ) (n lam : ℝ) (f : X → ℝ) (N : Set X) :
    Prop where
  isOpen : IsOpen N
  isPreconnected : IsPreconnected N
  pos : ∀ p ∈ N, 0 < f p
  integrable : IntegrableOn (fun p => (a p + n - lam) * f p * u p) N μ
  moves : ∃ p ∈ N, u p ≠ 0
  green : ∃ σ : Measure X, (∀ᵐ p ∂σ, p ∈ closure N) ∧
    ∫ p in N, (a p + n - lam) * f p * u p ∂μ + ∫ p, u p ∂σ = 0

theorem RotationDomain.changes_sign (h : RotationDomain μ a u n lam f N) (hu : Continuous u)
    (ha : ∀ p, 0 ≤ a p) (hlam : lam < n) : (∃ p ∈ N, u p < 0) ∧ ∃ p ∈ N, 0 < u p := by
  obtain ⟨σ, hσ, hG⟩ := h.green
  exact killing_changes_sign hu h.isOpen h.pos ha hlam hσ h.integrable h.moves hG

theorem RotationDomain.exists_zero (h : RotationDomain μ a u n lam f N) (hu : Continuous u)
    (ha : ∀ p, 0 ≤ a p) (hlam : lam < n) : ∃ p ∈ N, u p = 0 := by
  obtain ⟨hneg, hpos⟩ := h.changes_sign hu ha hlam
  exact exists_zero_of_signs hu h.isPreconnected hpos hneg

/-- **An eigenfunction with `λ < n` takes both signs on `{u = 0}`**, for every rotation that moves
both nodal domains. -/
theorem both_signs_on_zero_set (h₁ : RotationDomain μ a u n lam f N₁)
    (h₂ : RotationDomain μ a u n lam (fun p => -f p) N₂) (hu : Continuous u)
    (ha : ∀ p, 0 ≤ a p) (hlam : lam < n) :
    (∃ p, u p = 0 ∧ 0 < f p) ∧ ∃ p, u p = 0 ∧ f p < 0 := by
  obtain ⟨p, hp, hp0⟩ := h₁.exists_zero hu ha hlam
  obtain ⟨q, hq, hq0⟩ := h₂.exists_zero hu ha hlam
  exact ⟨⟨p, hp0, h₁.pos p hp⟩, ⟨q, hq0, neg_pos.1 (h₂.pos q hq)⟩⟩

/-- **One rotation decides.** An eigenfunction that is constant on `{u = 0}` has `λ ≥ n`. -/
theorem dim_le_of_const_on_axis (h₁ : RotationDomain μ a u n lam f N₁)
    (h₂ : RotationDomain μ a u n lam (fun p => -f p) N₂) (hu : Continuous u)
    (ha : ∀ p, 0 ≤ a p) (hconst : ∀ p q, u p = 0 → u q = 0 → f p = f q) : n ≤ lam := by
  by_contra! hlam
  obtain ⟨⟨p, hp, hfp⟩, q, hq, hfq⟩ := both_signs_on_zero_set h₁ h₂ hu ha hlam
  linarith [hconst p q hp hq]

/-- **The nodal set meets every connected side of a rotation.** -/
theorem zero_set_meets_side (h₁ : RotationDomain μ a u n lam f N₁)
    (h₂ : RotationDomain μ a u n lam (fun p => -f p) N₂) (hu : Continuous u) (hf : Continuous f)
    (ha : ∀ p, 0 ≤ a p) (hlam : lam < n) (hconn : IsPreconnected {p | 0 < u p}) :
    ∃ p, 0 < u p ∧ f p = 0 := by
  obtain ⟨p, hp, hp0⟩ := (h₁.changes_sign hu ha hlam).2
  obtain ⟨q, hq, hq0⟩ := (h₂.changes_sign hu ha hlam).2
  exact exists_zero_of_signs hf hconn ⟨p, hp0, h₁.pos p hp⟩ ⟨q, hq0, neg_pos.1 (h₂.pos q hq)⟩

/-- **Ros' two-piece property and a rotation together.** `x` is the immersion; `htwo` is the
two-piece property for the great sphere `v^⊥`, `hrot` the same statement for the rotation. Then
the nodal set has points on both sides of `v^⊥` and is pushed to both sides by the rotation. -/
theorem zero_set_meets_both {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : X → E} {v : E} (hv : v ≠ 0) (hx : Continuous x)
    (c₁ : NodalDomain μ x n lam f N₁) (c₂ : NodalDomain μ x n lam (fun p => -f p) N₂)
    (h₁ : RotationDomain μ a u n lam f N₁)
    (h₂ : RotationDomain μ a u n lam (fun p => -f p) N₂) (hu : Continuous u) (hf : Continuous f)
    (ha : ∀ p, 0 ≤ a p) (hlam : lam < n)
    (htwo : IsPreconnected {p | ⟪x p, v⟫_ℝ < 0} ∧ IsPreconnected {p | 0 < ⟪x p, v⟫_ℝ})
    (hrot : IsPreconnected {p | u p < 0} ∧ IsPreconnected {p | 0 < u p}) :
    ((∃ p, ⟪x p, v⟫_ℝ < 0 ∧ f p = 0) ∧ ∃ p, 0 < ⟪x p, v⟫_ℝ ∧ f p = 0) ∧
      (∃ p, u p < 0 ∧ f p = 0) ∧ ∃ p, 0 < u p ∧ f p = 0 := by
  have pos : ∀ {M g}, NodalDomain μ x n lam g M → ∃ p ∈ M, 0 < ⟪x p, v⟫_ℝ := fun h => by
    obtain ⟨p, hp, hp0⟩ := h.exists_neg hx hlam (neg_ne_zero.2 hv)
    exact ⟨p, hp, by simpa using hp0⟩
  refine ⟨⟨?_, ?_⟩, ?_, zero_set_meets_side h₁ h₂ hu hf ha hlam hrot.2⟩
  · obtain ⟨p, hp, hp0⟩ := c₁.exists_neg hx hlam hv
    obtain ⟨q, hq, hq0⟩ := c₂.exists_neg hx hlam hv
    exact exists_zero_of_signs hf htwo.1 ⟨p, hp0, c₁.pos p hp⟩ ⟨q, hq0, neg_pos.1 (c₂.pos q hq)⟩
  · obtain ⟨p, hp, hp0⟩ := pos c₁
    obtain ⟨q, hq, hq0⟩ := pos c₂
    exact exists_zero_of_signs hf htwo.2 ⟨p, hp0, c₁.pos p hp⟩ ⟨q, hq0, neg_pos.1 (c₂.pos q hq)⟩
  · obtain ⟨p, hp, hp0⟩ := (h₁.changes_sign hu ha hlam).1
    obtain ⟨q, hq, hq0⟩ := (h₂.changes_sign hu ha hlam).1
    exact exists_zero_of_signs hf hrot.1 ⟨p, hp0, h₁.pos p hp⟩ ⟨q, hq0, neg_pos.1 (h₂.pos q hq)⟩

/-- **The Gauss image of the nodal set surrounds the origin**, if every rotation has connected
sides (`hrot`). `G = x ∧ ν`, so `⟨G, A⟩ = u_A`. -/
theorem gauss_nodalSet_surrounds {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [Nontrivial W] {G : X → W} (hG : Continuous G) (hf : Continuous f)
    (ha : ∀ p, 0 ≤ a p) (hlam : lam < n)
    (h₁ : ∀ A : W, A ≠ 0 → RotationDomain μ a (fun p => ⟪G p, A⟫_ℝ) n lam f N₁)
    (h₂ : ∀ A : W, A ≠ 0 → RotationDomain μ a (fun p => ⟪G p, A⟫_ℝ) n lam (fun p => -f p) N₂)
    (hrot : ∀ A : W, A ≠ 0 → IsPreconnected {p | 0 < ⟪G p, A⟫_ℝ}) :
    (0 : W) ∈ interior (convexHull ℝ (G '' {p | f p = 0})) := by
  have h : ∀ A : W, A ≠ 0 → ∃ s ∈ G '' {p | f p = 0}, ⟪s, A⟫_ℝ < 0 := fun A hA => by
    have hA' : -A ≠ 0 := neg_ne_zero.2 hA
    obtain ⟨p, hp, hp0⟩ := zero_set_meets_side (h₁ _ hA') (h₂ _ hA')
      (hG.inner continuous_const) hf ha hlam (hrot _ hA')
    exact ⟨G p, mem_image_of_mem G hp0, by simpa using hp⟩
  obtain ⟨A, hA⟩ := exists_ne (0 : W)
  obtain ⟨s, hs, -⟩ := h A hA
  exact zero_mem_interior_convexHull ⟨s, hs⟩ h

end YauFirstEigenvalue.Killing
