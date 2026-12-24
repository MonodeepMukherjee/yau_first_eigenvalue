module

public import Mathlib.Algebra.Field.Periodic
public import YauFirstEigenvalue.Inequalities.CohomogeneityOne

/-!
# Yau's equality for closed profile curves without an invariant coordinate

`CohomogeneityOne` treats hypersurfaces invariant under `O(k₀) × O(k₁)`, where the height `z` is an
invariant eigenfunction with eigenvalue `n`. With three factors `O(k₀) × O(k₁) × O(k₂)` no
coordinate is invariant, and nothing forces the invariant eigenvalues to be at least `n`. Here the
invariant eigenvalues are governed by the Sturm–Liouville problem `-(V U')' = lam V U` on a closed
profile curve, with `V = ∏ rᵢ^mᵢ`. Two sufficient conditions for `λ₁ = n`:

* `isLeast_dim_of_barrier`: if any two points within one period bound an arc carrying a positive
  supersolution with potential at least `n`, then `λ₁ = n`. The cone functions
  `√mⱼ rᵢ - √mᵢ rⱼ` are such supersolutions on every arc where they have no zero.
* `isLeast_dim_of_permutations`: if the curve is embedded and has two mirror symmetries,
  namely the exchange of radii `0 ↔ 1` about `s = 0` and `0 ↔ 2` about `s = L / 3`, then
  `λ₁ = n = 3p + 1` for `m = (p, p, p)`. The hypersurface is `S^p × S^p × S^p × S¹ ⊂ S^(3p+2)`.

The mirror lemma `IsEigenfunction.even_of_mirror` is the step that uses embeddedness: an invariant
eigenfunction with eigenvalue below `n` is even about each mirror.

Not formalized: that such curves exist for every `p`. `numerics/three_factor.py` constructs them
for `p ≤ 4` and checks the mirror conditions to about `10⁻⁷`.
-/

@[expose] public section

open Set

namespace YauFirstEigenvalue.CohomogeneityOne

/-- A continuous function without zeros on an interval has a sign there. -/
theorem pos_or_neg_of_ne_zero {g : ℝ → ℝ} {a b : ℝ} (hg : Continuous g)
    (h : ∀ s ∈ Ioo a b, g s ≠ 0) : (∀ s ∈ Ioo a b, 0 < g s) ∨ ∀ s ∈ Ioo a b, g s < 0 := by
  by_contra! hcon
  obtain ⟨⟨s, hs, h1⟩, t, ht, h2⟩ := hcon
  obtain ⟨r, hr, hr0⟩ := intermediate_value_uIcc hg.continuousOn
    (show (0 : ℝ) ∈ uIcc (g s) (g t) from mem_uIcc.2 (Or.inl ⟨h1, h2⟩))
  exact h r (ordConnected_Ioo.uIcc_subset hs ht hr) hr0

/-! ### Closed profile curves -/

/-- A closed profile curve of length `L`, given on the whole line with period `L`. The fields are
those of `MinimalProfile`. -/
structure ClosedProfile (m : Fin 3 → ℕ) (L : ℝ) where
  /-- the curve -/
  γ : Fin 3 → ℝ → ℝ
  /-- its unit tangent -/
  T : Fin 3 → ℝ → ℝ
  /-- its unit normal in `S²` -/
  ν : Fin 3 → ℝ → ℝ
  L_pos : 0 < L
  pos : ∀ i, m i ≠ 0 → ∀ s, 0 < γ i s
  frame : ∀ s i j, γ i s * γ j s + T i s * T j s + ν i s * ν j s = if i = j then 1 else 0
  γ_deriv : ∀ i s, HasDerivAt (γ i) (T i s) s
  T_deriv : ∀ i s, HasDerivAt (T i) (-γ i s + (∑ j, m j * ν j s / γ j s) * ν i s) s
  periodic : ∀ i s, γ i (s + L) = γ i s

namespace ClosedProfile

open MinimalProfile (dim)

variable {L lam : ℝ} {m : Fin 3 → ℕ} (C : ClosedProfile m L)

theorem γ_cont (i : Fin 3) : Continuous (C.γ i) :=
  continuous_iff_continuousAt.2 fun s => (C.γ_deriv i s).continuousAt

theorem T_cont (i : Fin 3) : Continuous (C.T i) :=
  continuous_iff_continuousAt.2 fun s => (C.T_deriv i s).continuousAt

theorem T_periodic (i : Fin 3) (s : ℝ) : C.T i (s + L) = C.T i s := by
  have h := (C.γ_deriv i (s + L)).comp_add_const s L
  simp only [C.periodic] at h
  exact h.unique (C.γ_deriv i s)

/-- The piece of the curve of length `l` that starts at `a`. -/
def arc (a : ℝ) {l : ℝ} (hl : 0 < l) : MinimalProfile m l where
  γ i s := C.γ i (a + s)
  T i s := C.T i (a + s)
  ν i s := C.ν i (a + s)
  L_pos := hl
  γ_cont i := ((C.γ_cont i).comp (continuous_const.add continuous_id)).continuousOn
  T_cont i := ((C.T_cont i).comp (continuous_const.add continuous_id)).continuousOn
  pos i hi _ _ := C.pos i hi _
  frame _ _ := C.frame _
  γ_deriv i s _ := (C.γ_deriv i (a + s)).comp_const_add a s
  T_deriv i s _ := (C.T_deriv i (a + s)).comp_const_add a s

/-- Volume of the orbits, up to a constant. -/
def V (s : ℝ) : ℝ := ∏ i, C.γ i s ^ m i

theorem V_cont : Continuous C.V := continuous_finsetProd _ fun i _ => (C.γ_cont i).pow (m i)

theorem V_pos (s : ℝ) : 0 < C.V s := Finset.prod_pos fun i _ => by
  by_cases h : m i = 0
  · simp [h]
  · exact pow_pos (C.pos i h s) _

theorem V_periodic (s : ℝ) : C.V (s + L) = C.V s := by simp [V, C.periodic]

/-- Potential of the equation for eigenfunctions `U(s) Y₀ Y₁ Y₂`, as for `MinimalProfile`. -/
noncomputable def potential (l : Fin 3 → ℕ) (lam s : ℝ) : ℝ :=
  lam - ∑ i, l i * (l i + m i - 1) / C.γ i s ^ 2

/-- `U` is the radial part of an eigenfunction `U(s) Y₀ Y₁ Y₂` of the closed hypersurface with
eigenvalue `lam`, where `Yᵢ` is a spherical harmonic of degree `l i`. -/
structure IsEigenfunction (l : Fin 3 → ℕ) (lam : ℝ) (U dU : ℝ → ℝ) : Prop where
  deriv : ∀ s, HasDerivAt U (dU s) s
  eqn : ∀ s, HasDerivAt (fun x => C.V x * dU x) (-(C.potential l lam s * (C.V s * U s))) s
  periodic : ∀ s, U (s + L) = U s
  ne_zero : ∃ s, U s ≠ 0
  degree : ∀ i, m i = 0 → l i = 0

variable {C} {l : Fin 3 → ℕ} {U dU : ℝ → ℝ}

namespace IsEigenfunction

theorem cont (hU : C.IsEigenfunction l lam U dU) : Continuous U :=
  continuous_iff_continuousAt.2 fun s => (hU.deriv s).continuousAt

theorem cont_deriv (hU : C.IsEigenfunction l lam U dU) : Continuous dU := by
  have h : Continuous fun x => C.V x * dU x :=
    continuous_iff_continuousAt.2 fun s => (hU.eqn s).continuousAt
  refine (h.div C.V_cont fun s => (C.V_pos s).ne').congr fun s => ?_
  exact mul_div_cancel_left₀ _ (C.V_pos s).ne'

theorem deriv_periodic (hU : C.IsEigenfunction l lam U dU) (s : ℝ) : dU (s + L) = dU s := by
  have h := (hU.deriv (s + L)).comp_add_const s L
  simp only [hU.periodic] at h
  exact h.unique (hU.deriv s)

theorem neg (hU : C.IsEigenfunction l lam U dU) :
    C.IsEigenfunction l lam (fun s => -U s) fun s => -dU s where
  deriv s := (hU.deriv s).neg
  eqn s := by
    have e : (fun x => C.V x * -dU x) = -fun x => C.V x * dU x := by ext x; simp
    rw [e]
    exact (hU.eqn s).neg.congr_deriv (by ring)
  periodic s := by rw [hU.periodic]
  ne_zero := hU.ne_zero.imp fun s h => neg_ne_zero.2 h
  degree := hU.degree

/-- Restriction to a piece of the curve. -/
theorem solves (hU : C.IsEigenfunction l lam U dU) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Solves b (C.arc a hb).V ((C.arc a hb).potential l lam) (fun s => U (a + s))
      fun s => dU (a + s) where
  cont := (hU.cont.comp (continuous_const.add continuous_id)).continuousOn
  cont_deriv := (hU.cont_deriv.comp (continuous_const.add continuous_id)).continuousOn
  deriv s _ := (hU.deriv (a + s)).comp_const_add a s
  eqn s _ := (hU.eqn (a + s)).comp_const_add a s

/-- A function that is zero on a whole period is zero. -/
theorem false_of_period (hU : C.IsEigenfunction l lam U dU) {a : ℝ}
    (h : ∀ s ∈ Icc a (a + L), U s = 0) : False := by
  obtain ⟨p, hp⟩ := hU.ne_zero
  obtain ⟨q, hq, hpq⟩ := Function.Periodic.exists_mem_Ico hU.periodic C.L_pos p a
  exact hp (hpq.trans (h q (Ico_subset_Icc_self hq)))

/-- **Barta's argument on a piece of the curve.** Between two zeros of `U`, a positive solution
with a larger potential forces `U = 0`. -/
theorem eq_zero_between (hU : C.IsEigenfunction l lam U dU) {a b : ℝ} (hab : a < b)
    (ha : U a = 0) (hb : U b = 0) {P F dF : ℝ → ℝ}
    (hF : Solves (b - a) (C.arc a (sub_pos.2 hab)).V P F dF)
    (hP : ∀ s ∈ Ioo 0 (b - a), C.potential l lam (a + s) < P s)
    (Fpos : ∀ s ∈ Ioo 0 (b - a), 0 < F s) : ∀ s ∈ Icc a b, U s = 0 := by
  intro s hs
  have h := eq_zero_of_pos (sub_pos.2 hab) (C.arc a _).V_cont (C.arc a _).V_pos
    (hU.solves a (sub_pos.2 hab)) hF hP (Or.inl (by simpa using ha)) (Or.inl (by simpa using hb))
    Fpos (s - a) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  simpa using h

/-- **Non-invariant sectors.** If `l i ≠ 0` for some `i`, then `n ≤ lam`: compare with the radius
`γ i > 0`, starting where `U / γ i` is critical. -/
theorem dim_le_of_degree (hU : C.IsEigenfunction l lam U dU) {i : Fin 3} (hi : l i ≠ 0) :
    (dim m : ℝ) ≤ lam := by
  by_contra! hlt
  have hmi : m i ≠ 0 := fun h => hi (hU.degree i h)
  have hγ := fun s => (C.pos i hmi s).ne'
  obtain ⟨a, -, ha⟩ := exists_hasDerivAt_eq_zero (f := fun s => U s / C.γ i s) C.L_pos
    (hU.cont.div (C.γ_cont i) hγ).continuousOn
    (by rw [show U L = U 0 by simpa using hU.periodic 0,
      show C.γ i L = C.γ i 0 by simpa using C.periodic i 0])
    fun s _ => (hU.deriv s).div (C.γ_deriv i s) (hγ s)
  have ha' := (div_eq_zero_iff.1 ha).resolve_right (pow_ne_zero 2 (hγ a))
  refine hU.false_of_period (a := a) fun s hs => ?_
  have h := eq_zero_of_pos C.L_pos (C.arc a C.L_pos).V_cont (C.arc a C.L_pos).V_pos
    (hU.solves a C.L_pos) ((C.arc a C.L_pos).coord_solves i)
    (fun s _ => ((C.arc a C.L_pos).potential_le_of_degree hi hmi s).trans_lt
      (sub_lt_sub_right hlt _)) (Or.inr ?_) (Or.inr ?_)
    ((C.arc a C.L_pos).pos i hmi) (s - a) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · simpa using h
  · change (C.arc a C.L_pos).V 0 * (U (a + 0) * C.T i (a + 0) - C.γ i (a + 0) * dU (a + 0)) = 0
    rw [add_zero]
    linear_combination -(C.arc a C.L_pos).V 0 * ha'
  · change (C.arc a C.L_pos).V L * (U (a + L) * C.T i (a + L) - C.γ i (a + L) * dU (a + L)) = 0
    rw [hU.periodic, hU.deriv_periodic, C.periodic, C.T_periodic]
    linear_combination -(C.arc a C.L_pos).V L * ha'

/-- On invariant functions the potential is constant. -/
theorem potential_eq (hl : ∀ i, l i = 0) (s : ℝ) : C.potential l lam s = lam := by
  simp [potential, hl]

theorem exists_neg_of_invariant (hU : C.IsEigenfunction l lam U dU) (hl : ∀ i, l i = 0)
    (hlam : 0 < lam) : ∃ q, U q < 0 := by
  by_contra! hnn
  obtain ⟨a, -, ha⟩ := exists_hasDerivAt_eq_zero (f := U) C.L_pos hU.cont.continuousOn
    (by simpa using (hU.periodic 0).symm) fun s _ => hU.deriv s
  refine hU.false_of_period (a := a) fun s hs => ?_
  have e : (C.arc a C.L_pos).potential l lam = fun _ => lam := funext fun s => potential_eq hl _
  have h := eq_zero_of_nonneg C.L_pos (C.arc a C.L_pos).V_cont (C.arc a C.L_pos).V_pos
    (e ▸ hU.solves a C.L_pos) hlam (by simp [ha]) (by simp [hU.deriv_periodic, ha])
    (fun s _ => hnn _) (s - a) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  simpa using h

/-- An invariant eigenfunction has two zeros `a < b < a + L` and is not identically zero on either
of the two arcs between them. -/
theorem exists_nodal_pair (hU : C.IsEigenfunction l lam U dU) (hl : ∀ i, l i = 0)
    (hlam : 0 < lam) : ∃ a b, a < b ∧ b < a + L ∧ U a = 0 ∧ U b = 0 ∧
      (∃ p ∈ Icc a b, U p ≠ 0) ∧ ∃ q ∈ Icc b (a + L), U q ≠ 0 := by
  obtain ⟨q, hq⟩ := hU.exists_neg_of_invariant hl hlam
  obtain ⟨p', hp'⟩ := hU.neg.exists_neg_of_invariant hl hlam
  obtain ⟨p, hp, hpp⟩ := Function.Periodic.exists_mem_Ico hU.periodic C.L_pos p' q
  have hUp : 0 < U p := by linarith
  obtain ⟨a, b, ha, hab, hb, hap, hpb, pos, za, zb⟩ := exists_nodal_interval (p := p - q)
    (U := fun s => U (q + s)) C.L_pos (hU.solves q C.L_pos).cont
    ⟨by linarith [hp.1], by linarith [hp.2]⟩ (by simpa using hUp)
  have hnn := nonneg_Icc hab ((hU.solves q C.L_pos).cont.mono (Icc_subset_Icc ha hb)) pos
  have a0 : a ≠ 0 := by
    rintro rfl
    have := hnn 0 (left_mem_Icc.2 hab.le)
    simp only [add_zero] at this
    linarith
  have bL : b ≠ L := by
    rintro rfl
    have := hnn b (right_mem_Icc.2 hab.le)
    simp only [hU.periodic] at this
    linarith
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm a0)
  have hb' : b < L := lt_of_le_of_ne hb bL
  refine ⟨q + a, q + b, by linarith, by linarith, za.resolve_right a0, zb.resolve_right bL,
    ⟨p, ⟨by linarith, by linarith⟩, hUp.ne'⟩, q + L, ⟨by linarith, by linarith⟩, ?_⟩
  rw [hU.periodic]
  exact hq.ne

end IsEigenfunction

/-! ### Reduction to invariant functions, and barriers -/

/-- Derivatives can be computed on a short piece of the curve. -/
theorem hasDerivAt_of_arc {f : ℝ → ℝ} {f' s : ℝ}
    (h : HasDerivAt (fun x => f (s - 1 + x)) f' 1) : HasDerivAt f f' s := by
  have h1 : HasDerivAt (fun x => f (s - 1 + x)) f' (-(s - 1) + s) := by
    rwa [show -(s - 1) + s = 1 by ring]
  refine (h1.comp_const_add (-(s - 1)) s).congr_of_eventuallyEq (.of_forall fun x => ?_)
  change f x = f (s - 1 + (-(s - 1) + x))
  rw [add_neg_cancel_left]

/-- The coordinates of the hypersurface are eigenfunctions with eigenvalue `n`. -/
theorem coord_isEigenfunction (C : ClosedProfile m L) {i : Fin 3} (hi : m i ≠ 0) :
    C.IsEigenfunction (Pi.single i 1) (dim m) (C.γ i) (C.T i) where
  deriv := C.γ_deriv i
  eqn s := by
    have h := ((C.arc (s - 1) two_pos).coord_isEigenfunction i
      ⟨1, ⟨zero_le_one, one_le_two⟩, (C.pos i hi _).ne'⟩).solves.eqn 1 ⟨one_pos, one_lt_two⟩
    rw [ite_eq_right hi] at h
    refine (hasDerivAt_of_arc (f := fun x => C.V x * C.T i x) h).congr_deriv ?_
    change -(C.potential _ _ (s - 1 + 1) * (C.V (s - 1 + 1) * C.γ i (s - 1 + 1))) = _
    rw [sub_add_cancel]
  periodic := C.periodic i
  ne_zero := ⟨0, (C.pos i hi 0).ne'⟩
  degree j hj := by
    have : j ≠ i := fun e => hi (e ▸ hj)
    simp [Pi.single_eq_of_ne this]

/-- **Reduction.** The least positive eigenvalue is `n` as soon as no eigenvalue on invariant
functions lies in `(0, n)`. -/
theorem isLeast_dim_of_invariant (C : ClosedProfile m L) {i : Fin 3} (hi : m i ≠ 0)
    (H : ∀ (lam : ℝ) (U dU : ℝ → ℝ), 0 < lam → lam < dim m → ¬ C.IsEigenfunction 0 lam U dU) :
    IsLeast {lam : ℝ | 0 < lam ∧ ∃ l U dU, C.IsEigenfunction l lam U dU} (dim m) := by
  refine ⟨⟨by unfold dim; positivity, _, _, _, C.coord_isEigenfunction hi⟩, ?_⟩
  rintro lam ⟨hlam, l, U, dU, hU⟩
  by_cases hl : l = 0
  · subst hl
    exact not_lt.1 fun hlt => H lam U dU hlam hlt hU
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hl
    exact hU.dim_le_of_degree hj

variable (C) in
/-- A positive function `F` with `-(V F')' = P V F`, `P ≥ n`, on the open arc from `a` to `b`. -/
def Barrier (a b : ℝ) : Prop :=
  ∃ (h : a < b) (P F dF : ℝ → ℝ), Solves (b - a) (C.arc a (sub_pos.2 h)).V P F dF ∧
    ∀ s ∈ Ioo 0 (b - a), (dim m : ℝ) ≤ P s ∧ 0 < F s

/-- An invariant function with eigenvalue below `n` vanishes on an arc between two of its zeros if
the arc has a barrier. -/
theorem IsEigenfunction.eq_zero_of_barrier (hU : C.IsEigenfunction l lam U dU)
    (hl : ∀ i, l i = 0) (hlt : lam < dim m) {a b : ℝ} (ha : U a = 0) (hb : U b = 0)
    (H : C.Barrier a b) : ∀ s ∈ Icc a b, U s = 0 := by
  obtain ⟨h, P, F, dF, hF, hP⟩ := H
  exact hU.eq_zero_between h ha hb hF
    (fun s hs => (potential_eq hl _).trans_lt (hlt.trans_le (hP s hs).1)) fun s hs => (hP s hs).2

/-- **Barriers.** If two points always bound an arc with a barrier, then `λ₁ = n`. -/
theorem isLeast_dim_of_barrier (C : ClosedProfile m L) {i : Fin 3} (hi : m i ≠ 0)
    (H : ∀ a b, a < b → b < a + L → C.Barrier a b ∨ C.Barrier b (a + L)) :
    IsLeast {lam : ℝ | 0 < lam ∧ ∃ l U dU, C.IsEigenfunction l lam U dU} (dim m) := by
  refine C.isLeast_dim_of_invariant hi fun lam U dU hlam hlt hU => ?_
  obtain ⟨a, b, hab, hbL, ha, hb, ⟨p, hp, hUp⟩, q, hq, hUq⟩ :=
    hU.exists_nodal_pair (fun _ => rfl) hlam
  rcases H a b hab hbL with h | h
  · exact hUp (hU.eq_zero_of_barrier (fun _ => rfl) hlt ha hb h p hp)
  · exact hUq (hU.eq_zero_of_barrier (fun _ => rfl) hlt hb (by rw [hU.periodic, ha]) h q hq)

/-! ### Embedded curves with a mirror -/

/-- The cone function is a barrier on every arc where it has no zero. -/
theorem barrier_of_cone (C : ClosedProfile m L) {i j : Fin 3} (hi : m i ≠ 0) (hj : m j ≠ 0)
    {a b : ℝ} (hab : a < b) (h : ∀ s ∈ Ioo a b, √(m j) * C.γ i s - √(m i) * C.γ j s ≠ 0) :
    C.Barrier a b := by
  have hc := (C.arc a (sub_pos.2 hab)).cone_solves hi hj
  have hP := (C.arc a (sub_pos.2 hab)).dim_le_cone_potential hi hj
  have hI : ∀ s ∈ Ioo 0 (b - a), a + s ∈ Ioo a b := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rcases pos_or_neg_of_ne_zero ((continuous_const.mul (C.γ_cont i)).sub
    (continuous_const.mul (C.γ_cont j))) h with h | h
  · exact ⟨hab, _, _, _, hc, fun s hs => ⟨hP s hs, h _ (hI s hs)⟩⟩
  · exact ⟨hab, _, _, _, hc.neg, fun s hs => ⟨hP s hs, neg_pos.2 (h _ (hI s hs))⟩⟩

/-- The curve is embedded: it returns to a point only after whole periods. -/
def Embedded (C : ClosedProfile m L) : Prop :=
  ∀ s t, (∀ i, C.γ i s = C.γ i t) → ∃ k : ℤ, t = s + k * L

/-- **A mirror at `a`.** The exchange of the radii `i` and `j` reverses the curve about `a`. -/
structure Mirror (C : ClosedProfile m L) (i j : Fin 3) (a : ℝ) : Prop where
  mult : m i = m j
  swap : ∀ k s, C.γ k (a - s) = C.γ (Equiv.swap i j k) (a + s)

variable {i j k : Fin 3} {a : ℝ}

theorem Mirror.V_eq (h : C.Mirror i j a) (s : ℝ) : C.V (2 * a - s) = C.V s := by
  have hm : ∀ q, m (Equiv.swap i j q) = m q := fun q => by
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, h.mult]
    · rw [h2, h.mult]
    · rfl
  have hγ : ∀ q, C.γ q (2 * a - s) = C.γ (Equiv.swap i j q) s := fun q => by
    have := h.swap q (s - a)
    rwa [show a - (s - a) = 2 * a - s by ring, add_sub_cancel] at this
  simp only [V, hγ]
  rw [← Equiv.prod_comp (Equiv.swap i j) fun q => C.γ q s ^ m q]
  exact Finset.prod_congr rfl fun q _ => by rw [hm]

/-- An embedded curve with a mirror crosses the cone `γ i = γ j` only at the mirror point and half
a period later. -/
theorem Mirror.crossing (h : C.Mirror i j a) (hC : C.Embedded) {s : ℝ}
    (hs : C.γ i s = C.γ j s) : ∃ n : ℤ, s = a + n * (L / 2) := by
  obtain ⟨n, hn⟩ := hC (2 * a - s) s fun q => by
    have h1 := h.swap q (s - a)
    rw [show a - (s - a) = 2 * a - s by ring, add_sub_cancel, Equiv.swap_apply_def] at h1
    rw [h1]
    split_ifs with h2 h3
    · rw [h2, hs]
    · rw [h3, hs]
    · rfl
  exact ⟨n, by linarith⟩

/-- Between two consecutive mirror points the cone function is a barrier. -/
theorem Mirror.barrier (h : C.Mirror i j a) (hC : C.Embedded) (hi : m i ≠ 0) (n : ℤ) {x y : ℝ}
    (hxy : x < y) (hx : a + n * (L / 2) ≤ x) (hy : y ≤ a + (n + 1) * (L / 2)) :
    C.Barrier x y := by
  refine C.barrier_of_cone hi (h.mult ▸ hi) hxy fun s hs h0 => ?_
  have hm : √(m i : ℝ) ≠ 0 := by positivity
  rw [← h.mult, ← mul_sub, mul_eq_zero, sub_eq_zero] at h0
  obtain ⟨q, hq⟩ := h.crossing hC (h0.resolve_left hm)
  have hL := C.L_pos
  have h1 : (n : ℝ) < q := by nlinarith [hs.1]
  have h2 : (q : ℝ) < n + 1 := by nlinarith [hs.2]
  have h3 : n < q := by exact_mod_cast h1
  have h4 : q < n + 1 := by exact_mod_cast h2
  omega

/-- The odd part of an invariant eigenfunction at a mirror. -/
theorem IsEigenfunction.sub_reflect (hU : C.IsEigenfunction l lam U dU) (hl : ∀ i, l i = 0)
    (hM : C.Mirror i j a) (hne : ∃ s, U s - U (2 * a - s) ≠ 0) :
    C.IsEigenfunction l lam (fun s => U s - U (2 * a - s)) fun s => dU s + dU (2 * a - s) where
  deriv s := ((hU.deriv s).sub ((hU.deriv (2 * a - s)).comp_const_sub (2 * a) s)).congr_deriv
    (by ring)
  eqn s := by
    have h := (hU.eqn s).add ((hU.eqn (2 * a - s)).comp_const_sub (2 * a) s)
    have e : (fun x => C.V x * (dU x + dU (2 * a - x))) =
        (fun x => C.V x * dU x) + fun x => C.V (2 * a - x) * dU (2 * a - x) := by
      ext x
      simp only [Pi.add_apply, hM.V_eq]
      ring
    rw [e]
    refine h.congr_deriv ?_
    rw [potential_eq hl, potential_eq hl, hM.V_eq]
    ring
  periodic s := by
    have h := hU.periodic (2 * a - (s + L))
    rw [hU.periodic, ← h]
    congr 2
    ring
  ne_zero := hne
  degree := hU.degree

/-- **Mirror lemma.** At a mirror of an embedded curve every invariant eigenfunction with
eigenvalue below `n` is even: its odd part vanishes at both mirror points, and the cone
function has no zero between them. -/
theorem IsEigenfunction.even_of_mirror (hU : C.IsEigenfunction l lam U dU) (hl : ∀ i, l i = 0)
    (hlt : lam < dim m) (hM : C.Mirror i j a) (hi : m i ≠ 0) (hC : C.Embedded) (s : ℝ) :
    U (a - s) = U (a + s) := by
  by_contra hne
  have hL := C.L_pos
  have hD := hU.sub_reflect hl hM ⟨a - s, by
    rw [show 2 * a - (a - s) = a + s by ring]
    exact sub_ne_zero.2 hne⟩
  have h0 : ∀ x ∈ Icc a (a + L / 2), U x - U (2 * a - x) = 0 := by
    refine hD.eq_zero_of_barrier hl hlt ?_ ?_ (hM.barrier hC hi 0 (by linarith) (by simp)
      (by simp))
    · rw [show 2 * a - a = a by ring, sub_self]
    · rw [show 2 * a - (a + L / 2) = a - L / 2 by ring, ← hU.periodic (a - L / 2),
        show a - L / 2 + L = a + L / 2 by ring, sub_self]
  refine hD.false_of_period (a := a - L / 2) fun x hx => ?_
  rcases le_total a x with h | h
  · exact h0 x ⟨h, by linarith [hx.2]⟩
  · have := h0 (2 * a - x) ⟨by linarith, by linarith [hx.1]⟩
    rw [show 2 * a - (2 * a - x) = x by ring] at this
    change U x - U (2 * a - x) = 0
    linarith

/-- **Yau's equality for curves with full permutation symmetry.** All multiplicities are equal, the
closed profile curve is embedded, and it is symmetric under the permutations of the three radii:
two exchanges reverse it about points a third of the period apart. Then `λ₁ = n = 3 p + 1`. The
hypersurface has topology `S^p × S^p × S^p × S¹`. -/
theorem isLeast_dim_of_permutations {p : ℕ} (hp : p ≠ 0) (C : ClosedProfile (fun _ => p) L)
    (hC : C.Embedded) (h1 : C.Mirror 0 1 0) (h2 : C.Mirror 0 2 (L / 3)) :
    IsLeast {lam : ℝ | 0 < lam ∧ ∃ l U dU, C.IsEigenfunction l lam U dU} (3 * p + 1) := by
  have hd : ((dim (fun _ : Fin 3 => p) : ℕ) : ℝ) = 3 * p + 1 := by
    simp [dim]
    ring
  rw [← hd]
  refine C.isLeast_dim_of_invariant (i := 0) hp fun lam U dU hlam hlt hU => ?_
  have hL := C.L_pos
  have e1 : ∀ s, U (-s) = U s := fun s => by
    simpa using hU.even_of_mirror (fun _ => rfl) hlt h1 hp hC s
  have e2 := hU.even_of_mirror (fun _ => rfl) hlt h2 hp hC
  -- two reflections give a period of a third of the length
  have e3 : ∀ s, U (s + 2 * L / 3) = U s := fun s => by
    have h := e2 (s + L / 3)
    rw [show L / 3 - (s + L / 3) = -s by ring, e1] at h
    rw [h]
    congr 1
    ring
  have per : ∀ s, U (s + L / 3) = U s := fun s => by
    rw [← hU.periodic (s + L / 3), show s + L / 3 + L = s + 2 * L / 3 + 2 * L / 3 by ring, e3, e3]
  -- a zero in `[0, L / 6]`
  obtain ⟨q, hq⟩ := hU.exists_neg_of_invariant (fun _ => rfl) hlam
  obtain ⟨r, hr⟩ := hU.neg.exists_neg_of_invariant (fun _ => rfl) hlam
  obtain ⟨z₀, -, hz₀⟩ := intermediate_value_uIcc hU.cont.continuousOn
    (show (0 : ℝ) ∈ uIcc (U q) (U r) from mem_uIcc.2 (Or.inl ⟨hq.le, by linarith⟩))
  have h3 : 0 < L / 3 := by linarith
  obtain ⟨z, hz, hz0⟩ : ∃ z ∈ Icc 0 (L / 6), U z = 0 := by
    obtain ⟨y, hy, hy0⟩ := Function.Periodic.exists_mem_Ico₀ per h3 z₀
    rcases le_total y (L / 6) with h | h
    · exact ⟨y, ⟨hy.1, h⟩, hy0.symm.trans hz₀⟩
    · refine ⟨-y + L / 3, ⟨by linarith [hy.2], by linarith⟩, ?_⟩
      rw [per, e1, ← hy0, hz₀]
  -- the arc from `-z` to `L / 3 - z` is a whole period of `U` and has a barrier
  have hb : C.Barrier (-z) (-z + L / 3) :=
    h2.barrier hC hp (-1) (by linarith) (by push_cast; linarith [hz.2])
      (by push_cast; linarith [hz.1])
  have h0 := hU.eq_zero_of_barrier (fun _ => rfl) hlt (by rw [e1, hz0]) (by rw [per, e1, hz0]) hb
  obtain ⟨y, hy, hy0⟩ := Function.Periodic.exists_mem_Ico per h3 q (-z)
  exact hq.ne (hy0.trans (h0 y (Ico_subset_Icc_self hy)))

end ClosedProfile

end YauFirstEigenvalue.CohomogeneityOne
