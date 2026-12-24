module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic

/-!
# Yau's equality for minimal hypersurfaces of cohomogeneity one

A closed minimal `Σⁿ ⊂ Sⁿ⁺¹ ⊂ ℝ^(k₀) × ℝ^(k₁) × ℝ` that is invariant under `O(k₀) × O(k₁)`,
`k₀ + k₁ = n + 1`, is given by a profile curve `γ = (r₀, r₁, z)` in `S²`. On functions
`U(s) Y₀ Y₁`, with spherical harmonics `Yᵢ`, the equation `-Δ u = λ u` becomes
`-(V U')' = Q V U`, where `V = r₀^(k₀-1) r₁^(k₁-1)`. The curve itself supplies the functions with
which `U` is compared:

* `MinimalProfile.coord_solves`: `-(V γᵢ')' = (n - mᵢ/γᵢ²) V γᵢ`, `mᵢ = kᵢ - 1`. As the radii are
  positive, a non-invariant eigenfunction has `λ ≥ n`.
* `MinimalProfile.cone_solves`: `h = √m₁ r₀ - √m₀ r₁` has `-(V h')' = (n + √(m₀m₁)/(r₀r₁)) V h`.
* `eq_zero_of_changesSignOnce`: an invariant `U` with `0 < λ < n` takes both signs, and each of
  its nodal intervals contains the crossing point of a comparison function that changes sign once.

Results, for the set of all positive eigenvalues of the separated equations:

* `isLeast_dim_of_arc`: `λ₁ = n` if the curve is an arc along which `z` changes sign once.
  Embedded arcs have this property (two-piece property of embedded minimal hypersurfaces).
* `isLeast_dim_of_double`: `λ₁ = n` if the curve is closed and symmetric under `z ↦ -z`, and `h`
  changes sign once on the half `z > 0`.
* `isLeast_dim_of_exchange`: `λ₁ = n` if the curve is closed, embedded and symmetric under
  `z ↦ -z` and `r₀ ↔ r₁`. This covers the hypertori `S^(k-1) × S^(k-1) × S¹ ⊂ S^(2k)` of Carlotto
  and Schulz for every `k`.
* `deriv_period_pos`: for the same curves, Perdomo's criterion (positivity of a derivative after one
  period), which was known numerically for `k ≤ 260`.

Not formalized: that the Laplacian of `Σ` separates into these equations. `SectionCriterion` has
the lower bounds on `Σ` itself, with Green's identity as the input instead.
-/

@[expose] public section

open Set

namespace YauFirstEigenvalue.CohomogeneityOne

section Comparison

variable {L lam : ℝ} {V P Q U dU h dh : ℝ → ℝ}

/-- `U`, with derivative `dU`, solves `-(V U')' = Q V U` on `(0, L)` and is `C¹` up to the ends. -/
structure Solves (L : ℝ) (V Q U dU : ℝ → ℝ) : Prop where
  cont : ContinuousOn U (Icc 0 L)
  cont_deriv : ContinuousOn dU (Icc 0 L)
  deriv : ∀ s ∈ Ioo 0 L, HasDerivAt U (dU s) s
  eqn : ∀ s ∈ Ioo 0 L, HasDerivAt (fun x => V x * dU x) (-(Q s * (V s * U s))) s

theorem Solves.neg (hU : Solves L V Q U dU) :
    Solves L V Q (fun s => -U s) (fun s => -dU s) where
  cont := hU.cont.neg
  cont_deriv := hU.cont_deriv.neg
  deriv s hs := (hU.deriv s hs).neg
  eqn s hs := by
    have h1 := (hU.eqn s hs).neg
    have e : (fun x => V x * -dU x) = -fun x => V x * dU x := by ext x; simp
    rw [e]
    exact h1.congr_deriv (by ring)

theorem Solves.add {W dW : ℝ → ℝ} (hU : Solves L V Q U dU) (hW : Solves L V Q W dW) :
    Solves L V Q (fun s => U s + W s) (fun s => dU s + dW s) where
  cont := hU.cont.add hW.cont
  cont_deriv := hU.cont_deriv.add hW.cont_deriv
  deriv s hs := (hU.deriv s hs).add (hW.deriv s hs)
  eqn s hs := by
    have e : (fun x => V x * (dU x + dW x)) = (fun x => V x * dU x) + fun x => V x * dW x := by
      ext x
      simp only [Pi.add_apply]
      ring
    rw [e]
    exact ((hU.eqn s hs).add (hW.eqn s hs)).congr_deriv (by ring)

theorem nonneg_Icc {a b : ℝ} {g : ℝ → ℝ} (hab : a < b) (hc : ContinuousOn g (Icc a b))
    (hpos : ∀ s ∈ Ioo a b, 0 < g s) : ∀ s ∈ Icc a b, 0 ≤ g s := by
  intro s hs
  rw [← closure_Ioo hab.ne] at hc hs
  refine closure_minimal ?_ isClosed_Ici (hc.image_closure (mem_image_of_mem g hs))
  rintro _ ⟨t, ht, rfl⟩
  exact (hpos t ht).le

/-- **Sturm comparison.** If `Q < P`, the Wronskian `V (U h' - h U')` of two positive solutions is
strictly decreasing, so it cannot go from `≤ 0` to `≥ 0`. -/
theorem no_positive_pair {a b : ℝ} (hV : ContinuousOn V (Icc 0 L)) (hVpos : ∀ s ∈ Ioo 0 L, 0 < V s)
    (hU : Solves L V Q U dU) (hh : Solves L V P h dh) (hQP : ∀ s ∈ Ioo 0 L, Q s < P s)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ L) (posU : ∀ s ∈ Ioo a b, 0 < U s)
    (posh : ∀ s ∈ Ioo a b, 0 < h s) (left : V a * (U a * dh a - h a * dU a) ≤ 0)
    (right : 0 ≤ V b * (U b * dh b - h b * dU b)) : False := by
  have hsub : Icc a b ⊆ Icc 0 L := Icc_subset_Icc ha hb
  have hsub' : Ioo a b ⊆ Ioo 0 L := Ioo_subset_Ioo ha hb
  have hanti : StrictAntiOn (fun s => U s * (V s * dh s) - h s * (V s * dU s)) (Icc a b) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc a b)
      (((hU.cont.mul (hV.mul hh.cont_deriv)).sub
        (hh.cont.mul (hV.mul hU.cont_deriv))).mono hsub) fun s hs => ?_
    rw [interior_Icc] at hs
    have hs' := hsub' hs
    have hd := ((hU.deriv s hs').mul (hh.eqn s hs')).sub ((hh.deriv s hs').mul (hU.eqn s hs'))
    have e : deriv (fun s => U s * (V s * dh s) - h s * (V s * dU s)) s
        = (Q s - P s) * (V s * U s * h s) := by
      refine (HasDerivAt.congr_deriv hd ?_).deriv
      ring
    rw [e]
    exact mul_neg_of_neg_of_pos (sub_neg.2 (hQP s hs'))
      (mul_pos (mul_pos (hVpos s hs') (posU s hs)) (posh s hs))
  have h1 := hanti (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab
  simp only at h1
  linarith

/-! ### Nodal intervals -/

theorem exists_left_end {c p : ℝ} (hcp : c ≤ p) (hU : ContinuousOn U (Icc c p)) (hp : 0 < U p) :
    ∃ a ∈ Icc c p, (∀ s ∈ Ioc a p, 0 < U s) ∧ (U a = 0 ∨ a = c) := by
  set S := Icc c p ∩ U ⁻¹' Iic 0 with hS
  have hScl : IsClosed S := hU.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hScpt : IsCompact S := isCompact_Icc.of_isClosed_subset hScl inter_subset_left
  rcases S.eq_empty_or_nonempty with he | hne
  · refine ⟨c, left_mem_Icc.2 hcp, fun s hs => ?_, Or.inr rfl⟩
    by_contra! hs0
    exact (he ▸ (⟨⟨hs.1.le, hs.2⟩, hs0⟩ : s ∈ S) : s ∈ (∅ : Set ℝ))
  · obtain ⟨haI, ha0⟩ := hScpt.sSup_mem hne
    set a := sSup S
    have hpos : ∀ s ∈ Ioc a p, 0 < U s := by
      intro s hs
      by_contra! hs0
      exact absurd (le_csSup hScpt.bddAbove ⟨⟨haI.1.trans hs.1.le, hs.2⟩, hs0⟩) (not_le.2 hs.1)
    refine ⟨a, haI, hpos, Or.inl ?_⟩
    rcases haI.2.lt_or_eq with hap | hap
    · refine le_antisymm ha0 ?_
      by_contra! hneg
      obtain ⟨s, hs, hs0⟩ := intermediate_value_Ioo hap.le (hU.mono (Icc_subset_Icc_left haI.1))
        (⟨hneg, hp⟩ : (0 : ℝ) ∈ Ioo (U a) (U p))
      exact (hpos s ⟨hs.1, hs.2.le⟩).ne' hs0
    · rw [hap] at ha0
      exact absurd hp (not_lt.2 ha0)

theorem exists_nodal_interval {p : ℝ} (hL : 0 < L) (hU : ContinuousOn U (Icc 0 L))
    (hp : p ∈ Icc 0 L) (hUp : 0 < U p) : ∃ a b, 0 ≤ a ∧ a < b ∧ b ≤ L ∧ a ≤ p ∧ p ≤ b ∧
      (∀ s ∈ Ioo a b, 0 < U s) ∧ (U a = 0 ∨ a = 0) ∧ (U b = 0 ∨ b = L) := by
  obtain ⟨a, ha, hapos, ha0⟩ := exists_left_end hp.1 (hU.mono (Icc_subset_Icc_right hp.2)) hUp
  have hc : ContinuousOn (fun s => U (-s)) (Icc (-L) (-p)) :=
    (hU.mono (Icc_subset_Icc_left hp.1)).comp continuousOn_neg
      fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  obtain ⟨b, hb, hbpos, hb0⟩ := exists_left_end (U := fun s => U (-s)) (neg_le_neg hp.2) hc
    (by simpa using hUp)
  have hpb : p ≤ -b := by linarith [hb.2]
  refine ⟨a, -b, ha.1, ?_, by linarith [hb.1], ha.2, hpb, fun s hs => ?_, ha0,
    hb0.imp id fun h => by rw [h, neg_neg]⟩
  · refine (ha.2.trans hpb).lt_of_ne fun hab => ?_
    have hap : a = p := le_antisymm ha.2 (hab ▸ hpb)
    have hbp : -b = p := by rw [← hab, hap]
    rcases ha0 with h | h
    · exact hUp.ne' (hap ▸ h)
    · rcases hb0 with h' | h'
      · exact hUp.ne' (by rw [← hbp]; exact h')
      · linarith
  · rcases le_total s p with h | h
    · exact hapos s ⟨hs.1, h⟩
    · simpa using hbpos (-s) ⟨by linarith [hs.2], by linarith⟩

theorem Solves.deriv_nonneg {a b : ℝ} (hU : Solves L V Q U dU) (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ L) (pos : ∀ s ∈ Ioo a b, 0 < U s) (h0 : U a = 0) : 0 ≤ dU a := by
  by_contra! hneg
  have haI : a ∈ Icc 0 L := ⟨ha, hab.le.trans hb⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
    (hU.cont_deriv a haI (Iio_mem_nhds hneg))
  have ht : a < min b (a + δ) := lt_min hab (by linarith)
  obtain ⟨t, hat, htb⟩ := exists_between ht
  have htb' := lt_min_iff.1 htb
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope U dU hat
    (hU.cont.mono (Icc_subset_Icc ha (htb'.1.le.trans hb)))
    fun s hs => hU.deriv s ⟨ha.trans_lt hs.1, hs.2.trans (htb'.1.trans_le hb)⟩
  have h1 : dU ξ < 0 := hball ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hξ.1, hξ.2], ha.trans hξ.1.le, (hξ.2.trans htb'.1).le.trans hb⟩
  rw [hslope, h0, sub_zero] at h1
  exact absurd h1 (not_lt.2 (div_nonneg (pos t ⟨hat, htb'.1⟩).le (by linarith)))

theorem Solves.deriv_nonpos {a b : ℝ} (hU : Solves L V Q U dU) (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ L) (pos : ∀ s ∈ Ioo a b, 0 < U s) (h0 : U b = 0) : dU b ≤ 0 := by
  by_contra! hneg
  have hbI : b ∈ Icc 0 L := ⟨ha.trans hab.le, hb⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
    (hU.cont_deriv b hbI (Ioi_mem_nhds hneg))
  have ht : max a (b - δ) < b := max_lt hab (by linarith)
  obtain ⟨t, hat, htb⟩ := exists_between ht
  have hat' := max_lt_iff.1 hat
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope U dU htb
    (hU.cont.mono (Icc_subset_Icc (ha.trans hat'.1.le) hb))
    fun s hs => hU.deriv s ⟨(ha.trans_lt hat'.1).trans hs.1, hs.2.trans_le hb⟩
  have h1 : 0 < dU ξ := hball ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hξ.1, hξ.2], (ha.trans hat'.1.le).trans hξ.1.le, hξ.2.le.trans hb⟩
  rw [hslope, h0, zero_sub] at h1
  exact absurd h1 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.2 (pos t ⟨hat'.1, htb⟩).le) (by linarith)))

/-! ### Comparison with a function that is positive, or changes sign once -/

/-- End condition for the Wronskian at `e`: it vanishes, or `U` does. -/
def EndCondition (V U dU h dh : ℝ → ℝ) (e : ℝ) : Prop :=
  U e = 0 ∨ V e * (U e * dh e - h e * dU e) = 0

theorem EndCondition.neg_left {e : ℝ} (H : EndCondition V U dU h dh e) :
    EndCondition V (fun s => -U s) (fun s => -dU s) h dh e :=
  H.imp (fun h => by simp [h]) fun h => by linear_combination -h

theorem EndCondition.neg_right {e : ℝ} (H : EndCondition V U dU h dh e) :
    EndCondition V U dU (fun s => -h s) (fun s => -dh s) e :=
  H.imp id fun h => by linear_combination -h

/-- `h` cannot be positive on a nodal interval of `U`. -/
theorem not_pos_on_nodal_interval {a b : ℝ} (hV : ContinuousOn V (Icc 0 L))
    (hVpos : ∀ s ∈ Ioo 0 L, 0 < V s) (hU : Solves L V Q U dU) (hh : Solves L V P h dh)
    (hQP : ∀ s ∈ Ioo 0 L, Q s < P s) (e0 : EndCondition V U dU h dh 0)
    (eL : EndCondition V U dU h dh L) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ L)
    (posU : ∀ s ∈ Ioo a b, 0 < U s) (za : U a = 0 ∨ a = 0) (zb : U b = 0 ∨ b = L) :
    ¬ ∀ s ∈ Ioo a b, 0 < h s := by
  intro posh
  have hL : 0 < L := ha.trans_lt (hab.trans_le hb)
  have hV0 := nonneg_Icc hL hV hVpos
  have hh0 := nonneg_Icc hab (hh.cont.mono (Icc_subset_Icc ha hb)) posh
  have left : U a = 0 → V a * (U a * dh a - h a * dU a) ≤ 0 := fun h0 => by
    have := mul_nonneg (hV0 a ⟨ha, hab.le.trans hb⟩) (mul_nonneg (hh0 a (left_mem_Icc.2 hab.le))
      (hU.deriv_nonneg ha hab hb posU h0))
    rw [h0]
    linarith
  have right : U b = 0 → 0 ≤ V b * (U b * dh b - h b * dU b) := fun h0 => by
    have := mul_nonneg (hV0 b ⟨ha.trans hab.le, hb⟩) (mul_nonneg
      (hh0 b (right_mem_Icc.2 hab.le)) (neg_nonneg.2 (hU.deriv_nonpos ha hab hb posU h0)))
    rw [h0]
    linarith
  refine no_positive_pair hV hVpos hU hh hQP ha hab hb posU posh ?_ ?_
  · rcases za with h0 | rfl
    · exact left h0
    · exact e0.elim left le_of_eq
  · rcases zb with h0 | rfl
    · exact right h0
    · exact eL.elim right ge_of_eq

/-- **Barta-type criterion.** If `h > 0` on `(0, L)` and `Q < P`, then `U = 0`. -/
theorem eq_zero_of_pos (hL : 0 < L) (hV : ContinuousOn V (Icc 0 L))
    (hVpos : ∀ s ∈ Ioo 0 L, 0 < V s) (hU : Solves L V Q U dU) (hh : Solves L V P h dh)
    (hQP : ∀ s ∈ Ioo 0 L, Q s < P s) (e0 : EndCondition V U dU h dh 0)
    (eL : EndCondition V U dU h dh L) (posh : ∀ s ∈ Ioo 0 L, 0 < h s) :
    ∀ s ∈ Icc 0 L, U s = 0 := by
  intro p hp
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨a, b, ha, hab, hb, -, -, pos, za, zb⟩ :=
      exists_nodal_interval hL hU.neg.cont hp (neg_pos.2 h)
    exact not_pos_on_nodal_interval hV hVpos hU.neg hh hQP e0.neg_left eL.neg_left ha hab hb pos
      za zb fun s hs => posh s (Ioo_subset_Ioo ha hb hs)
  · obtain ⟨a, b, ha, hab, hb, -, -, pos, za, zb⟩ := exists_nodal_interval hL hU.cont hp h
    exact not_pos_on_nodal_interval hV hVpos hU hh hQP e0 eL ha hab hb pos za zb
      fun s hs => posh s (Ioo_subset_Ioo ha hb hs)

/-- `h` changes sign exactly once on `(0, L)`. -/
def ChangesSignOnce (L : ℝ) (h : ℝ → ℝ) : Prop :=
  ∃ c ∈ Ioo 0 L, ∀ s ∈ Ioo 0 c, ∀ t ∈ Ioo c L, h s * h t < 0

/-- If `h` changes sign only at `c`, every nodal interval of `U` contains `c`. -/
theorem pos_at_crossing {c p : ℝ} (hc : c ∈ Ioo 0 L)
    (hcross : ∀ s ∈ Ioo 0 c, ∀ t ∈ Ioo c L, h s * h t < 0) (hV : ContinuousOn V (Icc 0 L))
    (hVpos : ∀ s ∈ Ioo 0 L, 0 < V s) (hU : Solves L V Q U dU) (hh : Solves L V P h dh)
    (hQP : ∀ s ∈ Ioo 0 L, Q s < P s) (e0 : EndCondition V U dU h dh 0)
    (eL : EndCondition V U dU h dh L) (hp : p ∈ Icc 0 L) (hUp : 0 < U p) : 0 < U c := by
  obtain ⟨a, b, ha, hab, hb, -, -, pos, za, zb⟩ :=
    exists_nodal_interval (hc.1.trans hc.2) hU.cont hp hUp
  have key : ∀ g dg : ℝ → ℝ, Solves L V P g dg → EndCondition V U dU g dg 0 →
      EndCondition V U dU g dg L → ¬ ∀ s ∈ Ioo a b, 0 < g s := fun g dg hg h0 h1 =>
    not_pos_on_nodal_interval hV hVpos hU hg hQP h0 h1 ha hab hb pos za zb
  -- on a set where `h` has constant sign, compare with `h` or `-h`
  have const : ∀ q, (∀ s ∈ Ioo a b, h s * h q < 0) → False := by
    intro q hq
    rcases lt_trichotomy (h q) 0 with h0 | h0 | h0
    · exact key h dh hh e0 eL fun s hs => pos_of_mul_neg_left (hq s hs) h0.le
    · obtain ⟨s, hs⟩ := nonempty_Ioo.2 hab
      simpa [h0] using hq s hs
    · exact key _ _ hh.neg e0.neg_right eL.neg_right fun s hs =>
        neg_pos.2 (neg_of_mul_neg_left (hq s hs) h0.le)
  obtain ⟨l, hl⟩ := nonempty_Ioo.2 hc.1
  obtain ⟨r, hr⟩ := nonempty_Ioo.2 hc.2
  by_contra hU0
  rcases le_or_gt c a with h1 | h1
  · exact const l fun s hs => by
      rw [mul_comm]
      exact hcross l hl s ⟨h1.trans_lt hs.1, hs.2.trans_le hb⟩
  · rcases le_or_gt b c with h2 | h2
    · exact const r fun s hs => hcross s ⟨ha.trans_lt hs.1, hs.2.trans_le h2⟩ r hr
    · exact hU0 (pos c ⟨h1, h2⟩)

/-- A solution of `-(V U')' = lam V U` with `lam > 0` and no flux at the ends has mean zero, so
it is not of one sign. -/
theorem eq_zero_of_nonneg (hL : 0 < L) (hV : ContinuousOn V (Icc 0 L))
    (hVpos : ∀ s ∈ Ioo 0 L, 0 < V s) (hU : Solves L V (fun _ => lam) U dU) (hlam : 0 < lam)
    (f0 : V 0 * dU 0 = 0) (fL : V L * dU L = 0) (hnn : ∀ s ∈ Icc 0 L, 0 ≤ U s) :
    ∀ s ∈ Icc 0 L, U s = 0 := by
  have hanti : AntitoneOn (fun s => V s * dU s) (Icc 0 L) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 L) (hV.mul hU.cont_deriv) ?_ ?_ <;>
      rw [interior_Icc]
    · exact fun s hs => (hU.eqn s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hU.eqn s hs).deriv]
      exact neg_nonpos.2 (mul_nonneg hlam.le
        (mul_nonneg (hVpos s hs).le (hnn s (Ioo_subset_Icc_self hs))))
  have hflux : ∀ s ∈ Icc 0 L, V s * dU s = 0 := fun s hs =>
    le_antisymm (f0 ▸ hanti (left_mem_Icc.2 hL.le) hs hs.1)
      (fL ▸ hanti hs (right_mem_Icc.2 hL.le) hs.2)
  have hint : ∀ s ∈ Ioo 0 L, U s = 0 := by
    intro s hs
    have h0 : HasDerivAt (fun x => V x * dU x) 0 s :=
      (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Icc_mem_nhds hs.1 hs.2) hflux)
    have h1 := (hU.eqn s hs).unique h0
    rw [neg_eq_zero, mul_eq_zero, mul_eq_zero] at h1
    exact (h1.resolve_left hlam.ne').resolve_left (hVpos s hs).ne'
  intro s hs
  have hcl : EqOn U (fun _ => 0) (closure (Ioo 0 L)) := by
    refine EqOn.of_subset_closure (s := Ioo 0 L) hint ?_ continuousOn_const subset_closure
      subset_rfl
    rw [closure_Ioo hL.ne]
    exact hU.cont
  exact hcl (by rwa [closure_Ioo hL.ne])

/-- **One-crossing criterion.** If `-(V h')' = P V h` with `P > lam > 0`, `h` changes sign once,
and `U` has no flux at the ends, then `-(V U')' = lam V U` forces `U = 0`. -/
theorem eq_zero_of_changesSignOnce (hV : ContinuousOn V (Icc 0 L))
    (hVpos : ∀ s ∈ Ioo 0 L, 0 < V s) (hU : Solves L V (fun _ => lam) U dU)
    (hh : Solves L V P h dh) (hP : ∀ s ∈ Ioo 0 L, lam < P s) (hlam : 0 < lam)
    (f0 : V 0 * dU 0 = 0) (fL : V L * dU L = 0) (g0 : V 0 * dh 0 = 0) (gL : V L * dh L = 0)
    (hcross : ChangesSignOnce L h) : ∀ s ∈ Icc 0 L, U s = 0 := by
  obtain ⟨c, hc, hcross⟩ := hcross
  have hL := hc.1.trans hc.2
  have e0 : EndCondition V U dU h dh 0 := Or.inr (by linear_combination U 0 * g0 - h 0 * f0)
  have eL : EndCondition V U dU h dh L := Or.inr (by linear_combination U L * gL - h L * fL)
  by_cases hneg : ∃ p ∈ Icc 0 L, U p < 0
  · obtain ⟨p, hp, hUp⟩ := hneg
    have h1 : 0 < -U c := pos_at_crossing (U := fun s => -U s) hc hcross hV hVpos hU.neg hh hP
      e0.neg_left eL.neg_left hp (neg_pos.2 hUp)
    have hle : ∀ s ∈ Icc 0 L, 0 ≤ -U s := fun s hs => by
      by_contra! hs0
      linarith [pos_at_crossing hc hcross hV hVpos hU hh hP e0 eL hs (neg_neg_iff_pos.1 hs0)]
    have h2 := eq_zero_of_nonneg hL hV hVpos hU.neg hlam (by linear_combination -f0)
      (by linear_combination -fL) hle
    exact fun s hs => neg_eq_zero.1 (h2 s hs)
  · push Not at hneg
    exact eq_zero_of_nonneg hL hV hVpos hU hlam f0 fL hneg

/-! ### Solutions over a whole period -/

/-- Reflection `s ↦ L - s`, for a weight and a potential that are even about `L / 2`. -/
theorem Solves.reflect (hU : Solves L V Q U dU) (hV : ∀ s ∈ Icc 0 L, V (L - s) = V s)
    (hQ : ∀ s ∈ Ioo 0 L, Q (L - s) = Q s) :
    Solves L V Q (fun s => U (L - s)) (fun s => -dU (L - s)) := by
  have hI : MapsTo (fun s => L - s) (Icc 0 L) (Icc 0 L) := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hI' : ∀ s ∈ Ioo 0 L, L - s ∈ Ioo 0 L := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hc : ContinuousOn (fun s => L - s) (Icc 0 L) := by fun_prop
  refine ⟨hU.cont.comp hc hI, (hU.cont_deriv.comp hc hI).neg, fun s hs =>
    (hU.deriv _ (hI' s hs)).comp_const_sub L s, fun s hs => ?_⟩
  have h := ((hU.eqn _ (hI' s hs)).comp_const_sub L s).neg
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx
    simp [hV x (Ioo_subset_Icc_self hx)]
  · rw [hV s (Ioo_subset_Icc_self hs), hQ s hs]
    ring

/-- Two solutions of one equation whose Wronskian vanishes at one point are proportional if one of
them is positive. -/
theorem Solves.eq_const_mul {g dg : ℝ → ℝ} {t : ℝ} (hL : 0 < L) (hV : ContinuousOn V (Icc 0 L))
    (hVpos : ∀ s ∈ Ioo 0 L, 0 < V s) (hU : Solves L V Q U dU) (hg : Solves L V Q g dg)
    (gpos : ∀ s ∈ Ioo 0 L, 0 < g s) (ht : t ∈ Icc 0 L) (h0 : U t * dg t - g t * dU t = 0) :
    ∃ c, ∀ s ∈ Icc 0 L, U s = c * g s ∧ dU s = c * dg s := by
  have hd : ∀ s ∈ Ioo 0 L, HasDerivAt (fun s => U s * (V s * dg s) - g s * (V s * dU s)) 0 s :=
    fun s hs => (((hU.deriv s hs).mul (hg.eqn s hs)).sub
      ((hg.deriv s hs).mul (hU.eqn s hs))).congr_deriv (by ring)
  have hc : ContinuousOn (fun s => U s * (V s * dg s) - g s * (V s * dU s)) (Icc 0 L) :=
    (hU.cont.mul (hV.mul hg.cont_deriv)).sub (hg.cont.mul (hV.mul hU.cont_deriv))
  -- the Wronskian is constant, hence zero
  have hW : ∀ s ∈ Ioo 0 L, U s * dg s - g s * dU s = 0 := by
    intro s hs
    have e : U s * (V s * dg s) - g s * (V s * dU s) = 0 := by
      have ht0 : U t * (V t * dg t) - g t * (V t * dU t) = 0 := by linear_combination V t * h0
      rcases lt_trichotomy s t with h | rfl | h
      · obtain ⟨ξ, -, hξ⟩ := exists_hasDerivAt_eq_slope _ (fun _ => 0) h
          (hc.mono (Icc_subset_Icc hs.1.le ht.2))
          fun x hx => hd x ⟨hs.1.trans hx.1, hx.2.trans_le ht.2⟩
        have := (div_eq_zero_iff.1 hξ.symm).resolve_right (sub_pos.2 h).ne'
        linarith
      · exact ht0
      · obtain ⟨ξ, -, hξ⟩ := exists_hasDerivAt_eq_slope _ (fun _ => 0) h
          (hc.mono (Icc_subset_Icc ht.1 hs.2.le))
          fun x hx => hd x ⟨ht.1.trans_lt hx.1, hx.2.trans hs.2⟩
        have := (div_eq_zero_iff.1 hξ.symm).resolve_right (sub_pos.2 h).ne'
        linarith
    exact (mul_eq_zero.1 (by linear_combination e :
      V s * (U s * dg s - g s * dU s) = 0)).resolve_left (hVpos s hs).ne'
  -- hence the quotient is constant
  have hq : ∀ s ∈ Ioo 0 L, HasDerivAt (fun s => U s / g s) 0 s := fun s hs =>
    ((hU.deriv s hs).div (hg.deriv s hs) (gpos s hs).ne').congr_deriv (by
      rw [show dU s * g s - U s * dg s = 0 by linear_combination -hW s hs, zero_div])
  have hmid : L / 2 ∈ Ioo 0 L := ⟨by linarith, by linarith⟩
  have h1 : ∀ s ∈ Ioo 0 L, U s = U (L / 2) / g (L / 2) * g s := fun s hs => by
    rw [← isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun x hx => (hq x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hq x hx).deriv)
      hs hmid, div_mul_cancel₀ _ (gpos s hs).ne']
  have h2 : ∀ s ∈ Ioo 0 L, dU s = U (L / 2) / g (L / 2) * dg s := fun s hs => by
    refine mul_left_cancel₀ (gpos s hs).ne' ?_
    linear_combination -hW s hs + dg s * h1 s hs
  have hcl : Icc 0 L ⊆ closure (Ioo 0 L) := (closure_Ioo hL.ne).ge
  exact ⟨_, fun s hs => ⟨EqOn.of_subset_closure h1 hU.cont (continuousOn_const.mul hg.cont)
    Ioo_subset_Icc_self hcl hs, EqOn.of_subset_closure h2 hU.cont_deriv
    (continuousOn_const.mul hg.cont_deriv) Ioo_subset_Icc_self hcl hs⟩⟩

/-- The derivative of a solution that is even about `L / 2` is odd. -/
theorem Solves.deriv_reflect (hU : Solves L V Q U dU) (hL : 0 < L)
    (hsym : ∀ s ∈ Icc 0 L, U (L - s) = U s) : ∀ s ∈ Icc 0 L, dU (L - s) = -dU s := by
  have hI : MapsTo (fun s => L - s) (Icc 0 L) (Icc 0 L) := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hc : ContinuousOn (fun s => L - s) (Icc 0 L) := by fun_prop
  refine EqOn.of_subset_closure (s := Ioo 0 L) (fun s hs => ?_) (hU.cont_deriv.comp hc hI)
    hU.cont_deriv.neg Ioo_subset_Icc_self (closure_Ioo hL.ne).ge
  have h1 := (hU.deriv (L - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp_const_sub L s
  have h2 := (hU.deriv s hs).congr_of_eventuallyEq (f₁ := fun s => U (L - s)) (by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx using hsym x (Ioo_subset_Icc_self hx))
  change dU (L - s) = -dU s
  linarith [h1.unique h2]

/-- **Half a period.** `V` is even about `L / 2`, and so is a positive solution `g` of
`-(V g')' = lam V g` with `g 0 = 0`. If `-(V h')' = P V h` with `P > lam`, `h > 0` on `(0, L / 2)`
and `h' 0 = 0`, then a solution `w` of the equation of `g` with `w 0 > 0`, `w' 0 = 0` has
`w' L < 0`. -/
theorem deriv_neg_of_half_period {g dg w dw : ℝ → ℝ} (hL : 0 < L) (hV : ContinuousOn V (Icc 0 L))
    (hVpos : ∀ s ∈ Ioo 0 L, 0 < V s) (hVsym : ∀ s ∈ Icc 0 L, V (L - s) = V s)
    (hg : Solves L V (fun _ => lam) g dg) (gpos : ∀ s ∈ Ioo 0 L, 0 < g s)
    (gsym : ∀ s ∈ Icc 0 L, g (L - s) = g s) (g0 : g 0 = 0) (hh : Solves L V P h dh)
    (hP : ∀ s ∈ Ioo 0 L, lam < P s) (hpos : ∀ s ∈ Ioo 0 (L / 2), 0 < h s) (dh0 : dh 0 = 0)
    (hw : Solves L V (fun _ => lam) w dw) (w0 : 0 < w 0) (dw0 : dw 0 = 0) : dw L < 0 := by
  have hr := hw.reflect hVsym fun _ _ => rfl
  have h0I : (0 : ℝ) ∈ Icc 0 L := left_mem_Icc.2 hL.le
  have hmid : L / 2 ∈ Icc 0 L := ⟨by linarith, by linarith⟩
  have hLL : L - L / 2 = L / 2 := by ring
  -- the part of `w` that is even about `L / 2` is a multiple of `g`
  have hsum : w 0 + w L = 0 := by
    have hdg : dg (L / 2) = 0 := by
      have := hg.deriv_reflect hL gsym _ hmid
      rw [hLL] at this
      linarith
    obtain ⟨c, hc⟩ := (hw.add hr).eq_const_mul hL hV hVpos hg gpos hmid (by simp [hdg, hLL])
    simpa [g0] using (hc 0 h0I).1
  -- the odd part `o` has `o 0 > 0` and vanishes at `L / 2`
  have ho := hw.add hr.neg
  obtain ⟨a, b, ha, hab, hb, ha0, -, pos, -, zb⟩ := exists_nodal_interval hL ho.cont h0I
    (by simp only [sub_zero]; linarith)
  obtain rfl : a = 0 := le_antisymm ha0 ha
  have hbL : b ≤ L / 2 := by
    by_contra! hlt
    have := pos (L / 2) ⟨by linarith, hlt⟩
    simp [hLL] at this
  replace zb := zb.resolve_right (by linarith)
  -- compare it with `h` on its first nodal interval
  have posh : ∀ s ∈ Ioo 0 b, 0 < h s := fun s hs => hpos s ⟨hs.1, hs.2.trans_le hbL⟩
  have hV0 := nonneg_Icc hL hV hVpos
  have hh0 := nonneg_Icc hab (hh.cont.mono (Icc_subset_Icc_right hb)) posh
  by_contra! hneg
  refine no_positive_pair hV hVpos ho hh hP le_rfl hab hb pos posh ?_ ?_
  · have := mul_nonneg (hV0 0 h0I) (mul_nonneg (hh0 0 (left_mem_Icc.2 hab.le)) hneg)
    simp only [dh0, dw0, sub_zero]
    linarith
  · have := mul_nonneg (hV0 b ⟨hab.le, hb⟩) (mul_nonneg (hh0 b (right_mem_Icc.2 hab.le))
      (neg_nonneg.2 (ho.deriv_nonpos le_rfl hab hb pos zb)))
    rw [zb]
    linarith

/-- **A whole period.** `w` is a solution on `[0, 2 L]` for the weight that is even about `L`, and
`g` is as in `deriv_neg_of_half_period`. If `w' 0 = 0`, then `w' (2 L) = -2 w' L`. -/
theorem deriv_period {g dg w dw : ℝ → ℝ} (hL : 0 < L) (hV : ContinuousOn V (Icc 0 L))
    (hVpos : ∀ s ∈ Ioo 0 L, 0 < V s) (hg : Solves L V Q g dg) (gpos : ∀ s ∈ Ioo 0 L, 0 < g s)
    (gsym : ∀ s ∈ Icc 0 L, g (L - s) = g s) (g0 : g 0 = 0) (hw : Solves L V Q w dw)
    (hw' : Solves L V Q (fun s => w (2 * L - s)) fun s => -dw (2 * L - s)) (dw0 : dw 0 = 0) :
    dw (2 * L) = -2 * dw L := by
  have h0I : (0 : ℝ) ∈ Icc 0 L := left_mem_Icc.2 hL.le
  have hLI : L ∈ Icc 0 L := right_mem_Icc.2 hL.le
  have e : 2 * L - L = L := by ring
  have gL : g L = 0 := by simpa [g0] using gsym 0 h0I
  obtain ⟨c, hc⟩ := (hw.add hw'.neg).eq_const_mul hL hV hVpos hg gpos hLI (by simp [e, gL])
  have h1 := (hc 0 h0I).2
  have h2 := (hc L hLI).2
  have h3 := hg.deriv_reflect hL gsym 0 h0I
  simp only [sub_zero, neg_neg, dw0, zero_add, e] at h1 h2 h3
  linear_combination h1 + h2 + c * h3

end Comparison

/-! ### Profile curves of invariant minimal hypersurfaces -/

variable {L lam : ℝ} {m : Fin 3 → ℕ}

/-- Profile curve `γ : [0, L] → S²` of a minimal hypersurface of
`Sⁿ⁺¹ ⊂ ℝ^(m₀+1) × ℝ^(m₁+1) × ℝ^(m₂+1)`, `n = 1 + m₀ + m₁ + m₂`, that is invariant under
`O(m₀+1) × O(m₁+1) × O(m₂+1)`: `γ i` is the radius in the `i`-th factor, or the signed coordinate
if `m i = 0`. The parameter is arc length, `T` is the tangent, `ν` the normal, and `T_deriv` is the
minimal surface equation. -/
structure MinimalProfile (m : Fin 3 → ℕ) (L : ℝ) where
  /-- the curve -/
  γ : Fin 3 → ℝ → ℝ
  /-- its unit tangent -/
  T : Fin 3 → ℝ → ℝ
  /-- its unit normal in `S²` -/
  ν : Fin 3 → ℝ → ℝ
  L_pos : 0 < L
  γ_cont : ∀ i, ContinuousOn (γ i) (Icc 0 L)
  T_cont : ∀ i, ContinuousOn (T i) (Icc 0 L)
  pos : ∀ i, m i ≠ 0 → ∀ s ∈ Ioo 0 L, 0 < γ i s
  frame : ∀ s ∈ Ioo 0 L, ∀ i j,
    γ i s * γ j s + T i s * T j s + ν i s * ν j s = if i = j then 1 else 0
  γ_deriv : ∀ i, ∀ s ∈ Ioo 0 L, HasDerivAt (γ i) (T i s) s
  T_deriv : ∀ i, ∀ s ∈ Ioo 0 L,
    HasDerivAt (T i) (-γ i s + (∑ j, m j * ν j s / γ j s) * ν i s) s

namespace MinimalProfile

/-- Dimension of the hypersurface. -/
def dim (m : Fin 3 → ℕ) : ℕ := 1 + ∑ i, m i

variable (C : MinimalProfile m L)

/-- Volume of the orbits, up to a constant. -/
def V (s : ℝ) : ℝ := ∏ i, C.γ i s ^ m i

theorem V_cont : ContinuousOn C.V (Icc 0 L) :=
  continuousOn_finsetProd _ fun i _ => (C.γ_cont i).pow (m i)

theorem V_pos : ∀ s ∈ Ioo 0 L, 0 < C.V s := fun s hs => Finset.prod_pos fun i _ => by
  by_cases h : m i = 0
  · simp [h]
  · exact pow_pos (C.pos i h s hs) _

theorem V_deriv : ∀ s ∈ Ioo 0 L,
    HasDerivAt C.V (C.V s * ∑ j, m j * C.T j s / C.γ j s) s := by
  intro s hs
  have hpow : ∀ i, HasDerivAt (fun x => C.γ i x ^ m i)
      (C.γ i s ^ m i * (m i * C.T i s / C.γ i s)) s := fun i => by
    refine ((C.γ_deriv i s hs).fun_pow (m i)).congr_deriv ?_
    rcases h : m i with - | k
    · simp
    · have := (C.pos i (by simp [h]) s hs).ne'
      simp only [Nat.add_sub_cancel, pow_succ]
      field_simp
  have h := ((hpow 0).mul (hpow 1)).mul (hpow 2)
  have e : C.V = (fun x => C.γ 0 x ^ m 0) * (fun x => C.γ 1 x ^ m 1) * fun x => C.γ 2 x ^ m 2 := by
    ext x
    simp [V, Fin.prod_univ_three]
  rw [e]
  refine h.congr_deriv ?_
  simp only [Fin.sum_univ_three, Pi.mul_apply]
  ring

/-- **The coordinates.** `-(V γᵢ')' = (n - mᵢ/γᵢ²) V γᵢ`: the radii and the height come from the
eigenfunctions `x_a` of the hypersurface, with eigenvalue `n`. -/
theorem coord_solves (i : Fin 3) :
    Solves L C.V (fun s => dim m - m i / C.γ i s ^ 2) (C.γ i) (C.T i) where
  cont := C.γ_cont i
  cont_deriv := C.T_cont i
  deriv := C.γ_deriv i
  eqn s hs := by
    refine ((C.V_deriv s hs).mul (C.T_deriv i s hs)).congr_deriv ?_
    have hj : ∀ j, m j * C.T j s / C.γ j s * C.T i s + m j * C.ν j s / C.γ j s * C.ν i s
        = (if j = i then m i / C.γ i s ^ 2 * C.γ i s else 0) - m j * C.γ i s := fun j => by
      by_cases h : m j = 0
      · by_cases hji : j = i
        · subst hji
          simp [h]
        · simp [h, hji]
      · have hne := (C.pos j h s hs).ne'
        have hf := C.frame s hs j i
        by_cases hji : j = i
        · subst hji
          simp only [ite_true] at hf ⊢
          field_simp
          linear_combination hf
        · simp only [ite_eq_right hji] at hf ⊢
          field_simp
          linear_combination (m j : ℝ) * hf
    have hsum := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => hj j
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i), ← Finset.sum_mul] at hsum
    have hd : ((dim m : ℕ) : ℝ) = 1 + ∑ j, (m j : ℝ) := by simp [dim]
    rw [hd]
    linear_combination C.V s * hsum

/-- The cone function `√mⱼ γᵢ - √mᵢ γⱼ`, zero on the cone over a product of spheres. -/
noncomputable def cone (i j : Fin 3) (s : ℝ) : ℝ := √(m j) * C.γ i s - √(m i) * C.γ j s

/-- **The cone function is a strict supersolution** on each side of its zero set:
`-(V h')' = (n + √(mᵢ mⱼ)/(γᵢ γⱼ)) V h`. -/
theorem cone_solves {i j : Fin 3} (hi : m i ≠ 0) (hj : m j ≠ 0) :
    Solves L C.V (fun s => dim m + √(m i) * √(m j) / (C.γ i s * C.γ j s)) (C.cone i j)
      (fun s => √(m j) * C.T i s - √(m i) * C.T j s) where
  cont := (continuousOn_const.mul (C.γ_cont i)).sub (continuousOn_const.mul (C.γ_cont j))
  cont_deriv := (continuousOn_const.mul (C.T_cont i)).sub (continuousOn_const.mul (C.T_cont j))
  deriv s hs := ((C.γ_deriv i s hs).const_mul _).sub ((C.γ_deriv j s hs).const_mul _)
  eqn s hs := by
    have h := (((C.coord_solves i).eqn s hs).const_mul √(m j)).sub
      (((C.coord_solves j).eqn s hs).const_mul √(m i))
    have e : (fun x => C.V x * (√(m j) * C.T i x - √(m i) * C.T j x)) =
        (fun x => √(m j) * (C.V x * C.T i x)) - fun x => √(m i) * (C.V x * C.T j x) := by
      ext x
      simp only [Pi.sub_apply]
      ring
    rw [e]
    refine h.congr_deriv ?_
    have hγi := (C.pos i hi s hs).ne'
    have hγj := (C.pos j hj s hs).ne'
    have hsi : √(m i : ℝ) ^ 2 = m i := Real.sq_sqrt (Nat.cast_nonneg _)
    have hsj : √(m j : ℝ) ^ 2 = m j := Real.sq_sqrt (Nat.cast_nonneg _)
    simp only [cone]
    rw [← hsi, ← hsj, Real.sqrt_sq (Real.sqrt_nonneg _), Real.sqrt_sq (Real.sqrt_nonneg _)]
    field_simp
    ring

end MinimalProfile

/-! ### Yau's equality for invariant minimal hypersurfaces -/

namespace MinimalProfile

variable (C : MinimalProfile m L)

/-- Potential of the equation for eigenfunctions `U(s) Y₀ Y₁ Y₂` with eigenvalue `lam`, where `Yᵢ`
is a spherical harmonic of degree `l i` on the sphere of dimension `m i`, so that its own
eigenvalue is `l i (l i + m i - 1)`. -/
noncomputable def potential (l : Fin 3 → ℕ) (lam s : ℝ) : ℝ :=
  lam - ∑ i, l i * (l i + m i - 1) / C.γ i s ^ 2

theorem potential_term_nonneg (l : Fin 3 → ℕ) (j : Fin 3) (s : ℝ) :
    0 ≤ (l j * (l j + m j - 1) / C.γ j s ^ 2 : ℝ) := by
  rcases h : l j with - | k
  · simp
  · push_cast
    have h1 : (0 : ℝ) ≤ k := k.cast_nonneg
    have h2 : (0 : ℝ) ≤ m j := (m j).cast_nonneg
    have : (0 : ℝ) ≤ k + 1 + m j - 1 := by linarith
    positivity

theorem potential_le (l : Fin 3 → ℕ) (s : ℝ) : C.potential l lam s ≤ lam :=
  sub_le_self _ (Finset.sum_nonneg fun j _ => C.potential_term_nonneg l j s)

theorem potential_le_of_degree {l : Fin 3 → ℕ} {i : Fin 3} (hl : l i ≠ 0) (hm : m i ≠ 0) (s : ℝ) :
    C.potential l lam s ≤ lam - m i / C.γ i s ^ 2 := by
  refine sub_le_sub_left (le_trans ?_ (Finset.single_le_sum
    (fun j _ => C.potential_term_nonneg l j s) (Finset.mem_univ i))) _
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have h1 : (1 : ℝ) ≤ l i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hl
  have h2 : (1 : ℝ) ≤ m i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm
  nlinarith

/-- A comparison function changes sign exactly once along the curve: a coordinate (`m i = 0`), or a
cone function. -/
def OneCrossing : Prop :=
  (∃ i, m i = 0 ∧ ChangesSignOnce L (C.γ i)) ∨
    ∃ i j, m i ≠ 0 ∧ m j ≠ 0 ∧ ChangesSignOnce L (C.cone i j)

/-- `U` is the radial part of an eigenfunction `U(s) Y₀ Y₁ Y₂` with eigenvalue `lam`. On a sphere
of dimension `0`, that is, for a signed coordinate, only degree `0` is allowed. -/
structure IsEigenfunction (l : Fin 3 → ℕ) (lam : ℝ) (U dU : ℝ → ℝ) : Prop where
  solves : Solves L C.V (C.potential l lam) U dU
  ne_zero : ∃ s ∈ Icc 0 L, U s ≠ 0
  degree : ∀ i, m i = 0 → l i = 0

variable {C} {l : Fin 3 → ℕ} {U dU W dW : ℝ → ℝ}

/-- **Non-invariant sectors.** If `l i ≠ 0` for some `i`, then `n ≤ lam`: compare with the radius
`γ i > 0`. -/
theorem IsEigenfunction.dim_le_of_degree (hU : C.IsEigenfunction l lam U dU) {i : Fin 3}
    (hi : l i ≠ 0) (e0 : EndCondition C.V U dU (C.γ i) (C.T i) 0)
    (eL : EndCondition C.V U dU (C.γ i) (C.T i) L) : (dim m : ℝ) ≤ lam := by
  by_contra! hlt
  have hmi : m i ≠ 0 := fun h => hi (hU.degree i h)
  obtain ⟨p, hp, hUp⟩ := hU.ne_zero
  exact hUp (eq_zero_of_pos C.L_pos C.V_cont C.V_pos hU.solves (C.coord_solves i)
    (fun s _ => (C.potential_le_of_degree hi hmi s).trans_lt (sub_lt_sub_right hlt _)) e0 eL
    (C.pos i hmi) p hp)

/-- **Invariant sector.** An invariant eigenfunction without flux at the ends has `n ≤ lam` if a
comparison function without flux at the ends changes sign once. -/
theorem IsEigenfunction.dim_le_of_changesSignOnce {P h dh : ℝ → ℝ}
    (hU : C.IsEigenfunction l lam U dU) (hl : ∀ i, l i = 0) (hlam : 0 < lam)
    (hh : Solves L C.V P h dh) (hP : ∀ s ∈ Ioo 0 L, dim m ≤ P s) (f0 : C.V 0 * dU 0 = 0)
    (fL : C.V L * dU L = 0) (g0 : C.V 0 * dh 0 = 0) (gL : C.V L * dh L = 0)
    (hcross : ChangesSignOnce L h) : (dim m : ℝ) ≤ lam := by
  by_contra! hlt
  obtain ⟨p, hp, hUp⟩ := hU.ne_zero
  have e : C.potential l lam = fun _ => lam := by
    ext s
    simp [potential, hl]
  exact hUp (eq_zero_of_changesSignOnce C.V_cont C.V_pos (e ▸ hU.solves) hh
    (fun s hs => hlt.trans_le (hP s hs)) hlam f0 fL g0 gL hcross p hp)

theorem dim_le_cone_potential {i j : Fin 3} (hi : m i ≠ 0) (hj : m j ≠ 0) :
    ∀ s ∈ Ioo 0 L, (dim m : ℝ) ≤ dim m + √(m i) * √(m j) / (C.γ i s * C.γ j s) := fun s hs =>
  le_add_of_nonneg_right (div_nonneg (by positivity)
    (mul_pos (C.pos i hi s hs) (C.pos j hj s hs)).le)

/-- **Lower bound for arcs.** -/
theorem IsEigenfunction.dim_le (hU : C.IsEigenfunction l lam U dU) (hlam : 0 < lam)
    (h0 : C.V 0 = 0) (hL : C.V L = 0) (hcross : C.OneCrossing) : (dim m : ℝ) ≤ lam := by
  by_cases hl : ∀ i, l i = 0
  · have f0 : ∀ y : ℝ, C.V 0 * y = 0 := fun _ => by rw [h0, zero_mul]
    have fL : ∀ y : ℝ, C.V L * y = 0 := fun _ => by rw [hL, zero_mul]
    rcases hcross with ⟨i, hi, hc⟩ | ⟨i, j, hi, hj, hc⟩
    · exact hU.dim_le_of_changesSignOnce hl hlam (C.coord_solves i) (fun s _ => by simp [hi])
        (f0 _) (fL _) (f0 _) (fL _) hc
    · exact hU.dim_le_of_changesSignOnce hl hlam (C.cone_solves hi hj)
        (dim_le_cone_potential hi hj) (f0 _) (fL _) (f0 _) (fL _) hc
  · push Not at hl
    obtain ⟨i, hi⟩ := hl
    exact hU.dim_le_of_degree hi (Or.inr (by simp [h0])) (Or.inr (by simp [hL]))

/-- The coordinates of the hypersurface are eigenfunctions with eigenvalue `n`. -/
theorem coord_isEigenfunction (C : MinimalProfile m L) (i : Fin 3)
    (hne : ∃ s ∈ Icc 0 L, C.γ i s ≠ 0) :
    C.IsEigenfunction (if m i = 0 then 0 else Pi.single i 1) (dim m) (C.γ i) (C.T i) where
  solves := by
    have e : C.potential (if m i = 0 then 0 else Pi.single i 1) (dim m) =
        fun s => dim m - m i / C.γ i s ^ 2 := by
      ext s
      by_cases h : m i = 0
      · simp [potential, h]
      · rw [potential, ite_eq_right h, Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          simp [Pi.single_eq_of_ne hj]
        · simp
    rw [e]
    exact C.coord_solves i
  ne_zero := hne
  degree j hj := by
    by_cases h : m i = 0
    · simp [h]
    · have : j ≠ i := fun e => h (e ▸ hj)
      simp [h, Pi.single_eq_of_ne this]

/-- **Yau's equality for arcs.** Let the profile curve run between two points where the orbits
collapse (`V = 0`), and let the height, or a cone function, change sign exactly once along it. Then
the least positive eigenvalue of the hypersurface is its dimension. -/
theorem isLeast_dim_of_arc (C : MinimalProfile m L) (h0 : C.V 0 = 0) (hL : C.V L = 0)
    (hcross : C.OneCrossing) :
    IsLeast {lam : ℝ | 0 < lam ∧ ∃ l U dU, C.IsEigenfunction l lam U dU} (dim m) := by
  refine ⟨⟨by unfold dim; positivity, ?_⟩, fun lam h => ?_⟩
  · have hne : ∃ i, ∃ s ∈ Icc 0 L, C.γ i s ≠ 0 := by
      rcases hcross with ⟨i, -, c, hc, h⟩ | ⟨i, -, hi, -, -⟩
      · obtain ⟨s, hs⟩ := nonempty_Ioo.2 hc.1
        obtain ⟨t, ht⟩ := nonempty_Ioo.2 hc.2
        exact ⟨i, s, ⟨hs.1.le, (hs.2.trans hc.2).le⟩, left_ne_zero_of_mul (h s hs t ht).ne⟩
      · obtain ⟨s, hs⟩ := nonempty_Ioo.2 C.L_pos
        exact ⟨i, s, Ioo_subset_Icc_self hs, (C.pos i hi s hs).ne'⟩
    obtain ⟨i, hi⟩ := hne
    exact ⟨_, _, _, C.coord_isEigenfunction i hi⟩
  · obtain ⟨hlam, l, U, dU, hU⟩ := h
    exact hU.dim_le hlam h0 hL hcross

/-! ### Closed profile curves with a mirror symmetry -/

variable (C) in
/-- Eigenfunction on the closed hypersurface whose profile consists of a half curve and its mirror
image: `U` is its radial part on the half curve and `W` on the mirror image, both in the parameter
of the half curve, and the two match to first order where the halves meet. -/
structure IsDoubledEigenfunction (l : Fin 3 → ℕ) (lam : ℝ) (U dU W dW : ℝ → ℝ) : Prop where
  upper : Solves L C.V (C.potential l lam) U dU
  lower : Solves L C.V (C.potential l lam) W dW
  match_left : U 0 = W 0 ∧ dU 0 = -dW 0
  match_right : U L = W L ∧ dU L = -dW L
  ne_zero : ∃ s ∈ Icc 0 L, U s ≠ 0 ∨ W s ≠ 0
  degree : ∀ i, m i = 0 → l i = 0

variable (C) in
/-- `C` is one half of a closed curve that is symmetric under `γ k ↦ -γ k`: it leaves the mirror
`γ k = 0` and returns to it orthogonally, and stays on one side in between. -/
structure IsHalfCurve (k : Fin 3) : Prop where
  coord : m k = 0
  left : C.γ k 0 = 0
  right : C.γ k L = 0
  above : ∀ s ∈ Ioo 0 L, 0 < C.γ k s
  orth_left : ∀ i, i ≠ k → C.T i 0 = 0
  orth_right : ∀ i, i ≠ k → C.T i L = 0

/-- **Lower bound for closed curves with a mirror symmetry.** The odd part of an eigenfunction
vanishes on the mirror and is compared with the height `γ k > 0`. The even part has no flux through
the mirror and is compared with a radius or with the cone function. -/
theorem IsDoubledEigenfunction.dim_le {k i j : Fin 3}
    (hU : C.IsDoubledEigenfunction l lam U dU W dW) (hlam : 0 < lam) (hC : C.IsHalfCurve k)
    (hi : m i ≠ 0) (hj : m j ≠ 0) (hcross : ChangesSignOnce L (C.cone i j)) :
    (dim m : ℝ) ≤ lam := by
  by_contra! hlt
  -- the odd part vanishes
  have hodd : ∀ s ∈ Icc 0 L, U s + -W s = 0 := by
    refine eq_zero_of_pos C.L_pos C.V_cont C.V_pos (hU.upper.add hU.lower.neg) (C.coord_solves k)
      (fun s _ => ?_) (Or.inl ?_) (Or.inl ?_) hC.above
    · simpa [hC.coord] using (C.potential_le l s).trans_lt hlt
    · simp [hU.match_left.1]
    · simp [hU.match_right.1]
  -- so the even part is an eigenfunction
  have heven : C.IsEigenfunction l lam (fun s => U s + W s) (fun s => dU s + dW s) := by
    refine ⟨hU.upper.add hU.lower, ?_, hU.degree⟩
    obtain ⟨s, hs, h⟩ := hU.ne_zero
    refine ⟨s, hs, fun h0 => ?_⟩
    have h1 := hodd s hs
    rcases h with h | h <;> exact h (by linarith)
  have d0 : dU 0 + dW 0 = 0 := by simp [hU.match_left.2]
  have dL : dU L + dW L = 0 := by simp [hU.match_right.2]
  have hne : ∀ q, m q ≠ 0 → q ≠ k := fun q hq e => hq (e ▸ hC.coord)
  refine absurd hlt (not_lt.2 ?_)
  by_cases hl : ∀ q, l q = 0
  · exact heven.dim_le_of_changesSignOnce hl hlam (C.cone_solves hi hj)
      (dim_le_cone_potential hi hj) (by simp [d0]) (by simp [dL])
      (by simp [hC.orth_left i (hne i hi), hC.orth_left j (hne j hj)])
      (by simp [hC.orth_right i (hne i hi), hC.orth_right j (hne j hj)]) hcross
  · push Not at hl
    obtain ⟨q, hq⟩ := hl
    have hqk := hne q fun h => hq (hU.degree q h)
    exact heven.dim_le_of_degree hq (Or.inr (by simp [d0, hC.orth_left q hqk]))
      (Or.inr (by simp [dL, hC.orth_right q hqk]))

/-- **Yau's equality for closed profile curves with a mirror symmetry**, such as those of the
embedded minimal hypertori `S^(k-1) × S^(k-1) × S¹ ⊂ S^(2k)` of Carlotto and Schulz: if the cone
function changes sign exactly once on the half curve, then the least positive eigenvalue is the
dimension. -/
theorem isLeast_dim_of_double (C : MinimalProfile m L) {k i j : Fin 3} (hC : C.IsHalfCurve k)
    (hi : m i ≠ 0) (hj : m j ≠ 0) (hcross : ChangesSignOnce L (C.cone i j)) :
    IsLeast {lam : ℝ | 0 < lam ∧ ∃ l U dU W dW, C.IsDoubledEigenfunction l lam U dU W dW}
      (dim m) := by
  refine ⟨⟨by unfold dim; positivity, 0, C.γ k, C.T k, fun s => -C.γ k s, fun s => -C.T k s, ?_⟩,
    fun lam h => ?_⟩
  · obtain ⟨s, hs⟩ := nonempty_Ioo.2 C.L_pos
    have h := C.coord_isEigenfunction k ⟨s, Ioo_subset_Icc_self hs, (hC.above s hs).ne'⟩
    rw [ite_eq_left hC.coord] at h
    exact ⟨h.solves, h.solves.neg, by simp [hC.left], by simp [hC.right],
      ⟨s, Ioo_subset_Icc_self hs, Or.inl (hC.above s hs).ne'⟩, h.degree⟩
  · obtain ⟨hlam, l, U, dU, W, dW, hU⟩ := h
    exact hU.dim_le hlam hC hi hj hcross

/-! ### Embedded curves with symmetries cross once -/

/-- A continuous function that is odd about `L / 2` and vanishes only there changes sign once. -/
theorem changesSignOnce_of_odd {g : ℝ → ℝ} (hL : 0 < L) (hg : ContinuousOn g (Icc 0 L))
    (hodd : ∀ s ∈ Icc 0 L, g (L - s) = -g s) (hzero : ∀ s ∈ Icc 0 L, g s = 0 → s = L / 2) :
    ChangesSignOnce L g := by
  refine ⟨L / 2, ⟨by linarith, by linarith⟩, fun s hs t ht => ?_⟩
  have ht' : L - t ∈ Ioo 0 (L / 2) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hsub : uIcc s (L - t) ⊆ Ioo 0 (L / 2) := ordConnected_Ioo.uIcc_subset hs ht'
  have h1 : 0 < g s * g (L - t) := by
    by_contra! hle
    have h0 : (0 : ℝ) ∈ uIcc (g s) (g (L - t)) := by
      rw [mem_uIcc]
      rcases mul_nonpos_iff.1 hle with h | h
      · exact Or.inr ⟨h.2, h.1⟩
      · exact Or.inl h
    obtain ⟨r, hr, hr0⟩ := intermediate_value_uIcc
      (hg.mono fun r hr => ⟨(hsub hr).1.le, by linarith [(hsub hr).2]⟩) h0
    exact (hsub hr).2.ne (hzero r ⟨(hsub hr).1.le, by linarith [(hsub hr).2]⟩ hr0)
  rw [hodd t ⟨by linarith [ht.1], ht.2.le⟩] at h1
  linarith

/-- An embedded arc that is symmetric under the reflection `γ 2 ↦ -γ 2` crosses its mirror
exactly once. -/
theorem oneCrossing_of_mirror {p q : ℕ} (C : MinimalProfile ![p, q, 0] L)
    (hinj : InjOn (fun s i => C.γ i s) (Icc 0 L)) (hsym : ∀ s ∈ Icc 0 L,
      C.γ 0 (L - s) = C.γ 0 s ∧ C.γ 1 (L - s) = C.γ 1 s ∧ C.γ 2 (L - s) = -C.γ 2 s) :
    C.OneCrossing := by
  refine Or.inl ⟨2, by simp, changesSignOnce_of_odd C.L_pos (C.γ_cont 2)
    (fun s hs => (hsym s hs).2.2) fun s hs h => ?_⟩
  obtain ⟨h0, h1, h2⟩ := hsym s hs
  have e : L - s = s := hinj ⟨by linarith [hs.2], by linarith [hs.1]⟩ hs (by
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · simpa [h] using h2)
  linarith

/-- If the half curve is embedded and symmetric under the exchange of the two radii, then it
crosses the cone `γ 0 = γ 1` once, at its midpoint. -/
theorem cone_changesSignOnce {p : ℕ} (hp : p ≠ 0) (C : MinimalProfile ![p, p, 0] L)
    (hinj : InjOn (fun s i => C.γ i s) (Icc 0 L))
    (hsym : ∀ s ∈ Icc 0 L, C.γ 0 (L - s) = C.γ 1 s ∧ C.γ 2 (L - s) = C.γ 2 s) :
    (∀ s ∈ Icc 0 L, C.cone 0 1 (L - s) = -C.cone 0 1 s) ∧ ChangesSignOnce L (C.cone 0 1) := by
  have hsp : √(p : ℝ) ≠ 0 := by positivity
  have hsym' : ∀ s ∈ Icc 0 L, C.γ 1 (L - s) = C.γ 0 s := fun s hs => by
    have := (hsym (L - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).1
    rwa [sub_sub_cancel, eq_comm] at this
  have hodd : ∀ s ∈ Icc 0 L, C.cone 0 1 (L - s) = -C.cone 0 1 s := fun s hs => by
    simp only [cone, (hsym s hs).1, hsym' s hs, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  refine ⟨hodd, changesSignOnce_of_odd C.L_pos (C.cone_solves (i := 0) (j := 1) (by simpa using hp)
    (by simpa using hp)).cont hodd fun s hs h => ?_⟩
  simp only [cone, Matrix.cons_val_zero, Matrix.cons_val_one, ← mul_sub] at h
  have h01 : C.γ 0 s = C.γ 1 s := sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hsp)
  have e : L - s = s := hinj ⟨by linarith [hs.2], by linarith [hs.1]⟩ hs (by
    ext i
    fin_cases i
    · exact (hsym s hs).1.trans h01.symm
    · exact (hsym' s hs).trans h01
    · exact (hsym s hs).2)
  linarith

theorem dim_exchange (p : ℕ) : ((dim ![p, p, 0] : ℕ) : ℝ) = 2 * p + 1 := by
  simp [dim, Fin.sum_univ_three]
  ring

/-- **Yau's equality for the hypertori of Carlotto and Schulz**, and for every closed embedded
profile curve that is symmetric under `γ 2 ↦ -γ 2` and under the exchange of the two radii. The
curve `C` is the half on which `γ 2 ≥ 0`. The hypersurface has dimension `2 p + 1` and topology
`S^p × S^p × S¹`. -/
theorem isLeast_dim_of_exchange {p : ℕ} (hp : p ≠ 0) (C : MinimalProfile ![p, p, 0] L)
    (hC : C.IsHalfCurve 2) (hinj : InjOn (fun s i => C.γ i s) (Icc 0 L))
    (hsym : ∀ s ∈ Icc 0 L, C.γ 0 (L - s) = C.γ 1 s ∧ C.γ 2 (L - s) = C.γ 2 s) :
    IsLeast {lam : ℝ | 0 < lam ∧ ∃ l U dU W dW, C.IsDoubledEigenfunction l lam U dU W dW}
      (2 * p + 1) := by
  rw [← dim_exchange]
  exact C.isLeast_dim_of_double hC (i := 0) (j := 1) (by simpa using hp) (by simpa using hp)
    (C.cone_changesSignOnce hp hinj hsym).2

/-- **Perdomo's criterion holds for every `p`.** For the curves of `isLeast_dim_of_exchange`, of
period `2 L`, let `w` solve `(V w')' + (2 p + 1) V w = 0` with `w 0 = 1`, `w' 0 = 0`, where `s = 0`
is a point on the mirror `γ 2 = 0`. Then `w' (2 L) > 0`. (`hw'` is the equation on the mirror image
of `C`.) In Perdomo's papers arXiv:2508.09104 and 2606.16980 this inequality is the criterion for
`λ₁ = 2 p + 1`, checked there numerically for `p ≤ 259`. -/
theorem deriv_period_pos {p : ℕ} (hp : p ≠ 0) (C : MinimalProfile ![p, p, 0] L)
    (hC : C.IsHalfCurve 2) (hinj : InjOn (fun s i => C.γ i s) (Icc 0 L))
    (hsym : ∀ s ∈ Icc 0 L, C.γ 0 (L - s) = C.γ 1 s ∧ C.γ 2 (L - s) = C.γ 2 s) {w dw : ℝ → ℝ}
    (hw : Solves L C.V (fun _ => 2 * p + 1) w dw)
    (hw' : Solves L C.V (fun _ => 2 * p + 1) (fun s => w (2 * L - s)) fun s => -dw (2 * L - s))
    (w0 : w 0 = 1) (dw0 : dw 0 = 0) : 0 < dw (2 * L) := by
  obtain ⟨hodd, c, hc, hcross⟩ := C.cone_changesSignOnce hp hinj hsym
  have hm0 : (![p, p, 0] : Fin 3 → ℕ) 0 ≠ 0 := by simpa using hp
  have hm1 : (![p, p, 0] : Fin 3 → ℕ) 1 ≠ 0 := by simpa using hp
  have hL := C.L_pos
  have hz : Solves L C.V (fun _ => 2 * p + 1) (C.γ 2) (C.T 2) := by
    simpa [dim_exchange] using C.coord_solves 2
  have hVsym : ∀ s ∈ Icc 0 L, C.V (L - s) = C.V s := fun s hs => by
    have h1 := (hsym (L - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).1
    rw [sub_sub_cancel] at h1
    simp [V, Fin.prod_univ_three, (hsym s hs).1, ← h1, mul_comm]
  have hh := C.cone_solves hm0 hm1
  have hP : ∀ s ∈ Ioo 0 L, (2 * p + 1 : ℝ) < dim ![p, p, 0] + √((![p, p, 0] : Fin 3 → ℕ) 0 : ℝ)
      * √((![p, p, 0] : Fin 3 → ℕ) 1 : ℝ) / (C.γ 0 s * C.γ 1 s) := fun s hs => by
    rw [dim_exchange]
    exact lt_add_of_pos_right _ (div_pos (by simpa using Nat.pos_of_ne_zero hp)
      (mul_pos (C.pos 0 hm0 s hs) (C.pos 1 hm1 s hs)))
  have dh0 : √((![p, p, 0] : Fin 3 → ℕ) 1 : ℝ) * C.T 0 0
      - √((![p, p, 0] : Fin 3 → ℕ) 0 : ℝ) * C.T 1 0 = 0 := by
    simp [hC.orth_left 0 (by decide), hC.orth_left 1 (by decide)]
  -- the crossing point is the midpoint
  obtain rfl : c = L / 2 := by
    have h0 : C.cone 0 1 (L / 2) = 0 := by
      have := hodd (L / 2) ⟨by linarith, by linarith⟩
      rw [show L - L / 2 = L / 2 by ring] at this
      linarith
    obtain ⟨t, ht⟩ := nonempty_Ioo.2 hc.2
    obtain ⟨s, hs⟩ := nonempty_Ioo.2 hc.1
    rcases lt_trichotomy c (L / 2) with h | h | h
    · simpa [h0] using hcross s hs (L / 2) ⟨h, by linarith⟩
    · exact h
    · simpa [h0] using hcross (L / 2) ⟨by linarith, h⟩ t ht
  have hneg : dw L < 0 := by
    obtain ⟨t, ht⟩ := nonempty_Ioo.2 hc.2
    have key := fun {h dh : ℝ → ℝ} hh hpos dh0 => deriv_neg_of_half_period (h := h) (dh := dh) hL
      C.V_cont C.V_pos hVsym hz hC.above (fun s hs => (hsym s hs).2) hC.left hh hP hpos dh0 hw
      (by simp [w0]) dw0
    rcases lt_or_ge (C.cone 0 1 t) 0 with h | h
    · exact key hh (fun s hs => by nlinarith [hcross s hs t ht]) dh0
    · exact key hh.neg (fun s hs => by nlinarith [hcross s hs t ht]) (neg_eq_zero.2 dh0)
  rw [deriv_period hL C.V_cont C.V_pos hz hC.above (fun s hs => (hsym s hs).2) hC.left hw hw' dw0]
  linarith

/-! ### Example: Clifford hypersurfaces -/

/-- The Clifford hypersurface `S^p(a) × S^(q+1)(b)`, with `a² + b² = 1` and `(q + 1) a² = p b²`, as
a profile curve: a half circle of radius `b`. -/
noncomputable def clifford {p q : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ^ 2 + b ^ 2 = 1)
    (hmin : (q + 1) * a ^ 2 = p * b ^ 2) : MinimalProfile ![p, q, 0] (b * Real.pi) where
  γ i s := ![a, b * Real.sin (s / b), -(b * Real.cos (s / b))] i
  T i s := ![0, Real.cos (s / b), Real.sin (s / b)] i
  ν i s := ![-b, a * Real.sin (s / b), -(a * Real.cos (s / b))] i
  L_pos := mul_pos hb Real.pi_pos
  γ_cont i := by
    fin_cases i
    · exact continuousOn_const
    · exact Continuous.continuousOn (f := fun s => b * Real.sin (s / b)) (by fun_prop)
    · exact Continuous.continuousOn (f := fun s => -(b * Real.cos (s / b))) (by fun_prop)
  T_cont i := by
    fin_cases i
    · exact continuousOn_const
    · exact Continuous.continuousOn (f := fun s => Real.cos (s / b)) (by fun_prop)
    · exact Continuous.continuousOn (f := fun s => Real.sin (s / b)) (by fun_prop)
  pos i hi s hs := by
    have h1 : 0 < s / b := div_pos hs.1 hb
    have h2 : s / b < Real.pi := by rw [div_lt_iff₀ hb, mul_comm]; exact hs.2
    have := Real.sin_pos_of_pos_of_lt_pi h1 h2
    fin_cases i
    · simpa using ha
    · simpa using mul_pos hb this
    · simp at hi
  frame s _ i j := by
    have h1 := Real.sin_sq_add_cos_sq (s / b)
    fin_cases i <;> fin_cases j <;> simp
    · linear_combination hab
    · ring
    · ring
    · ring
    · linear_combination Real.sin (s / b) ^ 2 * hab + h1
    · linear_combination -(Real.sin (s / b) * Real.cos (s / b)) * hab
    · ring
    · linear_combination -(Real.sin (s / b) * Real.cos (s / b)) * hab
    · linear_combination Real.cos (s / b) ^ 2 * hab + h1
  γ_deriv i s _ := by
    have h := (hasDerivAt_id s).div_const b
    fin_cases i
    · simpa using hasDerivAt_const s a
    · refine (h.sin.const_mul b).congr_deriv ?_
      simp
      field_simp
    · refine (h.cos.const_mul b).neg.congr_deriv ?_
      simp
      field_simp
  T_deriv i s hs := by
    have h := (hasDerivAt_id s).div_const b
    have h1 : 0 < s / b := div_pos hs.1 hb
    have h2 : s / b < Real.pi := by rw [div_lt_iff₀ hb, mul_comm]; exact hs.2
    have hsin := (Real.sin_pos_of_pos_of_lt_pi h1 h2).ne'
    -- the curvature of the half circle
    have hk : ∑ j, ((![p, q, 0] j : ℕ) : ℝ) *
        ![-b, a * Real.sin (s / b), -(a * Real.cos (s / b))] j /
          ![a, b * Real.sin (s / b), -(b * Real.cos (s / b))] j = -(a / b) := by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp
      push_cast
      linear_combination hmin
    rw [hk]
    fin_cases i
    · refine (hasDerivAt_const s (0 : ℝ)).congr_deriv ?_
      simp
      field_simp
      ring
    · refine h.cos.congr_deriv ?_
      simp
      field_simp
      linear_combination hab
    · refine h.sin.congr_deriv ?_
      simp
      field_simp
      linear_combination -Real.cos (s / b) * hab

/-- The hypotheses of `isLeast_dim_of_arc` hold for every Clifford hypersurface
`S^p × S^(q+1)`, `p, q ≥ 1`. -/
theorem isLeast_dim_clifford {p q : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ^ 2 + b ^ 2 = 1) (hmin : (q + 1) * a ^ 2 = p * b ^ 2) (hq : q ≠ 0) :
    IsLeast {lam : ℝ | 0 < lam ∧ ∃ l U dU,
      (clifford ha hb hab hmin).IsEigenfunction l lam U dU} (p + q + 1) := by
  have hd : ((dim ![p, q, 0] : ℕ) : ℝ) = p + q + 1 := by
    simp [dim, Fin.sum_univ_three]
    ring
  rw [← hd]
  refine isLeast_dim_of_arc _ ?_ ?_ (Or.inl ⟨2, by simp, changesSignOnce_of_odd (mul_pos hb
    Real.pi_pos) ((clifford ha hb hab hmin).γ_cont 2) (fun s _ => ?_) fun s hs h => ?_⟩)
  · simp [V, clifford, Fin.prod_univ_three, hq]
  · simp [V, clifford, Fin.prod_univ_three, hq, hb.ne']
  · simp [clifford, sub_div, hb.ne', Real.cos_pi_sub]
  · have h0 : Real.cos (s / b) = Real.cos (Real.pi / 2) := by
      simpa [clifford, hb.ne'] using h
    have h1 := Real.injOn_cos ⟨div_nonneg hs.1 hb.le, by rw [div_le_iff₀ hb, mul_comm]; exact hs.2⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ h0
    rw [div_eq_iff hb.ne'] at h1
    linarith

end MinimalProfile

end YauFirstEigenvalue.CohomogeneityOne
