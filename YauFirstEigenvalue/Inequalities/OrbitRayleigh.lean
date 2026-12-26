module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import YauFirstEigenvalue.Inequalities.CohomogeneityOne

/-!
# The Rayleigh quotient of a symmetric minimal hypersurface, on all test functions

`CohomogeneityOne` shows that the *separated* equations of an `O(k₀) × O(k₁) × O(k₂)`-invariant
minimal hypersurface `Σ` have no eigenvalue in `(0, n)`. That `Σ` separates into these equations
was not formalized. Here the bound is proved for the Rayleigh quotient of `Σ` itself:

  `n ∫_Σ u² ≤ ∫_Σ |∇u|²` for every test function `u` of mean zero, invariant or not.

No spherical harmonics, no nodal domains and no existence of minimizers are used.

**Set-up.** Away from the collapsed orbits `Σ` is `F × (0, L)` with metric
`ds² + ∑ γᵢ(s)² g_{Sᵢ}`, where `F` is a product of unit spheres of dimensions `mᵢ`. A test
function is a curve `u : [0, L] → H`, `H = L²(F)`, and
`∫_Σ |∇u|² = ∫ V (‖u'‖² + ∑ Dᵢ(u) / γᵢ²) ds`, with `Dᵢ` the Dirichlet energy on the `i`-th sphere.
`OrbitForm` records what is used about `F`. Its only analytic input is `poincare`: the first
eigenvalue of the unit sphere `S^m` is `m`.

**Proof.** Split `u = U + ∑ wᵢ` with `U` the orbit mean and `wᵢ` of mean zero on the `i`-th sphere.
* `wᵢ`: the Poincaré inequality on the orbit, plus the Picone inequality in `s` against the radius
  `γᵢ > 0`, for which `-(V γᵢ')' = (n - mᵢ/γᵢ²) V γᵢ`. This needs no assumption on the curve.
* `U`: if the comparison function `h` vanishes only at `c`, then `U - U(c)` vanishes where `h` does,
  and Picone against `h` gives `n ∫ V (U - U(c))² ≤ ∫ V U'²`. As `U` has mean zero, subtracting the
  constant `U(c)` only increases `∫ V U²`.

**Results.** `dim_mul_mass_le_energy_of_arc`, `isLeast_rayleigh_of_arc` for arcs;
`dim_mul_mass_le_energy_of_double`, `isLeast_rayleigh_of_double`, `isLeast_rayleigh_of_exchange` for
closed curves, including the hypertori `S^p × S^p × S¹` of Carlotto and Schulz for every `p ≥ 1`;
`dim_mul_noninvariant_le_energy`: on *every* profile curve, a test function with no invariant part
has Rayleigh quotient at least `n`, so an eigenvalue below `n` lives in the invariant sector;
`isLeast_rayleigh_of_evenGap`: on a closed curve with a mirror symmetry only the even invariant
sector is left to check. `RayleighCertificate` checks it from bounds on `V`.

Not formalized: the formula for the metric of `Σ` above, the Poincaré inequality on `S^m`, and the
existence of the curves.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped InnerProductSpace

namespace YauFirstEigenvalue.CohomogeneityOne

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Picone's inequality -/

section Picone

variable {L : ℝ} {V P h dh : ℝ → ℝ} {w dw : ℝ → H}

/-- The flux `V h' ‖w‖² / h` in Picone's identity. -/
noncomputable def flux (V h dh : ℝ → ℝ) (w : ℝ → H) (s : ℝ) : ℝ :=
  V s * dh s * (‖w s‖ ^ 2 / h s)

/-- Derivative of `flux` for a solution `h` with potential `P`. -/
noncomputable def dflux (V P h dh : ℝ → ℝ) (w dw : ℝ → H) (s : ℝ) : ℝ :=
  -(P s * V s * ‖w s‖ ^ 2) + V s * (dh s / h s) * (2 * ⟪w s, dw s⟫_ℝ)
    - V s * (dh s / h s) ^ 2 * ‖w s‖ ^ 2

theorem hasDerivAt_flux (hh : Solves L V P h dh) {s : ℝ} (hs : s ∈ Ioo 0 L) (h0 : h s ≠ 0)
    (hw : HasDerivAt w (dw s) s) : HasDerivAt (flux V h dh w) (dflux V P h dh w dw s) s := by
  refine ((hh.eqn s hs).mul (hw.norm_sq.div (hh.deriv s hs) h0)).congr_deriv ?_
  simp only [dflux, Pi.div_apply]
  field_simp
  ring

/-- **Picone's inequality**, from `V ‖w' - (h'/h) w‖² ≥ 0`. -/
theorem dflux_le {s : ℝ} (hV : 0 ≤ V s) :
    dflux V P h dh w dw s ≤ V s * ‖dw s‖ ^ 2 - P s * V s * ‖w s‖ ^ 2 := by
  have h1 := norm_sub_sq_real (dw s) ((dh s / h s) • w s)
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inner_smul_right, real_inner_comm] at h1
  have h2 := mul_nonneg hV (sq_nonneg ‖dw s - (dh s / h s) • w s‖)
  rw [h1] at h2
  unfold dflux
  linarith

/-- `‖w‖² / h → 0` at a common zero of `w` and `h` that is a simple zero of `h`. -/
theorem tendsto_sq_div {S : Set ℝ} {e h' : ℝ} {w' : H} (hw : HasDerivWithinAt w w' S e)
    (hh : HasDerivWithinAt h h' S e) (w0 : w e = 0) (h0 : h e = 0) (hne : h' ≠ 0) :
    Tendsto (fun s => ‖w s‖ ^ 2 / h s) (𝓝[S] e) (𝓝 0) := by
  have h1 : w =O[𝓝[S] e] fun s => s - e := by
    have h : (fun s => (s - e) • w') =O[𝓝[S] e] fun s => s - e := by
      simpa using (Asymptotics.isBigO_refl (fun s => s - e) (𝓝[S] e)).smul
        (Asymptotics.isBigO_const_const w' (one_ne_zero (α := ℝ)) (𝓝[S] e))
    simpa [w0] using (hasDerivWithinAt_iff_isLittleO.1 hw).isBigO.add h
  have h2 : (fun s => s - e) =O[𝓝[S] e] h := by
    have h3 : (fun s => h s - h' * (s - e)) =o[𝓝[S] e] fun s => h' * (s - e) := by
      refine Asymptotics.IsLittleO.trans_isBigO (g := fun s => s - e) ?_
        (Asymptotics.isBigO_self_const_mul hne _ _)
      simpa [h0, mul_comm] using hasDerivWithinAt_iff_isLittleO.1 hh
    have h4 := h3.right_isBigO_add
    simp only [sub_add_cancel] at h4
    exact (Asymptotics.isBigO_self_const_mul hne _ _).trans h4
  have h3 : (fun s => ‖w s‖) =O[𝓝[S] e] h := (h1.trans h2).norm_left
  have h4 : (fun s => ‖w s‖ ^ 2 / h s) =O[𝓝[S] e] h := by
    have := (h3.mul h3).mul (Asymptotics.isBigO_refl (fun s => (h s)⁻¹) (𝓝[S] e))
    refine this.congr (fun s => ?_) fun s => ?_
    · rw [sq, div_eq_mul_inv]
    · by_cases hs : h s = 0
      · simp [hs]
      · field_simp
  refine h4.trans_tendsto ?_
  have := hh.continuousWithinAt.tendsto
  rwa [h0] at this

/-- Continuity of the flux on a closed interval, where at each point either `h ≠ 0`, or `w` vanishes
and `h` has a simple zero. -/
theorem continuousOn_flux {S : Set ℝ} (hV : ContinuousOn V S) (hdh : ContinuousOn dh S)
    (hw : ∀ s ∈ S, HasDerivWithinAt w (dw s) S s) (hh : ∀ s ∈ S, HasDerivWithinAt h (dh s) S s)
    (hz : ∀ s ∈ S, h s = 0 → w s = 0 ∧ dh s ≠ 0) : ContinuousOn (flux V h dh w) S := by
  intro s hs
  refine ((hV s hs).mul (hdh s hs)).mul ?_
  by_cases h0 : h s = 0
  · obtain ⟨w0, hne⟩ := hz s hs h0
    have := tendsto_sq_div (hw s hs) (hh s hs) w0 h0 hne
    simpa [ContinuousWithinAt, w0] using this
  · exact ((hw s hs).continuousWithinAt.norm.pow 2).div (hh s hs).continuousWithinAt h0

/-- A solution is differentiable up to the ends. -/
theorem Solves.hasDerivWithinAt (hL : 0 < L) (hh : Solves L V P h dh) :
    ∀ s ∈ Icc 0 L, HasDerivWithinAt h (dh s) (Icc 0 L) s := by
  intro s hs
  have hd : ∀ x ∈ Ioo 0 L, _root_.deriv h x = dh x := fun x hx => (hh.deriv x hx).deriv
  have hdiff : DifferentiableOn ℝ h (Ioo 0 L) := fun x hx =>
    (hh.deriv x hx).differentiableAt.differentiableWithinAt
  rcases eq_or_lt_of_le hs.1 with rfl | h1
  · refine (hasDerivWithinAt_Ici_of_tendsto_deriv hdiff
      ((hh.cont 0 hs).mono Ioo_subset_Icc_self) (Ioo_mem_nhdsGT hL) ?_).mono Icc_subset_Ici_self
    refine Tendsto.congr' (f₁ := dh) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hL] with x hx using (hd x hx).symm
    · rw [← nhdsWithin_Ioo_eq_nhdsGT hL]
      exact (hh.cont_deriv 0 hs).mono Ioo_subset_Icc_self
  rcases eq_or_lt_of_le hs.2 with rfl | h2
  · refine (hasDerivWithinAt_Iic_of_tendsto_deriv hdiff
      ((hh.cont s hs).mono Ioo_subset_Icc_self) (Ioo_mem_nhdsLT hL) ?_).mono Icc_subset_Iic_self
    refine Tendsto.congr' (f₁ := dh) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsLT hL] with x hx using (hd x hx).symm
    · rw [← nhdsWithin_Ioo_eq_nhdsLT hL]
      exact (hh.cont_deriv s hs).mono Ioo_subset_Icc_self
  · exact (hh.deriv s ⟨h1, h2⟩).hasDerivWithinAt

/-! ### Simple zeros -/

/-- Where `h > 0` the flux `V h'` decreases strictly. -/
theorem Solves.strictAnti {a b : ℝ} (hV : ContinuousOn V (Icc 0 L))
    (hVpos : ∀ s ∈ Ioo 0 L, 0 < V s) (hh : Solves L V P h dh) (hP : ∀ s ∈ Ioo 0 L, 0 < P s)
    (ha : 0 ≤ a) (hb : b ≤ L) (pos : ∀ s ∈ Ioo a b, 0 < h s) :
    StrictAntiOn (fun s => V s * dh s) (Icc a b) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc a b)
    ((hV.mul hh.cont_deriv).mono (Icc_subset_Icc ha hb)) fun s hs => ?_
  rw [interior_Icc] at hs
  have hs' := Ioo_subset_Ioo ha hb hs
  rw [(hh.eqn s hs').deriv]
  exact neg_neg_of_pos (mul_pos (hP s hs') (mul_pos (hVpos s hs') (pos s hs)))

/-- `h` is strictly decreasing on an interval in which `V h' < 0`. -/
theorem Solves.anti_of_flux_neg {a b : ℝ} (hVpos : ∀ s ∈ Ioo 0 L, 0 < V s)
    (hh : Solves L V P h dh) (ha : 0 ≤ a) (hb : b ≤ L)
    (neg : ∀ s ∈ Ioo a b, V s * dh s < 0) : StrictAntiOn h (Icc a b) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc a b) (hh.cont.mono (Icc_subset_Icc ha hb))
    fun s hs => ?_
  rw [interior_Icc] at hs
  have hs' := Ioo_subset_Ioo ha hb hs
  rw [(hh.deriv s hs').deriv]
  exact (pos_iff_neg_of_mul_neg (neg s hs)).1 (hVpos s hs')

/-- A comparison function without flux at the ends that is positive before `c` and negative after
`c` has a simple zero at `c`, and no other zero in `[0, L]`. -/
theorem Solves.simple_crossing {c : ℝ} (hV : ContinuousOn V (Icc 0 L))
    (hVpos : ∀ s ∈ Ioo 0 L, 0 < V s) (hh : Solves L V P h dh) (hP : ∀ s ∈ Ioo 0 L, 0 < P s)
    (hc : c ∈ Ioo 0 L) (f0 : V 0 * dh 0 = 0) (fL : V L * dh L = 0)
    (left : ∀ s ∈ Ioo 0 c, 0 < h s) (right : ∀ s ∈ Ioo c L, h s < 0) :
    dh c ≠ 0 ∧ ∀ s ∈ Icc 0 L, h s = 0 → s = c := by
  have a1 := hh.strictAnti hV hVpos hP le_rfl hc.2.le left
  have a2 := hh.neg.strictAnti (a := c) hV hVpos hP hc.1.le le_rfl fun s hs => by
    simpa using right s hs
  have n1 : ∀ s ∈ Ioc 0 c, V s * dh s < 0 := fun s hs => by
    simpa [f0] using a1 (left_mem_Icc.2 hc.1.le) (Ioc_subset_Icc_self hs) hs.1
  have n2 : ∀ s ∈ Ico c L, V s * dh s < 0 := fun s hs => by
    simpa [fL] using a2 (Ico_subset_Icc_self hs) (right_mem_Icc.2 hc.2.le) hs.2
  have m1 := hh.anti_of_flux_neg hVpos le_rfl hc.2.le fun s hs => n1 s ⟨hs.1, hs.2.le⟩
  have m2 := hh.anti_of_flux_neg hVpos hc.1.le le_rfl fun s hs => n2 s ⟨hs.1.le, hs.2⟩
  have hc0 : h c = 0 := by
    refine le_antisymm ?_ ?_
    · have := nonneg_Icc (g := fun s => -h s) hc.2 (hh.cont.neg.mono (Icc_subset_Icc_left hc.1.le))
        (fun s hs => by simpa using right s hs) c (left_mem_Icc.2 hc.2.le)
      simpa using this
    · exact nonneg_Icc hc.1 (hh.cont.mono (Icc_subset_Icc_right hc.2.le)) left c
        (right_mem_Icc.2 hc.1.le)
  refine ⟨fun h0 => by simpa [h0] using n1 c ⟨hc.1, le_rfl⟩, fun s hs h0 => ?_⟩
  rcases lt_trichotomy s c with h | h | h
  · have := m1 ⟨hs.1, h.le⟩ (right_mem_Icc.2 hc.1.le) h
    linarith
  · exact h
  · have := m2 (left_mem_Icc.2 hc.2.le) ⟨h.le, hs.2⟩ h
    linarith

/-- The same for `ChangesSignOnce`, whatever the sign on the left. -/
theorem Solves.exists_simple_crossing (hV : ContinuousOn V (Icc 0 L))
    (hVpos : ∀ s ∈ Ioo 0 L, 0 < V s) (hh : Solves L V P h dh) (hP : ∀ s ∈ Ioo 0 L, 0 < P s)
    (f0 : V 0 * dh 0 = 0) (fL : V L * dh L = 0) (hcross : ChangesSignOnce L h) :
    ∃ c ∈ Ioo 0 L, dh c ≠ 0 ∧ ∀ s ∈ Icc 0 L, h s = 0 → s = c := by
  obtain ⟨c, hc, hcr⟩ := hcross
  obtain ⟨t, ht⟩ := nonempty_Ioo.2 hc.2
  refine ⟨c, hc, ?_⟩
  obtain ⟨s₀, hs₀⟩ := nonempty_Ioo.2 hc.1
  rcases lt_or_ge (h t) 0 with h1 | h1
  · have left : ∀ s ∈ Ioo 0 c, 0 < h s := fun s hs => by nlinarith [hcr s hs t ht]
    exact hh.simple_crossing hV hVpos hP hc f0 fL left fun s hs => by
      nlinarith [hcr s₀ hs₀ s hs, left s₀ hs₀]
  · have left : ∀ s ∈ Ioo 0 c, 0 < -h s := fun s hs => by nlinarith [hcr s hs t ht]
    have := hh.neg.simple_crossing hV hVpos hP hc (by simp [f0]) (by simp [fL]) left fun s hs => by
      nlinarith [hcr s₀ hs₀ s hs, left s₀ hs₀]
    simpa using this

/-- A positive solution that vanishes at an end does so to first order. -/
theorem Solves.simple_ends (hL : 0 < L) (hV : ContinuousOn V (Icc 0 L))
    (hVpos : ∀ s ∈ Ioo 0 L, 0 < V s) (hh : Solves L V P h dh) (hP : ∀ s ∈ Ioo 0 L, 0 < P s)
    (pos : ∀ s ∈ Ioo 0 L, 0 < h s) (h0 : h 0 = 0) (h1 : h L = 0) : dh 0 ≠ 0 ∧ dh L ≠ 0 := by
  have a1 := hh.strictAnti hV hVpos hP le_rfl le_rfl pos
  obtain ⟨t, ht⟩ := nonempty_Ioo.2 hL
  constructor
  · intro hd
    have := hh.anti_of_flux_neg hVpos le_rfl le_rfl fun s hs => by
      simpa [hd] using a1 (left_mem_Icc.2 hL.le) (Ioo_subset_Icc_self hs) hs.1
    have := this (left_mem_Icc.2 hL.le) (Ioo_subset_Icc_self ht) ht.1
    linarith [pos t ht]
  · intro hd
    have := hh.neg.anti_of_flux_neg hVpos le_rfl le_rfl fun s hs => by
      simpa [hd] using a1 (Ioo_subset_Icc_self hs) (right_mem_Icc.2 hL.le) hs.2
    have := this (Ioo_subset_Icc_self ht) (right_mem_Icc.2 hL.le) ht.2
    simp only [h1] at this
    linarith [pos t ht]

/-- Integration: a flux that vanishes at both ends and whose derivative is at most `φ` off one
point `c`. -/
theorem integral_nonneg_of_flux {c : ℝ} {F F' φ : ℝ → ℝ} (hc : c ∈ Ioo 0 L)
    (hF : ContinuousOn F (Icc 0 L)) (F0 : F 0 = 0) (FL : F L = 0)
    (hd : ∀ s ∈ Ioo 0 L, s ≠ c → HasDerivAt F (F' s) s ∧ F' s ≤ φ s)
    (hφ : IntervalIntegrable φ volume 0 L) : 0 ≤ ∫ s in 0..L, φ s := by
  have hL := hc.1.trans hc.2
  have i1 : IntervalIntegrable φ volume 0 c := hφ.mono_set (by
    rw [uIcc_of_le hc.1.le, uIcc_of_le hL.le]; exact Icc_subset_Icc_right hc.2.le)
  have i2 : IntervalIntegrable φ volume c L := hφ.mono_set (by
    rw [uIcc_of_le hc.2.le, uIcc_of_le hL.le]; exact Icc_subset_Icc_left hc.1.le)
  have h1 := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hc.1.le
    (hF.mono (Icc_subset_Icc_right hc.2.le))
    (fun s hs => (hd s ⟨hs.1, hs.2.trans hc.2⟩ hs.2.ne).1.hasDerivWithinAt)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hc.1.le).1 i1)
    (fun s hs => (hd s ⟨hs.1, hs.2.trans hc.2⟩ hs.2.ne).2)
  have h2 := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hc.2.le
    (hF.mono (Icc_subset_Icc_left hc.1.le))
    (fun s hs => (hd s ⟨hc.1.trans hs.1, hs.2⟩ hs.1.ne').1.hasDerivWithinAt)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hc.2.le).1 i2)
    (fun s hs => (hd s ⟨hc.1.trans hs.1, hs.2⟩ hs.1.ne').2)
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  linarith

end Picone

/-! ### Functions on the orbits -/

/-- What is used about the orbits `F = S^(m₀) × S^(m₁) × S^(m₂)`, with `H = L²(F)` for the
normalized measure: the splitting of a function into its mean and parts `P i` of mean zero on the
`i`-th sphere, and the Dirichlet energies `D i` along the unit spheres, on a domain `dom`. A factor
with `m i = 0` is a signed coordinate and contributes nothing. -/
structure OrbitForm (m : Fin 3 → ℕ) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] where
  /-- the constant function -/
  one : H
  norm_one : ‖one‖ = 1
  /-- the part of mean zero on the `i`-th sphere -/
  P : Fin 3 → H →L[ℝ] H
  P_zero : ∀ i, m i = 0 → P i = 0
  split : ∀ x, ‖x‖ ^ 2 = ⟪one, x⟫_ℝ ^ 2 + ∑ i, ‖P i x‖ ^ 2
  /-- functions of finite Dirichlet energy -/
  dom : Set H
  /-- the Dirichlet energy along the `i`-th unit sphere -/
  D : Fin 3 → H → ℝ
  one_dom : ∀ a : ℝ, a • one ∈ dom
  D_one : ∀ i, ∀ a : ℝ, D i (a • one) = 0
  /-- the first eigenvalue of the unit sphere of dimension `m i` is `m i` -/
  poincare : ∀ i, ∀ x ∈ dom, m i * ‖P i x‖ ^ 2 ≤ D i x

/-- The fields are consistent: functions that are constant on the orbits, `H = ℝ`. -/
noncomputable def OrbitForm.trivial (m : Fin 3 → ℕ) : OrbitForm m ℝ where
  one := 1
  norm_one := by simp
  P := 0
  P_zero _ _ := rfl
  split x := by simp
  dom := univ
  D _ _ := 0
  one_dom _ := mem_univ _
  D_one _ _ := rfl
  poincare i x _ := by simp

/-- The orbit splitting for two factors is not an assumption: let `K ⊂ L²(F)` be the closed subspace
of the functions that do not depend on the first sphere. Then `P 0 = 1 - proj K` and
`P 1 = proj K - mean` satisfy `split`. Only the Poincaré inequalities are left as input. -/
noncomputable def OrbitForm.ofSubspace {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0) (K : Submodule ℝ H)
    [K.HasOrthogonalProjection] (one : H) (norm_one : ‖one‖ = 1) (hK : one ∈ K) (dom : Set H)
    (D₀ D₁ : H → ℝ) (one_dom : ∀ a : ℝ, a • one ∈ dom) (h₀ : ∀ a : ℝ, D₀ (a • one) = 0)
    (h₁ : ∀ a : ℝ, D₁ (a • one) = 0)
    (poincare₀ : ∀ x ∈ dom, p * ‖x - K.starProjection x‖ ^ 2 ≤ D₀ x)
    (poincare₁ : ∀ x ∈ dom, q * ‖K.starProjection x - ⟪one, x⟫_ℝ • one‖ ^ 2 ≤ D₁ x) :
    OrbitForm ![p, q, 0] H where
  one := one
  norm_one := norm_one
  P := ![ContinuousLinearMap.id ℝ H - K.starProjection,
    K.starProjection - (innerSL ℝ one).smulRight one, 0]
  P_zero i hi := by fin_cases i <;> simp_all
  split x := by
    have h1 : ‖x‖ ^ 2 = ‖K.starProjection x‖ ^ 2 + ‖x - K.starProjection x‖ ^ 2 := by
      have h0 : ⟪K.starProjection x, x - K.starProjection x⟫_ℝ = 0 :=
        K.inner_right_of_mem_orthogonal (K.starProjection_apply_mem x)
          (K.sub_starProjection_mem_orthogonal x)
      have := norm_add_sq_real (K.starProjection x) (x - K.starProjection x)
      rwa [add_sub_cancel, h0, mul_zero, add_zero] at this
    have h2 : ⟪one, K.starProjection x⟫_ℝ = ⟪one, x⟫_ℝ := by
      have := K.inner_right_of_mem_orthogonal hK (K.sub_starProjection_mem_orthogonal x)
      rw [inner_sub_right] at this
      linarith
    have h3 := norm_sub_sq_real (K.starProjection x) (⟪one, x⟫_ℝ • one)
    rw [inner_smul_right, real_inner_comm one (K.starProjection x), h2, norm_smul, norm_one,
      mul_one, Real.norm_eq_abs, sq_abs] at h3
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      _root_.sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, _root_.zero_apply, norm_zero]
    linarith
  dom := dom
  D := ![D₀, D₁, 0]
  one_dom := one_dom
  D_one i a := by fin_cases i <;> simp [h₀, h₁]
  poincare i x hx := by
    fin_cases i
    · simpa using poincare₀ x hx
    · simpa using poincare₁ x hx
    · simp

namespace MinimalProfile

variable {L : ℝ} {m : Fin 3 → ℕ} (C : MinimalProfile m L) (O : OrbitForm m H)

/-- `|∇u|²`, integrated over the orbit at `s`. -/
noncomputable def energyDensity (u du : ℝ → H) (s : ℝ) : ℝ :=
  C.V s * (‖du s‖ ^ 2 + ∑ i, O.D i (u s) / C.γ i s ^ 2)

/-- `∫ |∇u|²`. -/
noncomputable def energy (u du : ℝ → H) : ℝ := ∫ s in 0..L, C.energyDensity O u du s

/-- `∫ u²`. -/
noncomputable def mass (u : ℝ → H) : ℝ := ∫ s in 0..L, C.V s * ‖u s‖ ^ 2

/-- `∫ u`. -/
noncomputable def mean (u : ℝ → H) : ℝ := ∫ s in 0..L, C.V s * ⟪O.one, u s⟫_ℝ

/-- A `C¹` test function of finite energy on the hypersurface. By `collapse` it is well defined
where an orbit collapses: it does not depend on the point of a sphere of radius zero. -/
structure IsTest (u du : ℝ → H) : Prop where
  deriv : ∀ s ∈ Icc 0 L, HasDerivWithinAt u (du s) (Icc 0 L) s
  dom : ∀ s ∈ Ioo 0 L, u s ∈ O.dom
  collapse : ∀ i, m i ≠ 0 → ∀ s ∈ Icc 0 L, C.γ i s = 0 → O.P i (u s) = 0
  finite : IntervalIntegrable (C.energyDensity O u du) volume 0 L

variable {C O} {u du v dv : ℝ → H}

theorem IsTest.cont (hu : C.IsTest O u du) : ContinuousOn u (Icc 0 L) :=
  fun s hs => (hu.deriv s hs).continuousWithinAt

theorem IsTest.hasDerivAt (hu : C.IsTest O u du) {s : ℝ} (hs : s ∈ Ioo 0 L) :
    HasDerivAt u (du s) s :=
  (hu.deriv s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)

variable (C O) in
/-- Total Picone flux of the parts `P i u` against the radii. -/
noncomputable def radialFlux (u : ℝ → H) (s : ℝ) : ℝ :=
  ∑ i, flux C.V (C.γ i) (C.T i) (fun t => O.P i (u t)) s

variable (C O) in
/-- Derivative of `radialFlux`. -/
noncomputable def radialFlux' (u du : ℝ → H) (s : ℝ) : ℝ :=
  ∑ i, dflux C.V (fun s => dim m - m i / C.γ i s ^ 2) (C.γ i) (C.T i)
    (fun t => O.P i (u t)) (fun t => O.P i (du t)) s

theorem V_eq_mul {i : Fin 3} (hi : m i ≠ 0) (s : ℝ) :
    C.V s = C.γ i s * ∏ j, C.γ j s ^ (m j - if j = i then 1 else 0) := by
  have h : C.γ i s = ∏ j, C.γ j s ^ (if j = i then 1 else 0) := by simp [pow_ite]
  nth_rewrite 1 [h]
  rw [← Finset.prod_mul_distrib, V]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← pow_add]
  congr 1
  split_ifs with hj
  · subst hj; omega
  · omega

/-- The radial flux is continuous up to the ends, also where orbits collapse. -/
theorem IsTest.radialFlux_cont (hu : C.IsTest O u du) :
    ContinuousOn (C.radialFlux O u) (Icc 0 L) := by
  refine continuousOn_finsetSum _ fun i _ => ?_
  by_cases hi : m i = 0
  · have e : flux C.V (C.γ i) (C.T i) (fun t => O.P i (u t)) = fun _ => 0 := by
      ext t; simp [flux, O.P_zero i hi]
    simpa [e] using continuousOn_const
  have hc : ContinuousOn (fun s => (∏ j, C.γ j s ^ (m j - if j = i then 1 else 0)) * C.T i s *
      ‖O.P i (u s)‖ ^ 2) (Icc 0 L) :=
    ((continuousOn_finsetProd _ fun j _ => (C.γ_cont j).pow _).mul (C.T_cont i)).mul
      (((O.P i).continuous.comp_continuousOn hu.cont).norm.pow 2)
  refine hc.congr fun s hs => ?_
  simp only [flux]
  by_cases h0 : C.γ i s = 0
  · simp [hu.collapse i hi s hs h0]
  · rw [V_eq_mul (C := C) hi]
    field_simp

/-- **Non-invariant parts.** On every profile curve, the flux against the radii shows that the
non-invariant part of the energy density dominates `n` times that of the mass, up to a
divergence. -/
theorem IsTest.radialFlux_deriv (hu : C.IsTest O u du) {s : ℝ} (hs : s ∈ Ioo 0 L) :
    HasDerivAt (C.radialFlux O u) (C.radialFlux' O u du s) s ∧
      C.radialFlux' O u du s ≤ C.V s * (∑ i, ‖O.P i (du s)‖ ^ 2 + ∑ i, O.D i (u s) / C.γ i s ^ 2)
        - dim m * (C.V s * ∑ i, ‖O.P i (u s)‖ ^ 2) := by
  have hV := (C.V_pos s hs).le
  have key : ∀ i, HasDerivAt (flux C.V (C.γ i) (C.T i) (fun t => O.P i (u t)))
      (dflux C.V (fun s => dim m - m i / C.γ i s ^ 2) (C.γ i) (C.T i) (fun t => O.P i (u t))
        (fun t => O.P i (du t)) s) s ∧
      dflux C.V (fun s => dim m - m i / C.γ i s ^ 2) (C.γ i) (C.T i) (fun t => O.P i (u t))
        (fun t => O.P i (du t)) s ≤ C.V s * (‖O.P i (du s)‖ ^ 2 + O.D i (u s) / C.γ i s ^ 2)
          - dim m * (C.V s * ‖O.P i (u s)‖ ^ 2) := by
    intro i
    have hD := O.poincare i (u s) (hu.dom s hs)
    by_cases hi : m i = 0
    · have hD0 : 0 ≤ O.D i (u s) := by simpa [hi] using hD
      have e1 : flux C.V (C.γ i) (C.T i) (fun t => O.P i (u t)) = fun _ => 0 := by
        ext t; simp [flux, O.P_zero i hi]
      have e2 : dflux C.V (fun s => dim m - m i / C.γ i s ^ 2) (C.γ i) (C.T i)
          (fun t => O.P i (u t)) (fun t => O.P i (du t)) s = 0 := by
        simp [dflux, O.P_zero i hi]
      rw [e1, e2]
      refine ⟨hasDerivAt_const _ _, ?_⟩
      simp only [O.P_zero i hi, _root_.zero_apply, norm_zero]
      have : 0 ≤ C.V s * (O.D i (u s) / C.γ i s ^ 2) := by positivity
      simpa using this
    · refine ⟨hasDerivAt_flux (C.coord_solves i) hs (C.pos i hi s hs).ne'
        ((O.P i).hasFDerivAt.comp_hasDerivAt s (hu.hasDerivAt hs)), (dflux_le hV).trans ?_⟩
      have h1 : m i / C.γ i s ^ 2 * ‖O.P i (u s)‖ ^ 2 ≤ O.D i (u s) / C.γ i s ^ 2 := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hD (sq_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_left h1 hV]
  refine ⟨?_, (Finset.sum_le_sum fun i _ => (key i).2).trans (le_of_eq ?_)⟩
  · have := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (key i).1
    exact this
  · simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]

theorem IsTest.mass_int (hu : C.IsTest O u du) :
    IntervalIntegrable (fun s => C.V s * ‖u s‖ ^ 2) volume 0 L :=
  ContinuousOn.intervalIntegrable_of_Icc C.L_pos.le (C.V_cont.mul (hu.cont.norm.pow 2))

theorem IsTest.amp_cont (hu : C.IsTest O u du) :
    ContinuousOn (fun s => ⟪O.one, u s⟫_ℝ) (Icc 0 L) :=
  ContinuousOn.inner (𝕜 := ℝ) continuousOn_const hu.cont

theorem IsTest.amp_deriv (hu : C.IsTest O u du) (a : ℝ) : ∀ s ∈ Icc 0 L,
    HasDerivWithinAt (fun s => ⟪O.one, u s⟫_ℝ - a) ⟪O.one, du s⟫_ℝ (Icc 0 L) s := fun s hs => by
  simpa using ((hasDerivWithinAt_const s _ O.one).inner ℝ (hu.deriv s hs)).sub_const a

theorem dim_pos (m : Fin 3 → ℕ) : (0 : ℝ) < dim m := by unfold dim; positivity

/-- The radial flux vanishes at an end where `V = 0`, or which is met orthogonally. -/
theorem radialFlux_eq_zero {e : ℝ} (h : C.V e = 0 ∨ ∀ i, m i ≠ 0 → C.T i e = 0) (u : ℝ → H) :
    C.radialFlux O u e = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases h with h | h
  · simp [flux, h]
  · by_cases hi : m i = 0
    · simp [flux, O.P_zero i hi]
    · simp [flux, h i hi]

/-- **Non-invariant test functions**, on *any* profile curve, embedded or not: if the orbit means
of `u` vanish, then `n ∫ u² ≤ ∫ |∇u|²`. An eigenvalue below `n` lives in the invariant sector. -/
theorem dim_mul_noninvariant_le_energy (hu : C.IsTest O u du)
    (h0 : C.V 0 = 0 ∨ ∀ i, m i ≠ 0 → C.T i 0 = 0) (hL : C.V L = 0 ∨ ∀ i, m i ≠ 0 → C.T i L = 0)
    (hinv : ∀ s ∈ Icc 0 L, ⟪O.one, u s⟫_ℝ = 0) : dim m * C.mass u ≤ C.energy O u du := by
  obtain ⟨c, hc⟩ := nonempty_Ioo.2 C.L_pos
  have hint := hu.finite.sub (hu.mass_int.const_mul (dim m : ℝ))
  have h := integral_nonneg_of_flux hc hu.radialFlux_cont (radialFlux_eq_zero h0 u)
    (radialFlux_eq_zero hL u) (F' := C.radialFlux' O u du) (φ := fun s => C.energyDensity O u du s
      - dim m * (C.V s * ‖u s‖ ^ 2)) (fun s hs _ => ?_) hint
  · rw [intervalIntegral.integral_sub hu.finite (hu.mass_int.const_mul _),
      intervalIntegral.integral_const_mul] at h
    exact sub_nonneg.1 h
  · obtain ⟨h1, h2⟩ := hu.radialFlux_deriv hs
    refine ⟨h1, h2.trans ?_⟩
    have hV := (C.V_pos s hs).le
    have e1 := O.split (u s)
    rw [hinv s (Ioo_subset_Icc_self hs)] at e1
    have e2 := O.split (du s)
    rw [energyDensity, e1, e2]
    nlinarith [mul_nonneg hV (sq_nonneg ⟪O.one, du s⟫_ℝ)]

/-- **Lower bound for all test functions of mean zero.** `h` is a comparison function without flux
at the ends that changes sign once. -/
theorem dim_mul_mass_le_energy {P h dh : ℝ → ℝ} (hu : C.IsTest O u du)
    (h0 : C.V 0 = 0 ∨ ∀ i, m i ≠ 0 → C.T i 0 = 0) (hL : C.V L = 0 ∨ ∀ i, m i ≠ 0 → C.T i L = 0)
    (hh : Solves L C.V P h dh) (hP : ∀ s ∈ Ioo 0 L, dim m ≤ P s) (f0 : C.V 0 * dh 0 = 0)
    (fL : C.V L * dh L = 0) (hcross : ChangesSignOnce L h) (hmean : C.mean O u = 0) :
    dim m * C.mass u ≤ C.energy O u du := by
  obtain ⟨c, hc, hdc, hz⟩ := hh.exists_simple_crossing C.V_cont C.V_pos
    (fun s hs => (dim_pos m).trans_le (hP s hs)) f0 fL hcross
  set a := ⟪O.one, u c⟫_ℝ with ha
  set W : ℝ → ℝ := fun s => ⟪O.one, u s⟫_ℝ - a with hW
  have hWd := hu.amp_deriv a
  have hWc : ContinuousOn W (Icc 0 L) := fun s hs => (hWd s hs).continuousWithinAt
  have hmint : IntervalIntegrable (fun s => C.V s * ⟪O.one, u s⟫_ℝ) volume 0 L :=
    ContinuousOn.intervalIntegrable_of_Icc C.L_pos.le (C.V_cont.mul hu.amp_cont)
  have hVint : IntervalIntegrable C.V volume 0 L :=
    ContinuousOn.intervalIntegrable_of_Icc C.L_pos.le C.V_cont
  have hrest : IntervalIntegrable (fun s => 2 * a * (C.V s * ⟪O.one, u s⟫_ℝ) - a ^ 2 * C.V s)
      volume 0 L := (hmint.const_mul _).sub (hVint.const_mul _)
  have hFc := hu.radialFlux_cont.add (continuousOn_flux C.V_cont hh.cont_deriv hWd
    (hh.hasDerivWithinAt C.L_pos) fun s hs h1 => by
      rw [hz s hs h1]; exact ⟨sub_self _, hdc⟩)
  have hφ := (hu.finite.sub (hu.mass_int.const_mul (dim m : ℝ))).add (hrest.const_mul (dim m : ℝ))
  have key := integral_nonneg_of_flux hc hFc
    (by simp [radialFlux_eq_zero h0, flux, f0]) (by simp [radialFlux_eq_zero hL, flux, fL])
    (F' := fun s => C.radialFlux' O u du s
      + dflux C.V P h dh W (fun s => ⟪O.one, du s⟫_ℝ) s)
    (φ := fun s => (C.energyDensity O u du s - dim m * (C.V s * ‖u s‖ ^ 2))
      + dim m * (2 * a * (C.V s * ⟪O.one, u s⟫_ℝ) - a ^ 2 * C.V s)) (fun s hs hsc => ?_) hφ
  · rw [intervalIntegral.integral_add (hu.finite.sub (hu.mass_int.const_mul _))
      (hrest.const_mul _), intervalIntegral.integral_sub hu.finite (hu.mass_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hmint.const_mul _) (hVint.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at key
    have hm : ∫ s in 0..L, C.V s * ⟪O.one, u s⟫_ℝ = 0 := hmean
    have hv : 0 ≤ ∫ s in 0..L, C.V s := intervalIntegral.integral_nonneg C.L_pos.le
      (nonneg_Icc C.L_pos C.V_cont C.V_pos)
    rw [hm] at key
    have := mul_nonneg (dim_pos m).le (mul_nonneg (sq_nonneg a) hv)
    unfold energy mass
    linarith
  · have hsI := Ioo_subset_Icc_self hs
    obtain ⟨h1, h2⟩ := hu.radialFlux_deriv hs
    have hne : h s ≠ 0 := fun h1 => hsc (hz s hsI h1)
    have hV := (C.V_pos s hs).le
    refine ⟨h1.add (hasDerivAt_flux hh hs hne
      ((hWd s hsI).hasDerivAt (Icc_mem_nhds hs.1 hs.2))), ?_⟩
    have h3 := dflux_le (P := P) (h := h) (dh := dh) (w := W) (dw := fun s => ⟪O.one, du s⟫_ℝ) hV
    simp only [Real.norm_eq_abs, sq_abs] at h3
    have h4 := mul_nonneg (sub_nonneg.2 (hP s hs)) (mul_nonneg hV (sq_nonneg (W s)))
    have e1 := O.split (u s)
    have e2 := O.split (du s)
    rw [energyDensity, e1, e2]
    simp only [hW] at h3 h4 ⊢
    nlinarith

/-- **Lower bound for arcs**, with the comparison functions of `CohomogeneityOne`. -/
theorem dim_mul_mass_le_energy_of_arc (hu : C.IsTest O u du) (h0 : C.V 0 = 0) (hL : C.V L = 0)
    (hcross : C.OneCrossing) (hmean : C.mean O u = 0) :
    dim m * C.mass u ≤ C.energy O u du := by
  rcases hcross with ⟨i, hi, hc⟩ | ⟨i, j, hi, hj, hc⟩
  · exact dim_mul_mass_le_energy hu (Or.inl h0) (Or.inl hL) (C.coord_solves i)
      (fun s _ => by simp [hi]) (by simp [h0]) (by simp [hL]) hc hmean
  · exact dim_mul_mass_le_energy hu (Or.inl h0) (Or.inl hL) (C.cone_solves hi hj)
      (dim_le_cone_potential hi hj) (by simp [h0]) (by simp [hL]) hc hmean

/-! ### The coordinate attains the bound -/

/-- An invariant coordinate `γ k` (`m k = 0`) is a test function. -/
theorem coord_isTest (C : MinimalProfile m L) (O : OrbitForm m H) (k : Fin 3) :
    C.IsTest O (fun s => C.γ k s • O.one) (fun s => C.T k s • O.one) where
  deriv s hs := ((C.coord_solves k).hasDerivWithinAt C.L_pos s hs).smul_const _
  dom s _ := O.one_dom _
  collapse i _ s _ _ := by
    have h := O.split O.one
    rw [real_inner_self_eq_norm_sq, O.norm_one] at h
    have h1 : ∑ i, ‖O.P i O.one‖ ^ 2 = 0 := by linarith
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h1 i (Finset.mem_univ i)
    simp [norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)]
  finite := by
    refine ContinuousOn.intervalIntegrable_of_Icc C.L_pos.le
      ((C.V_cont.mul ((C.T_cont k).norm.pow 2)).congr fun s _ => ?_)
    simp [energyDensity, O.D_one, norm_smul, O.norm_one]

/-- `∫ |∇x|² = n ∫ x²` for an invariant coordinate without flux at the ends. -/
theorem coord_energy (C : MinimalProfile m L) (O : OrbitForm m H) {k : Fin 3} (hk : m k = 0)
    (f0 : C.V 0 * C.T k 0 * C.γ k 0 = 0) (fL : C.V L * C.T k L * C.γ k L = 0) :
    C.energy O (fun s => C.γ k s • O.one) (fun s => C.T k s • O.one)
      = dim m * C.mass (fun s => C.γ k s • O.one) := by
  have hcs := C.coord_solves k
  have i1 : IntervalIntegrable (fun s => C.V s * C.T k s ^ 2) volume 0 L :=
    ContinuousOn.intervalIntegrable_of_Icc C.L_pos.le (C.V_cont.mul ((C.T_cont k).pow 2))
  have i2 : IntervalIntegrable (fun s => dim m * (C.V s * C.γ k s ^ 2)) volume 0 L :=
    (ContinuousOn.intervalIntegrable_of_Icc C.L_pos.le
      (C.V_cont.mul ((C.γ_cont k).pow 2))).const_mul _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le C.L_pos.le
    (f := fun s => C.V s * C.T k s * C.γ k s)
    (f' := fun s => C.V s * C.T k s ^ 2 - dim m * (C.V s * C.γ k s ^ 2))
    ((C.V_cont.mul (C.T_cont k)).mul (C.γ_cont k))
    (fun s hs => ((hcs.eqn s hs).mul (hcs.deriv s hs)).congr_deriv (by simp [hk]; ring))
    (i1.sub i2)
  rw [f0, fL, intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul] at h
  simp only [energy, mass, energyDensity, O.D_one, zero_div, Finset.sum_const_zero, add_zero,
    norm_smul, O.norm_one, mul_one, Real.norm_eq_abs, sq_abs]
  linarith

theorem coord_mass_pos (C : MinimalProfile m L) (O : OrbitForm m H) {k : Fin 3}
    (hne : ∃ s ∈ Ioo 0 L, C.γ k s ≠ 0) : 0 < C.mass (fun s => C.γ k s • O.one) := by
  obtain ⟨s, hs, h⟩ := hne
  refine intervalIntegral.integral_pos C.L_pos (C.V_cont.mul
    (((C.γ_cont k).smul continuousOn_const).norm.pow 2)) (fun t ht => ?_)
    ⟨s, Ioo_subset_Icc_self hs, ?_⟩
  · exact mul_nonneg (nonneg_Icc C.L_pos C.V_cont C.V_pos t (Ioc_subset_Icc_self ht)) (sq_nonneg _)
  · have := C.V_pos s hs
    rw [norm_smul, O.norm_one, mul_one]
    have := norm_pos_iff.2 h
    positivity

/-- **`λ₁ = n` for arcs, as a minimum of the Rayleigh quotient over all test functions of mean
zero.** The height `γ k` changes sign once and `V = 0` at both ends. -/
theorem isLeast_rayleigh_of_arc (C : MinimalProfile m L) (O : OrbitForm m H) {k : Fin 3}
    (hk : m k = 0) (h0 : C.V 0 = 0) (hL : C.V L = 0) (hcross : ChangesSignOnce L (C.γ k)) :
    IsLeast {R : ℝ | ∃ u du, C.IsTest O u du ∧ C.mean O u = 0 ∧ 0 < C.mass u ∧
      R = C.energy O u du / C.mass u} (dim m) := by
  constructor
  · have hne : ∃ s ∈ Ioo 0 L, C.γ k s ≠ 0 := by
      obtain ⟨c, hc, h⟩ := hcross
      obtain ⟨s, hs⟩ := nonempty_Ioo.2 hc.1
      obtain ⟨t, ht⟩ := nonempty_Ioo.2 hc.2
      exact ⟨s, ⟨hs.1, hs.2.trans hc.2⟩, left_ne_zero_of_mul (h s hs t ht).ne⟩
    have hpos := C.coord_mass_pos O hne
    refine ⟨_, _, C.coord_isTest O k, ?_, hpos, ?_⟩
    · have hcs := C.coord_solves k
      have i2 : IntervalIntegrable (fun s => -(dim m * (C.V s * C.γ k s))) volume 0 L :=
        ((ContinuousOn.intervalIntegrable_of_Icc C.L_pos.le
          (C.V_cont.mul (C.γ_cont k))).const_mul _).neg
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le C.L_pos.le
        (C.V_cont.mul (C.T_cont k))
        (fun s hs => (hcs.eqn s hs).congr_deriv (f' := _)
          (show _ = -(dim m * (C.V s * C.γ k s)) by simp [hk])) i2
      simp only [Pi.mul_apply, h0, hL, zero_mul, sub_self, intervalIntegral.integral_neg,
        intervalIntegral.integral_const_mul, neg_eq_zero, mul_eq_zero, (dim_pos m).ne',
        false_or] at h
      simpa [mean, inner_smul_right, O.norm_one] using h
    · rw [C.coord_energy O hk (by simp [h0]) (by simp [hL]), mul_div_cancel_right₀ _ hpos.ne']
  · rintro R ⟨u, du, hu, hmean, hpos, rfl⟩
    exact (le_div_iff₀ hpos).2
      (dim_mul_mass_le_energy_of_arc hu h0 hL (Or.inl ⟨k, hk, hcross⟩) hmean)

/-! ### Closed curves with a mirror symmetry -/

/-- **Lower bound for closed curves.** `C` is one half of the profile curve, `u` and `v` are the
restrictions of a test function to the two halves, both in the parameter of `C`. The odd part of the
orbit mean vanishes on the mirror and is compared with the height, the even part with the cone. -/
theorem dim_mul_mass_le_energy_of_double {k i j : Fin 3} (hC : C.IsHalfCurve k) (hi : m i ≠ 0)
    (hj : m j ≠ 0) (hcross : ChangesSignOnce L (C.cone i j)) (hu : C.IsTest O u du)
    (hv : C.IsTest O v dv) (h0 : u 0 = v 0) (hL : u L = v L)
    (hmean : C.mean O u + C.mean O v = 0) :
    dim m * (C.mass u + C.mass v) ≤ C.energy O u du + C.energy O v dv := by
  have hne : ∀ q, m q ≠ 0 → q ≠ k := fun q hq e => hq (e ▸ hC.coord)
  have t0 : ∀ q, m q ≠ 0 → C.T q 0 = 0 := fun q hq => hC.orth_left q (hne q hq)
  have tL : ∀ q, m q ≠ 0 → C.T q L = 0 := fun q hq => hC.orth_right q (hne q hq)
  have hh := C.cone_solves hi hj
  have hP := C.dim_le_cone_potential hi hj
  obtain ⟨c, hc, hdc, hz⟩ := hh.exists_simple_crossing C.V_cont C.V_pos
    (fun s hs => (dim_pos m).trans_le (hP s hs)) (by simp [t0 i hi, t0 j hj])
    (by simp [tL i hi, tL j hj]) hcross
  have hk := C.coord_solves k
  obtain ⟨z0, zL⟩ := hk.simple_ends C.L_pos C.V_cont C.V_pos
    (fun s _ => by simpa [hC.coord] using dim_pos m) hC.above hC.left hC.right
  -- even and odd parts of the orbit mean
  set a := ⟪O.one, u c⟫_ℝ + ⟪O.one, v c⟫_ℝ with ha
  set A : ℝ → ℝ := fun s => (⟪O.one, u s⟫_ℝ - a) + (⟪O.one, v s⟫_ℝ - 0) with hA
  set B : ℝ → ℝ := fun s => (⟪O.one, u s⟫_ℝ - 0) - (⟪O.one, v s⟫_ℝ - 0) with hB
  have hAd : ∀ s ∈ Icc 0 L, HasDerivWithinAt A (⟪O.one, du s⟫_ℝ + ⟪O.one, dv s⟫_ℝ) (Icc 0 L) s :=
    fun s hs => (hu.amp_deriv a s hs).add (hv.amp_deriv 0 s hs)
  have hBd : ∀ s ∈ Icc 0 L, HasDerivWithinAt B (⟪O.one, du s⟫_ℝ - ⟪O.one, dv s⟫_ℝ) (Icc 0 L) s :=
    fun s hs => (hu.amp_deriv 0 s hs).sub (hv.amp_deriv 0 s hs)
  have mu : IntervalIntegrable (fun s => C.V s * ⟪O.one, u s⟫_ℝ) volume 0 L :=
    ContinuousOn.intervalIntegrable_of_Icc C.L_pos.le (C.V_cont.mul hu.amp_cont)
  have mv : IntervalIntegrable (fun s => C.V s * ⟪O.one, v s⟫_ℝ) volume 0 L :=
    ContinuousOn.intervalIntegrable_of_Icc C.L_pos.le (C.V_cont.mul hv.amp_cont)
  have hVint : IntervalIntegrable C.V volume 0 L :=
    ContinuousOn.intervalIntegrable_of_Icc C.L_pos.le C.V_cont
  have hrest : IntervalIntegrable (fun s => a * (C.V s * ⟪O.one, u s⟫_ℝ + C.V s * ⟪O.one, v s⟫_ℝ)
      - a ^ 2 / 2 * C.V s) volume 0 L := ((mu.add mv).const_mul _).sub (hVint.const_mul _)
  have hm := (hu.mass_int.add hv.mass_int).const_mul (dim m : ℝ)
  have hφ := ((hu.finite.add hv.finite).sub hm).add (hrest.const_mul (dim m : ℝ))
  have hFc := (hu.radialFlux_cont.add hv.radialFlux_cont).add (((continuousOn_flux C.V_cont
    hh.cont_deriv hAd (hh.hasDerivWithinAt C.L_pos) fun s hs h1 => by
      rw [hz s hs h1]; exact ⟨by simp [hA, ha], hdc⟩).add (continuousOn_flux C.V_cont
    hk.cont_deriv hBd (hk.hasDerivWithinAt C.L_pos) fun s hs h1 => by
      rcases eq_or_lt_of_le hs.1 with rfl | hs1
      · exact ⟨by simp [hB, h0], z0⟩
      rcases eq_or_lt_of_le hs.2 with rfl | hs2
      · exact ⟨by simp [hB, hL], zL⟩
      · exact absurd h1 (hC.above s ⟨hs1, hs2⟩).ne')).const_smul (1 / 2 : ℝ))
  have key := integral_nonneg_of_flux hc hFc
    (by simp [radialFlux_eq_zero (Or.inr t0), flux, hC.left, t0 i hi, t0 j hj])
    (by simp [radialFlux_eq_zero (Or.inr tL), flux, hC.right, tL i hi, tL j hj])
    (F' := fun s => C.radialFlux' O u du s + C.radialFlux' O v dv s + (1 / 2 : ℝ) •
      (dflux C.V (fun s => dim m + √(m i) * √(m j) / (C.γ i s * C.γ j s)) (C.cone i j)
          (fun s => √(m j) * C.T i s - √(m i) * C.T j s) A
          (fun s => ⟪O.one, du s⟫_ℝ + ⟪O.one, dv s⟫_ℝ) s
        + dflux C.V (fun s => dim m - m k / C.γ k s ^ 2) (C.γ k) (C.T k) B
          (fun s => ⟪O.one, du s⟫_ℝ - ⟪O.one, dv s⟫_ℝ) s))
    (φ := fun s => (C.energyDensity O u du s + C.energyDensity O v dv s
        - dim m * (C.V s * ‖u s‖ ^ 2 + C.V s * ‖v s‖ ^ 2))
      + dim m * (a * (C.V s * ⟪O.one, u s⟫_ℝ + C.V s * ⟪O.one, v s⟫_ℝ) - a ^ 2 / 2 * C.V s))
    (fun s hs hsc => ?_) hφ
  · rw [intervalIntegral.integral_add ((hu.finite.add hv.finite).sub hm)
      (hrest.const_mul _), intervalIntegral.integral_sub (hu.finite.add hv.finite) hm,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ((mu.add mv).const_mul _) (hVint.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add mu mv, intervalIntegral.integral_add hu.finite hv.finite,
      intervalIntegral.integral_add hu.mass_int hv.mass_int] at key
    have hm0 : (∫ s in 0..L, C.V s * ⟪O.one, u s⟫_ℝ) + ∫ s in 0..L, C.V s * ⟪O.one, v s⟫_ℝ = 0 :=
      hmean
    have hv0 : 0 ≤ ∫ s in 0..L, C.V s := intervalIntegral.integral_nonneg C.L_pos.le
      (nonneg_Icc C.L_pos C.V_cont C.V_pos)
    rw [hm0] at key
    have := mul_nonneg (dim_pos m).le (mul_nonneg (div_nonneg (sq_nonneg a) zero_le_two) hv0)
    unfold energy mass
    linarith
  · have hsI := Ioo_subset_Icc_self hs
    have hn := Icc_mem_nhds hs.1 hs.2
    obtain ⟨u1, u2⟩ := hu.radialFlux_deriv hs
    obtain ⟨v1, v2⟩ := hv.radialFlux_deriv hs
    have hV := (C.V_pos s hs).le
    refine ⟨(u1.add v1).add (((hasDerivAt_flux hh hs (fun h1 => hsc (hz s hsI h1))
      ((hAd s hsI).hasDerivAt hn)).add (hasDerivAt_flux hk hs (hC.above s hs).ne'
      ((hBd s hsI).hasDerivAt hn))).const_smul (1 / 2 : ℝ)), ?_⟩
    have h3 := dflux_le (P := fun s => dim m + √(m i) * √(m j) / (C.γ i s * C.γ j s))
      (h := C.cone i j) (dh := fun s => √(m j) * C.T i s - √(m i) * C.T j s) (w := A)
      (dw := fun s => ⟪O.one, du s⟫_ℝ + ⟪O.one, dv s⟫_ℝ) hV
    have h5 := dflux_le (P := fun s => dim m - m k / C.γ k s ^ 2)
      (h := C.γ k) (dh := C.T k) (w := B) (dw := fun s => ⟪O.one, du s⟫_ℝ - ⟪O.one, dv s⟫_ℝ) hV
    have h4 := mul_nonneg (sub_nonneg.2 (hP s hs)) (mul_nonneg hV (sq_nonneg (A s)))
    simp only [Real.norm_eq_abs, sq_abs, hC.coord, Nat.cast_zero, zero_div, sub_zero] at h3 h5
    simp only [smul_eq_mul, hC.coord, Nat.cast_zero, zero_div, sub_zero]
    rw [energyDensity, energyDensity, O.split (u s), O.split (du s), O.split (v s), O.split (dv s)]
    simp only [hA, hB, sub_zero] at h3 h4 h5 ⊢
    nlinarith

/-- For a closed curve with a mirror symmetry the height is a test function with quotient `n`, so a
lower bound `n` on all test functions of mean zero is attained. -/
theorem isLeast_rayleigh_of_lower_bound (C : MinimalProfile m L) (O : OrbitForm m H) {k : Fin 3}
    (hC : C.IsHalfCurve k) (lower : ∀ {u du v dv : ℝ → H}, C.IsTest O u du → C.IsTest O v dv →
      u 0 = v 0 → u L = v L → C.mean O u + C.mean O v = 0 →
      dim m * (C.mass u + C.mass v) ≤ C.energy O u du + C.energy O v dv) :
    IsLeast {R : ℝ | ∃ u du v dv, C.IsTest O u du ∧ C.IsTest O v dv ∧ u 0 = v 0 ∧ u L = v L ∧
      C.mean O u + C.mean O v = 0 ∧ 0 < C.mass u + C.mass v ∧
      R = (C.energy O u du + C.energy O v dv) / (C.mass u + C.mass v)} (dim m) := by
  constructor
  · obtain ⟨s, hs⟩ := nonempty_Ioo.2 C.L_pos
    have hpos := C.coord_mass_pos O ⟨s, hs, (hC.above s hs).ne'⟩
    have ht := C.coord_isTest O k
    have hE := C.coord_energy O hC.coord (by simp [hC.left]) (by simp [hC.right])
    have en : C.energy O (fun s => -(C.γ k s • O.one)) (fun s => -(C.T k s • O.one))
        = C.energy O (fun s => C.γ k s • O.one) (fun s => C.T k s • O.one) := by
      simp only [energy, energyDensity, ← neg_smul, O.D_one]
      simp only [neg_smul, norm_neg]
    have mn : C.mass (fun s => -(C.γ k s • O.one)) = C.mass (fun s => C.γ k s • O.one) := by
      simp only [mass, norm_neg]
    refine ⟨_, _, fun s => -(C.γ k s • O.one), fun s => -(C.T k s • O.one), ht,
      ⟨fun s hs => (ht.deriv s hs).neg, fun s _ => by rw [← neg_smul]; exact O.one_dom _,
        fun q hq s hs h => by rw [map_neg, ht.collapse q hq s hs h, neg_zero], ?_⟩,
      by simp [hC.left], by simp [hC.right], ?_, ?_, ?_⟩
    · refine ht.finite.congr fun s _ => ?_
      simp only [energyDensity, ← neg_smul, O.D_one]
      simp only [neg_smul, norm_neg]
    · simp only [mean, inner_neg_right, mul_neg, intervalIntegral.integral_neg, add_neg_cancel]
    · rw [mn]; linarith
    · rw [en, mn, hE, ← mul_add, mul_div_cancel_right₀ _ (by linarith)]
  · rintro R ⟨u, du, v, dv, hu, hv, h0, hL, hmean, hpos, rfl⟩
    exact (le_div_iff₀ hpos).2 (lower hu hv h0 hL hmean)

/-- **`λ₁ = n` for closed curves with a mirror symmetry, over all test functions of mean zero.** -/
theorem isLeast_rayleigh_of_double (C : MinimalProfile m L) (O : OrbitForm m H) {k i j : Fin 3}
    (hC : C.IsHalfCurve k) (hi : m i ≠ 0) (hj : m j ≠ 0)
    (hcross : ChangesSignOnce L (C.cone i j)) :
    IsLeast {R : ℝ | ∃ u du v dv, C.IsTest O u du ∧ C.IsTest O v dv ∧ u 0 = v 0 ∧ u L = v L ∧
      C.mean O u + C.mean O v = 0 ∧ 0 < C.mass u + C.mass v ∧
      R = (C.energy O u du + C.energy O v dv) / (C.mass u + C.mass v)} (dim m) :=
  C.isLeast_rayleigh_of_lower_bound O hC fun hu hv h0 hL hmean =>
    dim_mul_mass_le_energy_of_double hC hi hj hcross hu hv h0 hL hmean

/-! ### The even invariant sector -/

variable (C) in
/-- The spectral gap of the even invariant sector of a closed curve: `n ∫ V a² ≤ ∫ V a'²` for every
`a` of mean zero on the half curve, with no condition at the ends. -/
def EvenGap : Prop := ∀ a da : ℝ → ℝ, (∀ s ∈ Icc 0 L, HasDerivWithinAt a (da s) (Icc 0 L) s) →
  IntervalIntegrable (fun s => C.V s * da s ^ 2) volume 0 L → ∫ s in 0..L, C.V s * a s = 0 →
    dim m * ∫ s in 0..L, C.V s * a s ^ 2 ≤ ∫ s in 0..L, C.V s * da s ^ 2

/-- The derivative of the orbit mean has finite energy. -/
theorem IsTest.amp_energy (hu : C.IsTest O u du) (hv : C.IsTest O v dv) :
    IntervalIntegrable (fun s => C.V s * (⟪O.one, du s⟫_ℝ + ⟪O.one, dv s⟫_ℝ) ^ 2) volume 0 L := by
  have hL := C.L_pos.le
  have hd : ∀ s ∈ Ioo 0 L, HasDerivAt (fun s => ⟪O.one, u s⟫_ℝ - 0 + (⟪O.one, v s⟫_ℝ - 0))
      (⟪O.one, du s⟫_ℝ + ⟪O.one, dv s⟫_ℝ) s := fun s hs =>
    ((hu.amp_deriv 0 s (Ioo_subset_Icc_self hs)).add
      (hv.amp_deriv 0 s (Ioo_subset_Icc_self hs))).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hL]
  have hE := ((hu.finite.add hv.finite).const_mul 2)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hL] at hE
  refine Integrable.mono' hE ?_ ?_
  · refine AEStronglyMeasurable.congr (f := fun s => C.V s *
      _root_.deriv (fun s => ⟪O.one, u s⟫_ℝ - 0 + (⟪O.one, v s⟫_ℝ - 0)) s ^ 2) ?_ ?_
    · exact ((C.V_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mul
        ((measurable_deriv _).pow_const 2).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [(hd s hs).deriv]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hV := (C.V_pos s hs).le
    have h1 : ∀ {w dw : ℝ → H}, C.IsTest O w dw →
        C.V s * ⟪O.one, dw s⟫_ℝ ^ 2 ≤ C.energyDensity O w dw s := fun {w dw} hw => by
      refine mul_le_mul_of_nonneg_left ?_ hV
      have h2 : 0 ≤ ∑ i, O.D i (w s) / C.γ i s ^ 2 := Finset.sum_nonneg fun i _ =>
        div_nonneg ((by positivity : (0 : ℝ) ≤ m i * ‖O.P i (w s)‖ ^ 2).trans
          (O.poincare i _ (hw.dom s hs))) (sq_nonneg _)
      have h3 : 0 ≤ ∑ i, ‖O.P i (dw s)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [O.split (dw s)]
      linarith
    rw [Real.norm_of_nonneg (mul_nonneg hV (sq_nonneg _))]
    nlinarith [h1 hu, h1 hv, mul_nonneg hV (sq_nonneg (⟪O.one, du s⟫_ℝ - ⟪O.one, dv s⟫_ℝ))]

/-- **Lower bound for closed curves from the even sector alone.** The odd sector and all
non-invariant sectors are bounded by the coordinates, so `EvenGap` is the only thing to check. -/
theorem dim_mul_mass_le_energy_of_evenGap {k : Fin 3} (hC : C.IsHalfCurve k) (gap : C.EvenGap)
    (hu : C.IsTest O u du) (hv : C.IsTest O v dv) (h0 : u 0 = v 0) (hL : u L = v L)
    (hmean : C.mean O u + C.mean O v = 0) :
    dim m * (C.mass u + C.mass v) ≤ C.energy O u du + C.energy O v dv := by
  have hne : ∀ q, m q ≠ 0 → q ≠ k := fun q hq e => hq (e ▸ hC.coord)
  have t0 : ∀ q, m q ≠ 0 → C.T q 0 = 0 := fun q hq => hC.orth_left q (hne q hq)
  have tL : ∀ q, m q ≠ 0 → C.T q L = 0 := fun q hq => hC.orth_right q (hne q hq)
  have hk := C.coord_solves k
  obtain ⟨z0, zL⟩ := hk.simple_ends C.L_pos C.V_cont C.V_pos
    (fun s _ => by simpa [hC.coord] using dim_pos m) hC.above hC.left hC.right
  obtain ⟨c, hc⟩ := nonempty_Ioo.2 C.L_pos
  set A : ℝ → ℝ := fun s => (⟪O.one, u s⟫_ℝ - 0) + (⟪O.one, v s⟫_ℝ - 0) with hA
  set B : ℝ → ℝ := fun s => (⟪O.one, u s⟫_ℝ - 0) - (⟪O.one, v s⟫_ℝ - 0) with hB
  have hAd : ∀ s ∈ Icc 0 L, HasDerivWithinAt A (⟪O.one, du s⟫_ℝ + ⟪O.one, dv s⟫_ℝ) (Icc 0 L) s :=
    fun s hs => (hu.amp_deriv 0 s hs).add (hv.amp_deriv 0 s hs)
  have hBd : ∀ s ∈ Icc 0 L, HasDerivWithinAt B (⟪O.one, du s⟫_ℝ - ⟪O.one, dv s⟫_ℝ) (Icc 0 L) s :=
    fun s hs => (hu.amp_deriv 0 s hs).sub (hv.amp_deriv 0 s hs)
  have mu : IntervalIntegrable (fun s => C.V s * ⟪O.one, u s⟫_ℝ) volume 0 L :=
    ContinuousOn.intervalIntegrable_of_Icc C.L_pos.le (C.V_cont.mul hu.amp_cont)
  have mv : IntervalIntegrable (fun s => C.V s * ⟪O.one, v s⟫_ℝ) volume 0 L :=
    ContinuousOn.intervalIntegrable_of_Icc C.L_pos.le (C.V_cont.mul hv.amp_cont)
  have hAE := hu.amp_energy hv
  have hAM : IntervalIntegrable (fun s => C.V s * A s ^ 2) volume 0 L :=
    ContinuousOn.intervalIntegrable_of_Icc C.L_pos.le
      (C.V_cont.mul (ContinuousOn.pow (fun s hs => (hAd s hs).continuousWithinAt) 2))
  have hgap := gap A _ hAd hAE (by
    have e : ∀ s, C.V s * A s = C.V s * ⟪O.one, u s⟫_ℝ + C.V s * ⟪O.one, v s⟫_ℝ := fun s => by
      simp only [hA]; ring
    simp only [e]
    rw [intervalIntegral.integral_add mu mv]
    exact hmean)
  have hm := (hu.mass_int.add hv.mass_int).const_mul (dim m : ℝ)
  have hrest := (hAE.sub (hAM.const_mul (dim m : ℝ))).const_mul (1 / 2)
  have hφ := ((hu.finite.add hv.finite).sub hm).sub hrest
  have hFc := (hu.radialFlux_cont.add hv.radialFlux_cont).add ((continuousOn_flux C.V_cont
    hk.cont_deriv hBd (hk.hasDerivWithinAt C.L_pos) fun s hs h1 => by
      rcases eq_or_lt_of_le hs.1 with rfl | hs1
      · exact ⟨by simp [hB, h0], z0⟩
      rcases eq_or_lt_of_le hs.2 with rfl | hs2
      · exact ⟨by simp [hB, hL], zL⟩
      · exact absurd h1 (hC.above s ⟨hs1, hs2⟩).ne').const_smul (1 / 2 : ℝ))
  have key := integral_nonneg_of_flux hc hFc
    (by simp [radialFlux_eq_zero (Or.inr t0), flux, hC.left])
    (by simp [radialFlux_eq_zero (Or.inr tL), flux, hC.right])
    (F' := fun s => C.radialFlux' O u du s + C.radialFlux' O v dv s + (1 / 2 : ℝ) •
      dflux C.V (fun s => dim m - m k / C.γ k s ^ 2) (C.γ k) (C.T k) B
          (fun s => ⟪O.one, du s⟫_ℝ - ⟪O.one, dv s⟫_ℝ) s)
    (φ := fun s => (C.energyDensity O u du s + C.energyDensity O v dv s
        - dim m * (C.V s * ‖u s‖ ^ 2 + C.V s * ‖v s‖ ^ 2))
      - 1 / 2 * (C.V s * (⟪O.one, du s⟫_ℝ + ⟪O.one, dv s⟫_ℝ) ^ 2 - dim m * (C.V s * A s ^ 2)))
    (fun s hs _ => ?_) hφ
  · rw [intervalIntegral.integral_sub ((hu.finite.add hv.finite).sub hm) hrest,
      intervalIntegral.integral_sub (hu.finite.add hv.finite) hm,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hAE (hAM.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hu.finite hv.finite,
      intervalIntegral.integral_add hu.mass_int hv.mass_int] at key
    unfold energy mass
    linarith
  · have hsI := Ioo_subset_Icc_self hs
    have hn := Icc_mem_nhds hs.1 hs.2
    obtain ⟨u1, u2⟩ := hu.radialFlux_deriv hs
    obtain ⟨v1, v2⟩ := hv.radialFlux_deriv hs
    have hV := (C.V_pos s hs).le
    refine ⟨(u1.add v1).add ((hasDerivAt_flux hk hs (hC.above s hs).ne'
      ((hBd s hsI).hasDerivAt hn)).const_smul (1 / 2 : ℝ)), ?_⟩
    have h5 := dflux_le (P := fun s => dim m - m k / C.γ k s ^ 2)
      (h := C.γ k) (dh := C.T k) (w := B) (dw := fun s => ⟪O.one, du s⟫_ℝ - ⟪O.one, dv s⟫_ℝ) hV
    simp only [Real.norm_eq_abs, sq_abs, hC.coord, Nat.cast_zero, zero_div, sub_zero] at h5
    simp only [smul_eq_mul, hC.coord, Nat.cast_zero, zero_div, sub_zero]
    rw [energyDensity, energyDensity, O.split (u s), O.split (du s), O.split (v s), O.split (dv s)]
    simp only [hA, hB, sub_zero] at h5 ⊢
    nlinarith

/-- **`λ₁ = n` for closed curves with a mirror symmetry and a gap in the even invariant sector.** -/
theorem isLeast_rayleigh_of_evenGap (C : MinimalProfile m L) (O : OrbitForm m H) {k : Fin 3}
    (hC : C.IsHalfCurve k) (gap : C.EvenGap) :
    IsLeast {R : ℝ | ∃ u du v dv, C.IsTest O u du ∧ C.IsTest O v dv ∧ u 0 = v 0 ∧ u L = v L ∧
      C.mean O u + C.mean O v = 0 ∧ 0 < C.mass u + C.mass v ∧
      R = (C.energy O u du + C.energy O v dv) / (C.mass u + C.mass v)} (dim m) :=
  C.isLeast_rayleigh_of_lower_bound O hC fun hu hv h0 hL hmean =>
    dim_mul_mass_le_energy_of_evenGap hC gap hu hv h0 hL hmean

/-- **`λ₁ = 2p + 1` for the hypertori `S^p × S^p × S¹ ⊂ S^(2p+2)` of Carlotto and Schulz**, for
every `p ≥ 1`, over all test functions of mean zero: the curve is closed, embedded, and symmetric
under `γ 2 ↦ -γ 2` and under the exchange of the two radii. -/
theorem isLeast_rayleigh_of_exchange {p : ℕ} (hp : p ≠ 0) (C : MinimalProfile ![p, p, 0] L)
    (O : OrbitForm ![p, p, 0] H) (hC : C.IsHalfCurve 2)
    (hinj : InjOn (fun s i => C.γ i s) (Icc 0 L))
    (hsym : ∀ s ∈ Icc 0 L, C.γ 0 (L - s) = C.γ 1 s ∧ C.γ 2 (L - s) = C.γ 2 s) :
    IsLeast {R : ℝ | ∃ u du v dv, C.IsTest O u du ∧ C.IsTest O v dv ∧ u 0 = v 0 ∧ u L = v L ∧
      C.mean O u + C.mean O v = 0 ∧ 0 < C.mass u + C.mass v ∧
      R = (C.energy O u du + C.energy O v dv) / (C.mass u + C.mass v)} (2 * p + 1) := by
  rw [← dim_exchange]
  exact C.isLeast_rayleigh_of_double O hC (i := 0) (j := 1) (by simpa using hp)
    (by simpa using hp) (C.cone_changesSignOnce hp hinj hsym).2

end MinimalProfile

end YauFirstEigenvalue.CohomogeneityOne
