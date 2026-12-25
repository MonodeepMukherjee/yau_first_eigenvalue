module

public import YauFirstEigenvalue.Inequalities.CohomogeneityOne
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Topology.Order.ExtendFrom

/-!
# Embedded profile arcs are pinched

`Σⁿ ⊂ Sⁿ⁺¹` is minimal and invariant under `O(p+1) × O(q+1)`, `n = p + q + 1`, with profile curve
`γ = (γ₀, γ₁, γ₂)` (`CohomogeneityOne.MinimalProfile ![p, q, 0] L`). It has three principal
curvatures: `κ` along the profile curve, `-ν₀/γ₀` (multiplicity `p`) and `-ν₁/γ₁` (multiplicity
`q`) along the orbits.

**Theorem** (`MinimalProfile.pinched_of_arc`). If the profile curve is an arc with regular ends that
crosses the equator once, then `κ` lies between the two orbit curvatures. By the two-piece property
every embedded arc crosses the equator once.

This is the condition under which `T_Σ dΣ` is the area measure of an explicit convex body
(`PolarBody.lean`), so that `λ₁(Σ) = n` becomes an instance of the Alexandrov–Fenchel inequality.

Proof. Write `a, b` for the orbit curvatures up to sign, `s = γ₀'/γ₀`, `t = γ₁'/γ₁`.
* `CurvatureSystem.simons`: `(V a')' = V ((n - |A|²) a + 2 s² (a - κ))` (Simons' identity).
* `CurvatureSystem.pos_of_height`: `a, b > 0`. A zero of `a` or `b` above the equator can only be
  crossed upwards.
* `CurvatureSystem.umbilic_le`: `κ ≤ a`. Let `S < q/(1+p)` be the minimum of `a/b`. Then
  `Ψ = a - S b ≥ 0` is a supersolution near an interior zero, so it vanishes identically by the
  strong maximum principle (`eq_zero_of_supersolution`), and then so do `s` and `t`: impossible.
  At the ends `a/b` is `q/(1+p)` or `(1+q)/p`, by smoothness at the axis.
-/

@[expose] public section

open Set Filter Topology

namespace YauFirstEigenvalue.PinchedProfile

/-! ### A strong maximum principle on the line -/

/-- If `ψ ≥ 0`, `ψ(x₀) = ψ'(x₀) = 0` and `(V ψ')' ≤ K V ψ` with `V > 0`, then `ψ = 0` on an interval
to the right of `x₀`. -/
theorem eq_zero_of_supersolution {V ψ dψ G' : ℝ → ℝ} {x₀ d K : ℝ} (hd : x₀ < d) (hK : 0 ≤ K)
    (hV : ContinuousOn V (Icc x₀ d)) (hVpos : ∀ x ∈ Icc x₀ d, 0 < V x)
    (hψ : ∀ x ∈ Icc x₀ d, HasDerivAt ψ (dψ x) x)
    (hG : ∀ x ∈ Icc x₀ d, HasDerivAt (fun y => V y * dψ y) (G' x) x)
    (hle : ∀ x ∈ Icc x₀ d, G' x ≤ K * (V x * ψ x))
    (hnn : ∀ x ∈ Icc x₀ d, 0 ≤ ψ x) (h0 : ψ x₀ = 0) (h0' : dψ x₀ = 0) :
    ∃ e ∈ Ioc x₀ d, ∀ x ∈ Icc x₀ e, ψ x = 0 := by
  obtain ⟨xm, hxm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hd.le) hV
  obtain ⟨xM, hxM, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hd.le) hV
  set m := V xm with hm
  set M := V xM with hMdef
  have hm0 : 0 < m := hVpos _ hxm
  have hM0 : 0 < M := hVpos _ hxM
  -- a step so short that the double integral of the bound is a contraction
  obtain ⟨η, hη0, hηd, hη⟩ : ∃ η : ℝ, 0 < η ∧ x₀ + η ≤ d ∧ K * M * η * η < m := by
    have hc : 0 < K * M + 1 := by positivity
    refine ⟨min (min 1 (d - x₀)) (m / (2 * (K * M + 1))), ?_, ?_, ?_⟩
    · refine lt_min (lt_min one_pos (sub_pos.2 hd)) (by positivity)
    · have := (min_le_left (min 1 (d - x₀)) (m / (2 * (K * M + 1)))).trans (min_le_right _ _)
      linarith
    · set η := min (min 1 (d - x₀)) (m / (2 * (K * M + 1))) with hηdef
      have h1 : η ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
      have h2 : η ≤ m / (2 * (K * M + 1)) := min_le_right _ _
      have h3 : 0 < η := lt_min (lt_min one_pos (sub_pos.2 hd)) (by positivity)
      rw [le_div_iff₀ (by positivity)] at h2
      have hKM : 0 ≤ K * M := by positivity
      nlinarith [mul_nonneg hKM h3.le, mul_nonneg (mul_nonneg hKM h3.le) (sub_nonneg.2 h1)]
  have hsub : Icc x₀ (x₀ + η) ⊆ Icc x₀ d := Icc_subset_Icc_right hηd
  have hψc : ContinuousOn ψ (Icc x₀ (x₀ + η)) := fun x hx =>
    (hψ x (hsub hx)).continuousAt.continuousWithinAt
  obtain ⟨x₁, hx₁, hx₁max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by linarith : x₀ ≤ x₀ + η)) hψc
  have hP0 : 0 ≤ ψ x₁ := hnn x₁ (hsub hx₁)
  have hxl : x₀ ∈ Icc x₀ (x₀ + η) := left_mem_Icc.2 (by linarith)
  have hGbound : ∀ y ∈ Icc x₀ (x₀ + η), V y * dψ y ≤ K * M * ψ x₁ * η := by
    intro y hy
    have h := (convex_Icc x₀ (x₀ + η)).image_sub_le_mul_sub_of_deriv_le
      (f := fun y => V y * dψ y) (C := K * M * ψ x₁)
      (fun x hx => (hG x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hG x (hsub (interior_subset hx))).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hx' := interior_subset hx
        rw [(hG x (hsub hx')).deriv]
        refine (hle x (hsub hx')).trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hmax (hsub hx')) (hx₁max hx')
          (hnn x (hsub hx')) hM0.le) hK)
      x₀ hxl y hy hy.1
    simp only [h0', mul_zero, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith [hy.2]) (by positivity))
  have hdψ : ∀ y ∈ Icc x₀ (x₀ + η), dψ y ≤ K * M * ψ x₁ * η / m := by
    intro y hy
    have hVy := hVpos y (hsub hy)
    have hB : 0 ≤ K * M * ψ x₁ * η := by positivity
    rw [le_div_iff₀ hm0]
    rcases le_total (dψ y) 0 with h | h
    · exact (mul_nonpos_of_nonpos_of_nonneg h hm0.le).trans hB
    · calc dψ y * m ≤ dψ y * V y := mul_le_mul_of_nonneg_left (hmin (hsub hy)) h
        _ = V y * dψ y := mul_comm _ _
        _ ≤ _ := hGbound y hy
  have hx₁0 : ψ x₁ = 0 := by
    have h := (convex_Icc x₀ (x₀ + η)).image_sub_le_mul_sub_of_deriv_le
      (f := ψ) (C := K * M * ψ x₁ * η / m) hψc
      (fun x hx => (hψ x (hsub (interior_subset hx))).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hψ x (hsub (interior_subset hx))).deriv]
        exact hdψ x (interior_subset hx))
      x₀ hxl x₁ hx₁ hx₁.1
    rw [h0, sub_zero] at h
    have hB : 0 ≤ K * M * ψ x₁ * η / m := by positivity
    have h2 : ψ x₁ ≤ K * M * ψ x₁ * η / m * η :=
      h.trans (mul_le_mul_of_nonneg_left (by linarith [hx₁.2]) hB)
    rw [div_mul_eq_mul_div, le_div_iff₀ hm0] at h2
    by_contra hne
    have hpos : 0 < ψ x₁ := lt_of_le_of_ne hP0 (Ne.symm hne)
    nlinarith [mul_pos hpos (sub_pos.2 hη)]
  refine ⟨x₀ + η, ⟨by linarith, hηd⟩, fun x hx => le_antisymm ?_ (hnn x (hsub hx))⟩
  exact hx₁0 ▸ hx₁max hx

/-! ### The curvatures along the profile curve -/

/-- The equations of the curvatures along the profile curve. `a` and `b` are the orbit curvatures up
to sign, `κ = q b - p a` is the curvature of the profile curve, `s = γ₀'/γ₀`, `t = γ₁'/γ₁`, and
`V = γ₀^p γ₁^q`. The system is symmetric under the exchange of the two factors (`swap`). -/
structure CurvatureSystem (p q L : ℝ) (V a b s t : ℝ → ℝ) : Prop where
  a_deriv : ∀ x ∈ Ioo 0 L, HasDerivAt a (-(s x * (a x - (q * b x - p * a x)))) x
  b_deriv : ∀ x ∈ Ioo 0 L, HasDerivAt b (-(t x * (b x - (p * a x - q * b x)))) x
  s_deriv : ∀ x ∈ Ioo 0 L, HasDerivAt s (-1 - (q * b x - p * a x) * a x - s x ^ 2) x
  t_deriv : ∀ x ∈ Ioo 0 L, HasDerivAt t (-1 - (p * a x - q * b x) * b x - t x ^ 2) x
  V_deriv : ∀ x ∈ Ioo 0 L, HasDerivAt V (V x * (p * s x + q * t x)) x
  V_pos : ∀ x ∈ Ioo 0 L, 0 < V x
  frame : ∀ x ∈ Ioo 0 L, a x * b x = 1 + s x * t x

namespace CurvatureSystem

variable {p q L : ℝ} {V a b s t : ℝ → ℝ}

theorem swap (H : CurvatureSystem p q L V a b s t) : CurvatureSystem q p L V b a t s where
  a_deriv := H.b_deriv
  b_deriv := H.a_deriv
  s_deriv := H.t_deriv
  t_deriv := H.s_deriv
  V_deriv x hx := (H.V_deriv x hx).congr_deriv (by ring)
  V_pos := H.V_pos
  frame x hx := by rw [mul_comm, H.frame x hx, mul_comm (s x)]

/-- **Simons' identity** for the orbit curvature `a`, with `n = 1 + p + q` and
`|A|² = p a² + q b² + κ²`. -/
theorem simons (H : CurvatureSystem p q L V a b s t) : ∀ x ∈ Ioo 0 L,
    HasDerivAt (fun y => V y * -(s y * (a y - (q * b y - p * a y))))
      (V x * ((1 + p + q - (p * a x ^ 2 + q * b x ^ 2 + (q * b x - p * a x) ^ 2)) * a x
        + 2 * s x ^ 2 * (a x - (q * b x - p * a x)))) x := by
  intro x hx
  have hf := (H.a_deriv x hx).sub
    (((H.b_deriv x hx).const_mul q).sub ((H.a_deriv x hx).const_mul p))
  refine ((H.V_deriv x hx).mul ((H.s_deriv x hx).mul hf).neg).congr_deriv ?_
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.mul_apply]
  linear_combination V x * q * (a x + b x) * H.frame x hx

/-- The height of the curve has the sign of `s b + t a`. Where it is positive, a zero of `a` is
crossed upwards. -/
theorem not_first_zero (H : CurvatureSystem p q L V a b s t) (hq : 0 < q) {l x₀ : ℝ}
    (hl : l < x₀) (hx₀ : x₀ ∈ Ioo 0 L) (ha : ∀ x ∈ Ioo l x₀, 0 < a x) (h0 : a x₀ = 0)
    (hz : 0 < s x₀ * b x₀ + t x₀ * a x₀) : False := by
  have hd := H.a_deriv x₀ hx₀
  have hpos : 0 < deriv a x₀ := by
    rw [hd.deriv, h0]
    rw [h0, mul_zero, add_zero] at hz
    have := mul_pos hq hz
    linarith
  have hev := eventually_nhdsWithin_sign_eq_of_deriv_pos hpos h0
  have hev' : ∀ᶠ x in 𝓝 x₀, x < x₀ → a x < 0 := by
    filter_upwards [hev] with x hx hlt
    have h1 : SignType.sign (x - x₀) = -1 := sign_neg (by linarith)
    rw [h1] at hx
    exact sign_eq_neg_one_iff.1 hx
  have hl' : ∀ᶠ x in 𝓝[<] x₀, l < x := by
    filter_upwards [Ioo_mem_nhdsLT hl] with x hx using hx.1
  obtain ⟨x, ⟨hx1, hx2⟩, hx3⟩ :=
    ((hev'.filter_mono nhdsWithin_le_nhds).and hl' |>.and self_mem_nhdsWithin).exists
  exact absurd (ha x ⟨hx2, hx3⟩) (not_lt.2 (hx1 hx3).le)

/-- **Positivity.** If `a, b > 0` near the start and the curve stays above the equator on `(0, c)`,
then `a, b > 0` there. -/
theorem pos_of_height (H : CurvatureSystem p q L V a b s t) (hp : 0 < p) (hq : 0 < q) {c : ℝ}
    (hcL : c ≤ L) (hz : ∀ x ∈ Ioo 0 c, 0 < s x * b x + t x * a x)
    (h0 : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < a x ∧ 0 < b x) :
    ∀ x ∈ Ioo 0 c, 0 < a x ∧ 0 < b x := by
  intro x₁ hx₁
  by_contra hcon
  obtain ⟨l, hl0, hl⟩ : ∃ l > 0, ∀ x ∈ Ioo 0 l, 0 < a x ∧ 0 < b x := by
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h0
    exact ⟨u, hu, fun x hx => hsub hx⟩
  have hlx : l ≤ x₁ := by
    by_contra! h
    exact hcon (hl x₁ ⟨hx₁.1, h⟩)
  have hsub : Icc (l / 2) x₁ ⊆ Ioo 0 L := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2, hx₁.2]⟩
  have hac : ContinuousOn a (Icc (l / 2) x₁) := fun x hx =>
    (H.a_deriv x (hsub hx)).continuousAt.continuousWithinAt
  have hbc : ContinuousOn b (Icc (l / 2) x₁) := fun x hx =>
    (H.b_deriv x (hsub hx)).continuousAt.continuousWithinAt
  set f : ℝ → ℝ := fun x => min (a x) (b x) with hf
  have hfc : ContinuousOn f (Icc (l / 2) x₁) :=
    continuous_min.comp_continuousOn (hac.prodMk hbc)
  set S := Icc (l / 2) x₁ ∩ f ⁻¹' Iic 0
  have hScl : IsClosed S := hfc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hScpt : IsCompact S := isCompact_Icc.of_isClosed_subset hScl inter_subset_left
  have hSne : S.Nonempty := by
    refine ⟨x₁, ⟨by linarith, le_rfl⟩, ?_⟩
    simp only [hf, mem_preimage, mem_Iic, min_le_iff]
    by_contra! h
    exact hcon h
  obtain ⟨x₀, ⟨hx₀I, hx₀f⟩, hleast⟩ := hScpt.exists_isLeast hSne
  have hbefore : ∀ x ∈ Ico (l / 2) x₀, 0 < f x := by
    intro x hx
    by_contra! h
    exact absurd (hleast ⟨⟨hx.1, hx.2.le.trans hx₀I.2⟩, h⟩) (not_le.2 hx.2)
  have hlt : l / 2 < x₀ := by
    refine lt_of_le_of_ne hx₀I.1 fun h => ?_
    have := hl (l / 2) ⟨by linarith, by linarith⟩
    rw [← h] at hx₀f
    exact absurd (lt_min this.1 this.2) (not_lt.2 hx₀f)
  have hf0 : 0 ≤ f x₀ := by
    have hcl : x₀ ∈ closure (Ioo (l / 2) x₀) := by
      rw [closure_Ioo hlt.ne]
      exact right_mem_Icc.2 hlt.le
    have hsub2 : Ioo (l / 2) x₀ ⊆ Icc (l / 2) x₁ := fun x hx => ⟨hx.1.le, hx.2.le.trans hx₀I.2⟩
    refine closure_minimal (t := Ici 0) ?_ isClosed_Ici
      (((hfc x₀ hx₀I).mono hsub2).mem_closure_image hcl)
    rintro _ ⟨x, hx, rfl⟩
    exact (hbefore x ⟨hx.1.le, hx.2⟩).le
  have hfx : f x₀ = 0 := le_antisymm hx₀f hf0
  have ha0 : 0 ≤ a x₀ := hf0.trans (min_le_left _ _)
  have hb0 : 0 ≤ b x₀ := hf0.trans (min_le_right _ _)
  have hx₀c : x₀ ∈ Ioo 0 c := ⟨by linarith, hx₀I.2.trans_lt hx₁.2⟩
  have hx₀L : x₀ ∈ Ioo 0 L := hsub hx₀I
  have hapos : ∀ x ∈ Ioo (l / 2) x₀, 0 < a x := fun x hx =>
    (hbefore x ⟨hx.1.le, hx.2⟩).trans_le (min_le_left _ _)
  have hbpos : ∀ x ∈ Ioo (l / 2) x₀, 0 < b x := fun x hx =>
    (hbefore x ⟨hx.1.le, hx.2⟩).trans_le (min_le_right _ _)
  rcases min_choice (a x₀) (b x₀) with h | h
  · exact H.not_first_zero hq hlt hx₀L hapos (h ▸ hfx) (hz x₀ hx₀c)
  · refine H.swap.not_first_zero hp hlt hx₀L hbpos (h ▸ hfx) ?_
    linarith [hz x₀ hx₀c]

/-- **Pinching.** If `a, b > 0` and `a / b` has limits `≥ q / (1 + p)` at both ends, then `κ ≤ a`
along the whole curve. -/
theorem umbilic_le (H : CurvatureSystem p q L V a b s t) (hL : 0 < L) (hp : 0 < p) (hq : 0 < q)
    (ha : ∀ x ∈ Ioo 0 L, 0 < a x) (hb : ∀ x ∈ Ioo 0 L, 0 < b x) {l₀ l₁ : ℝ}
    (h0 : Tendsto (fun x => a x / b x) (𝓝[>] 0) (𝓝 l₀)) (hl₀ : q / (1 + p) ≤ l₀)
    (h1 : Tendsto (fun x => a x / b x) (𝓝[<] L) (𝓝 l₁)) (hl₁ : q / (1 + p) ≤ l₁) :
    ∀ x ∈ Ioo 0 L, q * b x - p * a x ≤ a x := by
  intro x₁ hx₁
  by_contra! hcon
  have hp1 : 0 < 1 + p := by linarith
  have hac : ContinuousOn a (Ioo 0 L) := fun x hx =>
    (H.a_deriv x hx).continuousAt.continuousWithinAt
  have hbc : ContinuousOn b (Ioo 0 L) := fun x hx =>
    (H.b_deriv x hx).continuousAt.continuousWithinAt
  have hσc : ContinuousOn (fun x => a x / b x) (Ioo 0 L) :=
    hac.div hbc fun x hx => (hb x hx).ne'
  -- the minimum of `a / b`, extended to the closed interval
  set F := extendFrom (Ioo 0 L) fun x => a x / b x
  have hFc : ContinuousOn F (Icc 0 L) := continuousOn_Icc_extendFrom_Ioo hσc h0 h1
  have hF0 : F 0 = l₀ := eq_lim_at_left_extendFrom_Ioo hL h0
  have hF1 : F L = l₁ := eq_lim_at_right_extendFrom_Ioo hL h1
  have hFe : ∀ x ∈ Ioo 0 L, F x = a x / b x := extendFrom_extends hσc
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hL.le) hFc
  have hF1' : F x₁ < q / (1 + p) := by
    rw [hFe x₁ hx₁, div_lt_div_iff₀ (hb x₁ hx₁) hp1]
    linarith
  have hlt : F x₀ < q / (1 + p) := (hmin (Ioo_subset_Icc_self hx₁)).trans_lt hF1'
  have hx₀I : x₀ ∈ Ioo 0 L := by
    refine ⟨lt_of_le_of_ne hx₀.1 fun h => ?_, lt_of_le_of_ne hx₀.2 fun h => ?_⟩
    · rw [← h, hF0] at hlt
      exact absurd hl₀ (not_le.2 hlt)
    · rw [h, hF1] at hlt
      exact absurd hl₁ (not_le.2 hlt)
  set S := a x₀ / b x₀ with hS
  have hSpos : 0 < S := div_pos (ha x₀ hx₀I) (hb x₀ hx₀I)
  rw [hFe x₀ hx₀I, div_lt_div_iff₀ (hb x₀ hx₀I) hp1] at hlt
  -- `ψ = a - S b ≥ 0` with an interior zero at `x₀`
  have hψnn : ∀ x ∈ Ioo 0 L, 0 ≤ a x - S * b x := by
    intro x hx
    have h := hmin (Ioo_subset_Icc_self hx)
    simp only [mem_ofPred_eq] at h
    rw [hFe x hx, hFe x₀ hx₀I, le_div_iff₀ (hb x hx)] at h
    linarith
  have hψ0 : a x₀ - S * b x₀ = 0 := by
    rw [hS, div_mul_cancel₀ _ (hb x₀ hx₀I).ne', sub_self]
  set dψ : ℝ → ℝ := fun x => -(s x * (a x - (q * b x - p * a x)))
    - S * -(t x * (b x - (p * a x - q * b x))) with hdψ
  have hψd : ∀ x ∈ Ioo 0 L, HasDerivAt (fun x => a x - S * b x) (dψ x) x := fun x hx =>
    (H.a_deriv x hx).sub ((H.b_deriv x hx).const_mul S)
  have hdψ0 : dψ x₀ = 0 := by
    refine IsLocalMin.hasDerivAt_eq_zero ?_ (hψd x₀ hx₀I)
    filter_upwards [Ioo_mem_nhds hx₀I.1 hx₀I.2] with x hx
    rw [hψ0]
    exact hψnn x hx
  -- near `x₀` the curve is not pinched
  obtain ⟨d, hd, hnp⟩ : ∃ d, x₀ < d ∧ ∀ x ∈ Icc x₀ d, x ∈ Ioo 0 L ∧
      (1 + p) * a x < q * b x := by
    have hcts : ContinuousAt (fun x => q * b x - (1 + p) * a x) x₀ :=
      ((H.b_deriv x₀ hx₀I).continuousAt.const_mul q).sub
        ((H.a_deriv x₀ hx₀I).continuousAt.const_mul (1 + p))
    have hev : ∀ᶠ x in 𝓝 x₀, 0 < q * b x - (1 + p) * a x :=
      hcts.eventually_const_lt (by linarith)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
      (hev.and (Ioo_mem_nhds hx₀I.1 hx₀I.2))
    refine ⟨x₀ + ε / 2, by linarith, fun x hx => ?_⟩
    have := hball (y := x) (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2])
    exact ⟨this.2, by linarith [this.1]⟩
  have hf2 : ∀ x ∈ Icc x₀ d, 0 < b x - (p * a x - q * b x) := by
    intro x hx
    have h := hnp x hx
    have hax := ha x h.1
    have hbx := hb x h.1
    linarith [h.2]
  have hsimons : ∀ x ∈ Icc x₀ d, HasDerivAt (fun y => V y * dψ y)
      (V x * ((1 + p + q - (p * a x ^ 2 + q * b x ^ 2 + (q * b x - p * a x) ^ 2))
        * (a x - S * b x) + (2 * s x ^ 2 * (a x - (q * b x - p * a x))
          - S * (2 * t x ^ 2 * (b x - (p * a x - q * b x)))))) x := by
    intro x hx
    have hxI := (hnp x hx).1
    have h := (H.simons x hxI).sub ((H.swap.simons x hxI).const_mul S)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    · ring
    · simp only [hdψ, Pi.sub_apply]
      ring
  have hsub : Icc x₀ d ⊆ Ioo 0 L := fun x hx => (hnp x hx).1
  obtain ⟨e, he, hzero⟩ := eq_zero_of_supersolution (K := 1 + p + q) hd (by positivity)
    (fun x hx => (H.V_deriv x (hsub hx)).continuousAt.continuousWithinAt)
    (fun x hx => H.V_pos x (hsub hx)) (fun x hx => hψd x (hsub hx)) hsimons
    (fun x hx => by
      have hVx := H.V_pos x (hsub hx)
      have hψx := hψnn x (hsub hx)
      have h1 : 2 * s x ^ 2 * (a x - (q * b x - p * a x)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [(hnp x hx).2])
      have h2 : 0 ≤ S * (2 * t x ^ 2 * (b x - (p * a x - q * b x))) :=
        mul_nonneg hSpos.le (mul_nonneg (by positivity) (hf2 x hx).le)
      have h3 : 0 ≤ (p * a x ^ 2 + q * b x ^ 2 + (q * b x - p * a x) ^ 2) * (a x - S * b x) :=
        mul_nonneg (by positivity) hψx
      calc _ ≤ V x * ((1 + p + q) * (a x - S * b x)) :=
            mul_le_mul_of_nonneg_left (by nlinarith) hVx.le
        _ = _ := by ring)
    (fun x hx => hψnn x (hsub hx)) hψ0 hdψ0
  -- `ψ = 0` on an interval forces `s = t = 0` there, against their equations
  have hsub' : Ioo x₀ e ⊆ Icc x₀ d := fun x hx => ⟨hx.1.le, hx.2.le.trans he.2⟩
  have hst : ∀ x ∈ Ioo x₀ e, s x = 0 ∧ t x = 0 := by
    intro x hx
    have hxI := hsub' hx
    have hnhds : Ioo x₀ e ∈ 𝓝 x := Ioo_mem_nhds hx.1 hx.2
    have hdψz : ∀ y ∈ Ioo x₀ e, dψ y = 0 := by
      intro y hy
      refine (hψd y (hsub (hsub' hy))).unique
        ((hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq ?_)
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with w hw
      exact hzero w ⟨hw.1.le, hw.2.le⟩
    have hGz := (hsimons x hxI).unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (by
      filter_upwards [hnhds] with w hw
      rw [hdψz w hw, mul_zero]))
    have hVx := (H.V_pos x (hsub hxI)).ne'
    rw [hzero x ⟨hx.1.le, hx.2.le⟩, mul_zero, zero_add] at hGz
    have hG := (mul_eq_zero.1 hGz).resolve_left hVx
    have h1 : 0 < (q * b x - p * a x) - a x := by linarith [(hnp x hxI).2]
    have h2 := hf2 x hxI
    have hs2 : 0 ≤ s x ^ 2 * ((q * b x - p * a x) - a x) := mul_nonneg (sq_nonneg _) h1.le
    have ht2 : 0 ≤ S * (t x ^ 2 * (b x - (p * a x - q * b x))) :=
      mul_nonneg hSpos.le (mul_nonneg (sq_nonneg _) h2.le)
    have hs0 : s x ^ 2 * ((q * b x - p * a x) - a x) = 0 := by linarith
    have ht0 : S * (t x ^ 2 * (b x - (p * a x - q * b x))) = 0 := by linarith
    refine ⟨pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 hs0).resolve_right h1.ne'), ?_⟩
    exact pow_eq_zero_iff two_ne_zero |>.1
      ((mul_eq_zero.1 ((mul_eq_zero.1 ht0).resolve_left hSpos.ne')).resolve_right h2.ne')
  obtain ⟨x, hx⟩ := nonempty_Ioo.2 he.1
  have hxL := hsub (hsub' hx)
  have hnhds : Ioo x₀ e ∈ 𝓝 x := Ioo_mem_nhds hx.1 hx.2
  have e1 := (H.s_deriv x hxL).unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (by
    filter_upwards [hnhds] with w hw using (hst w hw).1))
  have e2 := (H.t_deriv x hxL).unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (by
    filter_upwards [hnhds] with w hw using (hst w hw).2))
  rw [(hst x hx).1] at e1
  rw [(hst x hx).2] at e2
  have hax := ha x hxL
  have hbx := hb x hxL
  have h1 : (q * b x - p * a x) * a x = -1 := by linarith
  have h2 : (q * b x - p * a x) * b x = 1 := by linarith
  have h3 : 0 < q * b x - p * a x := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h hbx.le]
  linarith [mul_pos h3 hax]

/-- If `a ≥ 0` vanishes at an interior point and `b ≥ 0`, then `a` vanishes on an interval to the
right of it. -/
theorem eq_zero_right (H : CurvatureSystem p q L V a b s t) (hp : 0 < p) (hq : 0 < q) {x₀ d : ℝ}
    (hd : x₀ < d) (hsub : Icc x₀ d ⊆ Ioo 0 L) (ha : ∀ x ∈ Ioo 0 L, 0 ≤ a x)
    (hb : ∀ x ∈ Icc x₀ d, 0 ≤ b x) (h0 : a x₀ = 0) :
    ∃ e ∈ Ioc x₀ d, ∀ x ∈ Icc x₀ e, a x = 0 := by
  have hx₀ : x₀ ∈ Ioo 0 L := hsub (left_mem_Icc.2 hd.le)
  have hsc : ContinuousOn (fun x => s x ^ 2) (Icc x₀ d) := fun x hx =>
    ((H.s_deriv x (hsub hx)).continuousAt.pow 2).continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hsc
  have hB' : ∀ x ∈ Icc x₀ d, s x ^ 2 ≤ B := fun x hx => hB (mem_image_of_mem _ hx)
  have hB0 : 0 ≤ B := (sq_nonneg _).trans (hB' x₀ (left_mem_Icc.2 hd.le))
  refine eq_zero_of_supersolution (K := 1 + p + q + 2 * (1 + p) * B) hd (by positivity)
    (fun x hx => (H.V_deriv x (hsub hx)).continuousAt.continuousWithinAt)
    (fun x hx => H.V_pos x (hsub hx)) (fun x hx => H.a_deriv x (hsub hx))
    (fun x hx => H.simons x (hsub hx)) (fun x hx => ?_) (fun x hx => ha x (hsub hx)) h0 ?_
  · have hVx := H.V_pos x (hsub hx)
    have hax := ha x (hsub hx)
    have h1 : 0 ≤ (p * a x ^ 2 + q * b x ^ 2 + (q * b x - p * a x) ^ 2) * a x :=
      mul_nonneg (by positivity) hax
    have h2 : 2 * s x ^ 2 * (a x - (q * b x - p * a x)) ≤ 2 * (1 + p) * B * a x := by
      have h3 : a x - (q * b x - p * a x) ≤ (1 + p) * a x := by
        linarith [mul_nonneg hq.le (hb x hx)]
      calc _ ≤ 2 * s x ^ 2 * ((1 + p) * a x) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 2 * (1 + p) * a x * s x ^ 2 := by ring
        _ ≤ 2 * (1 + p) * a x * B := mul_le_mul_of_nonneg_left (hB' x hx) (by positivity)
        _ = _ := by ring
    calc _ ≤ V x * ((1 + p + q + 2 * (1 + p) * B) * a x) :=
          mul_le_mul_of_nonneg_left (by nlinarith) hVx.le
      _ = _ := by ring
  · refine IsLocalMin.hasDerivAt_eq_zero (f := a) ?_ (H.a_deriv x₀ hx₀)
    filter_upwards [Ioo_mem_nhds hx₀.1 hx₀.2] with x hx
    rw [h0]
    exact ha x hx

end CurvatureSystem

end YauFirstEigenvalue.PinchedProfile

/-! ### Minimal hypersurfaces with symmetry `O(p+1) × O(q+1)` -/

namespace YauFirstEigenvalue.CohomogeneityOne.MinimalProfile

open PinchedProfile

section General

variable {m : Fin 3 → ℕ} {L : ℝ} (C : MinimalProfile m L)

/-- Curvature of the profile curve in `S²`; by minimality it is `∑ mⱼ νⱼ/γⱼ`. It is a principal
curvature of the hypersurface, and the others are `-νⱼ/γⱼ`. -/
noncomputable def curvature (s : ℝ) : ℝ := ∑ j, m j * C.ν j s / C.γ j s

/-- The unit normal `γ × T`. The field `ν` agrees with it up to a sign that may depend on `s`. -/
def normal (i : Fin 3) (s : ℝ) : ℝ :=
  ![C.γ 1 s * C.T 2 s - C.γ 2 s * C.T 1 s, C.γ 2 s * C.T 0 s - C.γ 0 s * C.T 2 s,
    C.γ 0 s * C.T 1 s - C.γ 1 s * C.T 0 s] i

/-- `γ` and `T` are orthonormal. -/
theorem rows {s : ℝ} (hs : s ∈ Ioo 0 L) :
    C.γ 0 s ^ 2 + C.γ 1 s ^ 2 + C.γ 2 s ^ 2 = 1 ∧ C.T 0 s ^ 2 + C.T 1 s ^ 2 + C.T 2 s ^ 2 = 1 ∧
      C.γ 0 s * C.T 0 s + C.γ 1 s * C.T 1 s + C.γ 2 s * C.T 2 s = 0 := by
  set M : Matrix (Fin 3) (Fin 3) ℝ :=
    !![C.γ 0 s, C.γ 1 s, C.γ 2 s; C.T 0 s, C.T 1 s, C.T 2 s; C.ν 0 s, C.ν 1 s, C.ν 2 s] with hM
  have h : M.transpose * M = 1 := by
    ext i j
    have := C.frame s hs i j
    rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, ← this]
    fin_cases i <;> fin_cases j <;> simp [hM]
  have h' : M * M.transpose = 1 := mul_eq_one_comm.1 h
  have h00 := congrFun (congrFun h' 0) 0
  have h11 := congrFun (congrFun h' 1) 1
  have h01 := congrFun (congrFun h' 0) 1
  rw [Matrix.mul_apply, Fin.sum_univ_three] at h00 h11 h01
  simp only [hM, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val,
    Matrix.one_apply_eq] at h00 h11 h01
  rw [Matrix.one_apply_ne (by decide)] at h01
  exact ⟨by linear_combination h00, by linear_combination h11, by linear_combination h01⟩

theorem nu_mul_nu {s : ℝ} (hs : s ∈ Ioo 0 L) (i j : Fin 3) :
    C.ν i s * C.ν j s = C.normal i s * C.normal j s := by
  obtain ⟨h1, h2, h3⟩ := C.rows hs
  have h := C.frame s hs i j
  fin_cases i <;> fin_cases j <;> simp [normal] at h ⊢ <;> grind

/-- The minimal surface equation with the normal `γ × T`. -/
theorem T_deriv' (i : Fin 3) {s : ℝ} (hs : s ∈ Ioo 0 L) : HasDerivAt (C.T i)
    (-C.γ i s + (∑ j, m j * C.normal j s / C.γ j s) * C.normal i s) s := by
  refine (C.T_deriv i s hs).congr_deriv ?_
  congr 1
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  linear_combination (m j / C.γ j s) * C.nu_mul_nu hs j i

theorem normal_deriv (i : Fin 3) {s : ℝ} (hs : s ∈ Ioo 0 L) : HasDerivAt (C.normal i)
    (-(∑ j, m j * C.normal j s / C.γ j s) * C.T i s) s := by
  obtain ⟨h1, _, h3⟩ := C.rows hs
  have g := fun j => C.γ_deriv j s hs
  have t := fun j => C.T_deriv' j hs
  set k := ∑ j, m j * C.normal j s / C.γ j s with hk
  fin_cases i
  · change HasDerivAt (C.normal 0) (-k * C.T 0 s) s
    refine (((g 1).mul (t 2)).sub ((g 2).mul (t 1))).congr_deriv ?_
    simp only [normal, Matrix.cons_val]
    linear_combination k * C.γ 0 s * h3 - k * C.T 0 s * h1
  · change HasDerivAt (C.normal 1) (-k * C.T 1 s) s
    refine (((g 2).mul (t 0)).sub ((g 0).mul (t 2))).congr_deriv ?_
    simp only [normal, Matrix.cons_val]
    linear_combination k * C.γ 1 s * h3 - k * C.T 1 s * h1
  · change HasDerivAt (C.normal 2) (-k * C.T 2 s) s
    refine (((g 0).mul (t 1)).sub ((g 1).mul (t 0))).congr_deriv ?_
    simp only [normal, Matrix.cons_val]
    linear_combination k * C.γ 2 s * h3 - k * C.T 2 s * h1

theorem normal_cont (i : Fin 3) : ContinuousOn (C.normal i) (Icc 0 L) := by
  have g := C.γ_cont
  have t := C.T_cont
  fin_cases i
  · exact ((g 1).mul (t 2)).sub ((g 2).mul (t 1))
  · exact ((g 2).mul (t 0)).sub ((g 0).mul (t 2))
  · exact ((g 0).mul (t 1)).sub ((g 1).mul (t 0))

/-- The same curve, run backwards. -/
def reverse : MinimalProfile m L where
  γ i s := C.γ i (L - s)
  T i s := -C.T i (L - s)
  ν i s := C.ν i (L - s)
  L_pos := C.L_pos
  γ_cont i := (C.γ_cont i).comp (by fun_prop) fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  T_cont i := ((C.T_cont i).comp (by fun_prop)
    fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩).neg
  pos i hi s hs := C.pos i hi _ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  frame s hs i j := by
    rw [← C.frame (L - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ i j]
    ring
  γ_deriv i s hs := by
    have h := (C.γ_deriv i (L - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp s
      ((hasDerivAt_id s).const_sub L)
    exact h.congr_deriv (by ring)
  T_deriv i s hs := by
    have h := ((C.T_deriv i (L - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp s
      ((hasDerivAt_id s).const_sub L)).neg
    exact h.congr_deriv (by ring)

end General

section TwoFactors

variable {p q : ℕ} {L δ : ℝ} (C : MinimalProfile ![p, q, 0] L)

/-- The orbit curvature `-ν₀/γ₀`, for the normal `δ (γ × T)`. -/
noncomputable def orbitA (δ s : ℝ) : ℝ := -(δ * C.normal 0 s) / C.γ 0 s

/-- Minus the orbit curvature `-ν₁/γ₁`, for the normal `δ (γ × T)`. -/
noncomputable def orbitB (δ s : ℝ) : ℝ := δ * C.normal 1 s / C.γ 1 s

/-- The same curve with the two factors exchanged. -/
def exchange : MinimalProfile ![q, p, 0] L where
  γ i := ![C.γ 1, C.γ 0, C.γ 2] i
  T i := ![C.T 1, C.T 0, C.T 2] i
  ν i := ![C.ν 1, C.ν 0, C.ν 2] i
  L_pos := C.L_pos
  γ_cont i := by fin_cases i <;> exact C.γ_cont _
  T_cont i := by fin_cases i <;> exact C.T_cont _
  pos i hi s hs := by
    fin_cases i
    · exact C.pos 1 (by simpa using hi) s hs
    · exact C.pos 0 (by simpa using hi) s hs
    · simp at hi
  frame s hs i j := by
    have h := C.frame s hs
    fin_cases i <;> fin_cases j
    · simpa using h 1 1
    · simpa using h 1 0
    · simpa using h 1 2
    · simpa using h 0 1
    · simpa using h 0 0
    · simpa using h 0 2
    · simpa using h 2 1
    · simpa using h 2 0
    · simpa using h 2 2
  γ_deriv i s hs := by fin_cases i <;> exact C.γ_deriv _ s hs
  T_deriv i s hs := by
    have e : ∑ j, ((![q, p, 0] j : ℕ) : ℝ) * ![C.ν 1, C.ν 0, C.ν 2] j s
        / ![C.γ 1, C.γ 0, C.γ 2] j s
        = ∑ j, ((![p, q, 0] j : ℕ) : ℝ) * C.ν j s / C.γ j s := by
      simp only [Fin.sum_univ_three, Matrix.cons_val]
      ring
    rw [e]
    fin_cases i <;> exact C.T_deriv _ s hs

theorem exchange_orbitA (s : ℝ) : C.exchange.orbitA δ s = C.orbitB δ s := by
  simp only [orbitA, orbitB, exchange, normal, Matrix.cons_val]
  ring

theorem exchange_orbitB (s : ℝ) : C.exchange.orbitB δ s = C.orbitA δ s := by
  simp only [orbitA, orbitB, exchange, normal, Matrix.cons_val]
  ring

theorem reverse_orbitA (s : ℝ) : C.reverse.orbitA (-δ) s = C.orbitA δ (L - s) := by
  simp only [orbitA, reverse, normal, Matrix.cons_val]
  ring

theorem reverse_orbitB (s : ℝ) : C.reverse.orbitB (-δ) s = C.orbitB δ (L - s) := by
  simp only [orbitB, reverse, normal, Matrix.cons_val]
  ring

theorem sum_normal (s : ℝ) : δ * ∑ j, ((![p, q, 0] j : ℕ) : ℝ) * C.normal j s / C.γ j s
    = q * C.orbitB δ s - p * C.orbitA δ s := by
  simp only [Fin.sum_univ_three, orbitA, orbitB, Matrix.cons_val, Nat.cast_zero, zero_mul,
    zero_div, add_zero]
  ring

/-- The orbit curvatures of a profile curve satisfy the curvature system. -/
theorem curvatureSystem (hp : p ≠ 0) (hq : q ≠ 0) (hδ : δ ^ 2 = 1) :
    CurvatureSystem p q L C.V (C.orbitA δ) (C.orbitB δ) (fun s => C.T 0 s / C.γ 0 s)
      (fun s => C.T 1 s / C.γ 1 s) := by
  have h0 : ∀ x ∈ Ioo 0 L, C.γ 0 x ≠ 0 := fun x hx => (C.pos 0 (by simpa using hp) x hx).ne'
  have h1 : ∀ x ∈ Ioo 0 L, C.γ 1 x ≠ 0 := fun x hx => (C.pos 1 (by simpa using hq) x hx).ne'
  constructor
  · intro x hx
    refine ((((C.normal_deriv 0 hx).const_mul δ).neg).div (C.γ_deriv 0 x hx)
      (h0 x hx)).congr_deriv ?_
    rw [← C.sum_normal, orbitA, Pi.neg_apply]
    have := h0 x hx
    field_simp
    ring
  · intro x hx
    refine (((C.normal_deriv 1 hx).const_mul δ).div (C.γ_deriv 1 x hx) (h1 x hx)).congr_deriv ?_
    rw [← neg_sub (q * C.orbitB δ x), ← C.sum_normal, orbitB]
    have := h1 x hx
    field_simp
    ring
  · intro x hx
    refine ((C.T_deriv' 0 hx).div (C.γ_deriv 0 x hx) (h0 x hx)).congr_deriv ?_
    rw [← C.sum_normal, orbitA]
    set k := ∑ j, ((![p, q, 0] j : ℕ) : ℝ) * C.normal j x / C.γ j x
    have := h0 x hx
    field_simp
    linear_combination -(k * C.normal 0 x * C.γ 0 x) * hδ
  · intro x hx
    refine ((C.T_deriv' 1 hx).div (C.γ_deriv 1 x hx) (h1 x hx)).congr_deriv ?_
    rw [← neg_sub (q * C.orbitB δ x), ← C.sum_normal, orbitB]
    set k := ∑ j, ((![p, q, 0] j : ℕ) : ℝ) * C.normal j x / C.γ j x
    have := h1 x hx
    field_simp
    linear_combination -(k * C.normal 1 x * C.γ 1 x) * hδ
  · intro x hx
    refine (C.V_deriv x hx).congr_deriv ?_
    simp only [Fin.sum_univ_three, Matrix.cons_val, Nat.cast_zero, zero_mul, zero_div, add_zero]
    ring
  · exact C.V_pos
  · intro x hx
    have h := C.frame x hx 0 1
    rw [C.nu_mul_nu hx, ite_eq_right (by decide)] at h
    have e0 := h0 x hx
    have e1 := h1 x hx
    simp only [orbitA, orbitB]
    field_simp
    linear_combination -(C.normal 0 x * C.normal 1 x) * hδ - h

/-- The height of the curve in terms of its curvatures. -/
theorem height (hp : p ≠ 0) (hq : q ≠ 0) {s : ℝ} (hs : s ∈ Ioo 0 L) :
    δ * C.γ 2 s = C.γ 0 s * C.γ 1 s *
      (C.T 0 s / C.γ 0 s * C.orbitB δ s + C.T 1 s / C.γ 1 s * C.orbitA δ s) := by
  obtain ⟨_, h2, h3⟩ := C.rows hs
  have e0 := (C.pos 0 (by simpa using hp) s hs).ne'
  have e1 := (C.pos 1 (by simpa using hq) s hs).ne'
  simp only [orbitA, orbitB, normal, Matrix.cons_val]
  field_simp
  linear_combination -(δ * C.γ 2 s) * h2 + δ * C.T 2 s * h3

/-- A regular end: the curve meets one of the two axes transversally, away from the other axis and
from the equator. Every arc that comes from a smooth hypersurface other than the equator has regular
ends. -/
def RegularEnd (C : MinimalProfile ![p, q, 0] L) (e : ℝ) : Prop :=
  C.γ 2 e ≠ 0 ∧ ((C.γ 0 e = 0 ∧ C.T 0 e ≠ 0 ∧ C.γ 1 e ≠ 0) ∨
    (C.γ 1 e = 0 ∧ C.T 1 e ≠ 0 ∧ C.γ 0 e ≠ 0))

theorem tendsto_left_end {f : ℝ → ℝ} (hL : 0 < L) (h : ContinuousOn f (Icc 0 L)) :
    Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := by
  refine (h 0 (left_mem_Icc.2 hL.le)).tendsto.mono_left ?_
  rw [← nhdsWithin_Ioo_eq_nhdsGT hL]
  exact nhdsWithin_mono _ Ioo_subset_Icc_self

/-- **Behaviour at the axis `γ₀ = 0`.** The orbit curvatures have limits `a₀, b₀ > 0` with
`(1 + p) a₀ = q b₀`: the curvature of the profile curve and the orbit curvature agree there. -/
theorem limits_at_axis (hp : p ≠ 0) (hq : q ≠ 0) (hδ : δ ^ 2 = 1) (h0 : C.γ 0 0 = 0)
    (hT : C.T 0 0 ≠ 0) (h1 : C.γ 1 0 ≠ 0) (h2 : 0 < δ * C.γ 2 0) :
    ∃ b₀ > 0, Tendsto (C.orbitB δ) (𝓝[>] 0) (𝓝 b₀) ∧
      Tendsto (C.orbitA δ) (𝓝[>] 0) (𝓝 (q * b₀ / (1 + p))) := by
  have hL := C.L_pos
  have H := C.curvatureSystem hp hq hδ
  have hγ : ∀ s ∈ Ioo 0 L, 0 < C.γ 0 s := C.pos 0 (by simpa using hp)
  have hγ1 : ∀ s ∈ Ioo 0 L, 0 < C.γ 1 s := C.pos 1 (by simpa using hq)
  have hIoo : Ioo 0 L ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hL
  -- the curve leaves the axis
  have hTpos : 0 < C.T 0 0 := by
    by_contra! h
    have hneg : C.T 0 0 < 0 := lt_of_le_of_ne h hT
    have hev := (tendsto_left_end hL (C.T_cont 0)).eventually (eventually_lt_nhds hneg)
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hev.and hIoo)
    set d := min (u / 2) (L / 2) with hd
    have hu0 : (0 : ℝ) < u := hu
    have hd0 : 0 < d := lt_min (by linarith) (by linarith)
    have hdL : d < L := (min_le_right _ _).trans_lt (by linarith)
    have hdu : d < u := (min_le_left _ _).trans_lt (by linarith)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (C.γ 0) (C.T 0) hd0
      ((C.γ_cont 0).mono (Icc_subset_Icc_right hdL.le))
      fun x hx => C.γ_deriv 0 x ⟨hx.1, hx.2.trans hdL⟩
    have hcneg : C.T 0 c < 0 := (hsub ⟨hc.1, hc.2.trans hdu⟩).1
    rw [hslope, h0, sub_zero, sub_zero] at hcneg
    exact absurd (div_pos (hγ d ⟨hd0, hdL⟩) hd0) (not_lt.2 hcneg.le)
  have hγ1pos : 0 < C.γ 1 0 := by
    refine lt_of_le_of_ne (ge_of_tendsto (tendsto_left_end hL (C.γ_cont 1)) ?_) (Ne.symm h1)
    filter_upwards [hIoo] with x hx using (hγ1 x hx).le
  have hn : ∀ i, Tendsto (C.normal i) (𝓝[>] 0) (𝓝 (C.normal i 0)) := fun i =>
    tendsto_left_end hL (C.normal_cont i)
  have hBlim : Tendsto (C.orbitB δ) (𝓝[>] 0) (𝓝 (C.orbitB δ 0)) :=
    ((hn 1).const_mul δ).div (tendsto_left_end hL (C.γ_cont 1)) h1
  have hB0 : 0 < C.orbitB δ 0 := by
    have e : C.orbitB δ 0 = δ * C.γ 2 0 * C.T 0 0 / C.γ 1 0 := by
      simp only [orbitB, normal, Matrix.cons_val, h0]
      ring
    rw [e]
    positivity
  refine ⟨_, hB0, hBlim, ?_⟩
  -- l'Hôpital for `γ₀^(p+1) a / γ₀^(p+1)`
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (((tendsto_left_end hL (C.T_cont 0)).eventually (eventually_gt_nhds hTpos)).and hIoo)
  have hp1 : (0 : ℝ) < 1 + p := by positivity
  have hg0 : Tendsto (fun s => C.γ 0 s ^ (p + 1)) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_left_end hL (C.γ_cont 0)).pow (p + 1)
    rwa [h0, zero_pow (by simp)] at h
  have hf0 : Tendsto (fun s => C.γ 0 s ^ (p + 1) * C.orbitA δ s) (𝓝[>] 0) (𝓝 0) := by
    have h := ((tendsto_left_end hL (C.γ_cont 0)).pow p).mul ((hn 0).const_mul δ).neg
    rw [h0, zero_pow hp, zero_mul] at h
    refine h.congr' ?_
    filter_upwards [hIoo] with s hs
    have := (hγ s hs).ne'
    rw [orbitA]
    field_simp
    ring
  have hpow : ∀ s ∈ Ioo 0 u, HasDerivAt (fun s => C.γ 0 s ^ (p + 1))
      ((1 + p) * C.γ 0 s ^ p * C.T 0 s) s := fun s hs =>
    ((C.γ_deriv 0 s (hsub hs).2).fun_pow (p + 1)).congr_deriv (by
      rw [Nat.add_sub_cancel]
      push_cast
      ring)
  have hquot := HasDerivAt.lhopital_zero_right_on_Ioo (l := 𝓝 (q * C.orbitB δ 0 / (1 + p)))
    (f := fun s => C.γ 0 s ^ (p + 1) * C.orbitA δ s)
    (f' := fun s => q * C.orbitB δ s * (C.γ 0 s ^ p * C.T 0 s))
    (g := fun s => C.γ 0 s ^ (p + 1)) (g' := fun s => (1 + p) * C.γ 0 s ^ p * C.T 0 s) hu
    (fun s hs => by
      refine ((hpow s hs).mul (H.a_deriv s (hsub hs).2)).congr_deriv ?_
      have := (hγ s (hsub hs).2).ne'
      field_simp
      ring)
    hpow
    (fun s hs => (mul_pos (mul_pos hp1 (pow_pos (hγ s (hsub hs).2) p)) (hsub hs).1).ne')
    hf0 hg0
    (by
      refine ((hBlim.const_mul (q : ℝ)).div_const (1 + p)).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hu] with s hs
      have e1 := (pow_pos (hγ s (hsub hs).2) p).ne'
      have e2 := (hsub hs).1.ne'
      have e3 := hp1.ne'
      field_simp)
  refine hquot.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hu] with s hs
  have := (pow_pos (hγ s (hsub hs).2) (p + 1)).ne'
  field_simp

/-- **Regular ends.** At a regular end the orbit curvatures have positive limits, and their ratio is
one of the two extreme values that pinching allows. -/
theorem limits_at_regular_end (hp : p ≠ 0) (hq : q ≠ 0) (hδ : δ ^ 2 = 1) (h : C.RegularEnd 0)
    (hz : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < δ * C.γ 2 s) :
    ∃ a₀ > 0, ∃ b₀ > 0, Tendsto (C.orbitA δ) (𝓝[>] 0) (𝓝 a₀) ∧
      Tendsto (C.orbitB δ) (𝓝[>] 0) (𝓝 b₀) ∧
      (q : ℝ) / (1 + p) ≤ a₀ / b₀ ∧ (p : ℝ) / (1 + q) ≤ b₀ / a₀ := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
  have hz0 : 0 < δ * C.γ 2 0 := by
    have hδ0 : δ ≠ 0 := fun h0 => by simp [h0] at hδ
    refine lt_of_le_of_ne ?_ (mul_ne_zero hδ0 h.1).symm
    exact ge_of_tendsto ((tendsto_left_end C.L_pos (C.γ_cont 2)).const_mul δ)
      (hz.mono fun s hs => hs.le)
  rcases h.2 with ⟨h0, hT, h1⟩ | ⟨h1, hT, h0⟩
  · obtain ⟨b₀, hb₀, hB, hA⟩ := C.limits_at_axis hp hq hδ h0 hT h1 hz0
    refine ⟨q * b₀ / (1 + p), by positivity, b₀, hb₀, hA, hB, ?_, ?_⟩
    · rw [div_div, mul_div_mul_right _ _ hb₀.ne']
    · rw [div_le_div_iff₀ (by positivity) (by positivity), mul_div_assoc',
        div_le_iff₀ (by positivity)]
      nlinarith [mul_pos hp0 hq0, mul_pos (mul_pos hp0 hq0) hb₀, mul_pos hp0 hb₀, mul_pos hq0 hb₀]
  · obtain ⟨a₀, ha₀, hA, hB⟩ := C.exchange.limits_at_axis (δ := δ) hq hp hδ h1 hT h0 hz0
    simp only [funext C.exchange_orbitA, funext C.exchange_orbitB] at hA hB
    refine ⟨a₀, ha₀, p * a₀ / (1 + q), by positivity, hA, hB, ?_, ?_⟩
    · rw [div_le_div_iff₀ (by positivity) (by positivity), mul_div_assoc',
        div_le_iff₀ (by positivity)]
      nlinarith [mul_pos hp0 hq0, mul_pos (mul_pos hp0 hq0) ha₀, mul_pos hp0 ha₀, mul_pos hq0 ha₀]
    · rw [div_div, mul_div_mul_right _ _ ha₀.ne']

/-- One of the two unit normals makes the height positive at the start of the curve. -/
theorem exists_orientation (hz : ChangesSignOnce L (C.γ 2)) : ∃ δ c : ℝ, δ ^ 2 = 1 ∧ c ∈ Ioo 0 L ∧
    (∀ s ∈ Ioo 0 c, 0 < δ * C.γ 2 s) ∧ ∀ s ∈ Ioo c L, 0 < -δ * C.γ 2 s := by
  obtain ⟨c, hc, hsign⟩ := hz
  obtain ⟨s₀, hs₀⟩ := nonempty_Ioo.2 hc.1
  obtain ⟨t₀, ht₀⟩ := nonempty_Ioo.2 hc.2
  rcases lt_or_ge (C.γ 2 t₀) 0 with h | h
  · refine ⟨1, c, one_pow 2, hc, fun s hs => ?_, fun s hs => ?_⟩
    · rw [one_mul]
      exact pos_of_mul_neg_left (hsign s hs t₀ ht₀) h.le
    · have h1 : 0 < C.γ 2 s₀ := pos_of_mul_neg_left (hsign s₀ hs₀ t₀ ht₀) h.le
      have h2 : C.γ 2 s < 0 := neg_of_mul_neg_right (hsign s₀ hs₀ s hs) h1.le
      linarith
  · refine ⟨-1, c, by norm_num, hc, fun s hs => ?_, fun s hs => ?_⟩
    · have h1 : C.γ 2 s < 0 := neg_of_mul_neg_left (hsign s hs t₀ ht₀) h
      linarith
    · have h1 : C.γ 2 s₀ < 0 := neg_of_mul_neg_left (hsign s₀ hs₀ t₀ ht₀) h
      have h2 : 0 < C.γ 2 s := by
        by_contra! h3
        exact absurd (hsign s₀ hs₀ s hs) (not_lt.2 (mul_nonneg_of_nonpos_of_nonpos h1.le h3))
      linarith

/-- **Embedded arcs are pinched**, in terms of the orbit curvatures `a = -ν₀/γ₀` and `b = ν₁/γ₁`:
`a, b > 0` and `-b ≤ κ ≤ a` with `κ = q b - p a`. -/
theorem pinched_of_orientation (hp : p ≠ 0) (hq : q ≠ 0) (h0 : C.RegularEnd 0)
    (hL : C.RegularEnd L) {c : ℝ} (hδ : δ ^ 2 = 1) (hc : c ∈ Ioo 0 L)
    (hup : ∀ s ∈ Ioo 0 c, 0 < δ * C.γ 2 s) (hdown : ∀ s ∈ Ioo c L, 0 < -δ * C.γ 2 s) :
    ∀ s ∈ Ioo 0 L, 0 < C.orbitA δ s ∧ 0 < C.orbitB δ s ∧
      q * C.orbitB δ s - p * C.orbitA δ s ≤ C.orbitA δ s ∧
      p * C.orbitA δ s - q * C.orbitB δ s ≤ C.orbitB δ s := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
  have hLpos := C.L_pos
  have hδ' : (-δ) ^ 2 = 1 := by rw [neg_sq, hδ]
  have H := C.curvatureSystem hp hq hδ
  have Hr := C.reverse.curvatureSystem hp hq hδ'
  -- the two ends
  obtain ⟨a₀, ha₀, b₀, hb₀, hA0, hB0, hr0, hr0'⟩ := C.limits_at_regular_end hp hq hδ h0 (by
    filter_upwards [Ioo_mem_nhdsGT hc.1] with s hs using hup s hs)
  have hrev : C.reverse.RegularEnd 0 := by
    simpa [RegularEnd, reverse] using hL
  obtain ⟨a₁, ha₁, b₁, hb₁, hA1, hB1, hr1, hr1'⟩ := C.reverse.limits_at_regular_end hp hq hδ' hrev
    (by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hc.2)] with s hs
      exact hdown (L - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  -- positivity on both sides of the equator
  have hposL : ∀ s ∈ Ioo 0 c, 0 < C.orbitA δ s ∧ 0 < C.orbitB δ s := by
    refine H.pos_of_height hp0 hq0 hc.2.le (fun s hs => ?_)
      ((hA0.eventually (eventually_gt_nhds ha₀)).and (hB0.eventually (eventually_gt_nhds hb₀)))
    have hsL : s ∈ Ioo 0 L := ⟨hs.1, hs.2.trans hc.2⟩
    have h := hup s hs
    rw [C.height hp hq hsL] at h
    exact pos_of_mul_pos_right h
      (mul_pos (C.pos 0 (by simpa using hp) s hsL) (C.pos 1 (by simpa using hq) s hsL)).le
  have hposR : ∀ s ∈ Ioo c L, 0 < C.orbitA δ s ∧ 0 < C.orbitB δ s := by
    have h := Hr.pos_of_height hp0 hq0 (c := L - c) (by linarith [hc.1]) (fun s hs => ?_)
      ((hA1.eventually (eventually_gt_nhds ha₁)).and (hB1.eventually (eventually_gt_nhds hb₁)))
    · intro s hs
      have := h (L - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      rwa [C.reverse_orbitA, C.reverse_orbitB, sub_sub_cancel] at this
    · have hsL : s ∈ Ioo 0 L := ⟨hs.1, by linarith [hs.2, hc.1]⟩
      have h : 0 < -δ * C.reverse.γ 2 s :=
        hdown (L - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      rw [C.reverse.height hp hq hsL] at h
      exact pos_of_mul_pos_right h (mul_pos (C.reverse.pos 0 (by simpa using hp) s hsL)
        (C.reverse.pos 1 (by simpa using hq) s hsL)).le
  -- and at the crossing point, by the strong maximum principle
  have hnn : ∀ f : ℝ → ℝ, ContinuousAt f c → (∀ s ∈ Ioo 0 c, 0 < f s) → 0 ≤ f c := by
    intro f hf hpos
    refine ge_of_tendsto (hf.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio c))) ?_
    filter_upwards [Ioo_mem_nhdsLT hc.1] with s hs using (hpos s hs).le
  have hAc := hnn _ (H.a_deriv c hc).continuousAt fun s hs => (hposL s hs).1
  have hBc := hnn _ (H.b_deriv c hc).continuousAt fun s hs => (hposL s hs).2
  have hAnn : ∀ s ∈ Ioo 0 L, 0 ≤ C.orbitA δ s := fun s hs => by
    rcases lt_trichotomy s c with h | rfl | h
    exacts [(hposL s ⟨hs.1, h⟩).1.le, hAc, (hposR s ⟨h, hs.2⟩).1.le]
  have hBnn : ∀ s ∈ Ioo 0 L, 0 ≤ C.orbitB δ s := fun s hs => by
    rcases lt_trichotomy s c with h | rfl | h
    exacts [(hposL s ⟨hs.1, h⟩).2.le, hBc, (hposR s ⟨h, hs.2⟩).2.le]
  obtain ⟨d, hcd, hdL⟩ := exists_between hc.2
  have hsub : Icc c d ⊆ Ioo 0 L := fun x hx => ⟨hc.1.trans_le hx.1, hx.2.trans_lt hdL⟩
  have hAc' : 0 < C.orbitA δ c := by
    refine lt_of_le_of_ne hAc fun h => ?_
    obtain ⟨e, he, hz⟩ :=
      H.eq_zero_right hp0 hq0 hcd hsub hAnn (fun x hx => hBnn x (hsub hx)) h.symm
    exact (hposR e ⟨he.1, he.2.trans_lt hdL⟩).1.ne' (hz e (right_mem_Icc.2 he.1.le))
  have hBc' : 0 < C.orbitB δ c := by
    refine lt_of_le_of_ne hBc fun h => ?_
    obtain ⟨e, he, hz⟩ :=
      H.swap.eq_zero_right hq0 hp0 hcd hsub hBnn (fun x hx => hAnn x (hsub hx)) h.symm
    exact (hposR e ⟨he.1, he.2.trans_lt hdL⟩).2.ne' (hz e (right_mem_Icc.2 he.1.le))
  have hA : ∀ s ∈ Ioo 0 L, 0 < C.orbitA δ s := fun s hs => by
    rcases lt_trichotomy s c with h | rfl | h
    exacts [(hposL s ⟨hs.1, h⟩).1, hAc', (hposR s ⟨h, hs.2⟩).1]
  have hB : ∀ s ∈ Ioo 0 L, 0 < C.orbitB δ s := fun s hs => by
    rcases lt_trichotomy s c with h | rfl | h
    exacts [(hposL s ⟨hs.1, h⟩).2, hBc', (hposR s ⟨h, hs.2⟩).2]
  -- limits of the ratios at the right end
  have hflip : Tendsto (fun s => L - s) (𝓝[<] L) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun s => L - s) (𝓝 L) (𝓝 (L - L)) :=
        (continuous_const.sub continuous_id).tendsto L
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs using sub_pos.2 hs
  have hA1' : Tendsto (C.orbitA δ) (𝓝[<] L) (𝓝 a₁) := by
    refine (hA1.comp hflip).congr fun s => ?_
    rw [Function.comp_apply, C.reverse_orbitA, sub_sub_cancel]
  have hB1' : Tendsto (C.orbitB δ) (𝓝[<] L) (𝓝 b₁) := by
    refine (hB1.comp hflip).congr fun s => ?_
    rw [Function.comp_apply, C.reverse_orbitB, sub_sub_cancel]
  exact fun s hs => ⟨hA s hs, hB s hs,
    H.umbilic_le hLpos hp0 hq0 hA hB (hA0.div hB0 hb₀.ne') hr0 (hA1'.div hB1' hb₁.ne') hr1 s hs,
    H.swap.umbilic_le hLpos hq0 hp0 hB hA (hB0.div hA0 ha₀.ne') hr0' (hB1'.div hA1' ha₁.ne')
      hr1' s hs⟩

/-- **Embedded arcs are pinched.** Let `Σ` be a minimal hypersurface with symmetry
`O(p+1) × O(q+1)`, `p, q ≥ 1`, whose profile curve is an arc with regular ends that crosses the
equator once. Then at every point the principal curvature along the profile curve lies between the
two orbit curvatures `-ν₀/γ₀` and `-ν₁/γ₁`. The statement does not depend on the choice of the
normal. -/
theorem pinched_of_arc (hp : p ≠ 0) (hq : q ≠ 0) (h0 : C.RegularEnd 0) (hL : C.RegularEnd L)
    (hz : ChangesSignOnce L (C.γ 2)) : ∀ s ∈ Ioo 0 L,
    (C.curvature s - -C.ν 0 s / C.γ 0 s) * (C.curvature s - -C.ν 1 s / C.γ 1 s) ≤ 0 := by
  obtain ⟨δ, c, hδ, hc, hup, hdown⟩ := C.exists_orientation hz
  have h := C.pinched_of_orientation hp hq h0 hL hδ hc hup hdown
  intro s hs
  obtain ⟨_, _, h1, h2⟩ := h s hs
  have e0 := (C.pos 0 (by simpa using hp) s hs).ne'
  have e1 := (C.pos 1 (by simpa using hq) s hs).ne'
  have n00 := C.nu_mul_nu hs 0 0
  have n01 := C.nu_mul_nu hs 0 1
  have n11 := C.nu_mul_nu hs 1 1
  have key : (C.curvature s - -C.ν 0 s / C.γ 0 s) * (C.curvature s - -C.ν 1 s / C.γ 1 s)
      = -((C.orbitA δ s - (q * C.orbitB δ s - p * C.orbitA δ s)) *
        (C.orbitB δ s - (p * C.orbitA δ s - q * C.orbitB δ s))) := by
    simp only [curvature, Fin.sum_univ_three, orbitA, orbitB, Matrix.cons_val, Nat.cast_zero,
      zero_mul, zero_div, add_zero]
    field_simp
    linear_combination
      (p * (1 + p) * C.γ 1 s ^ 2) * n00 + (q * (1 + q) * C.γ 0 s ^ 2) * n11
        + ((1 + p) * (1 + q) + p * q) * C.γ 0 s * C.γ 1 s * n01
        - (p * (1 + p) * C.γ 1 s ^ 2 * C.normal 0 s ^ 2
          + q * (1 + q) * C.γ 0 s ^ 2 * C.normal 1 s ^ 2
          + ((1 + p) * (1 + q) + p * q) * C.γ 0 s * C.γ 1 s * C.normal 0 s * C.normal 1 s) * hδ
  rw [key, neg_nonpos]
  exact mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)

end TwoFactors

end YauFirstEigenvalue.CohomogeneityOne.MinimalProfile
