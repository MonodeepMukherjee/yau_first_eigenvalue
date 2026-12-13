module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Tactic

/-!
# Hersch (1970) / Yang–Yau (1980) Möbius balancing

The balancing step chooses a conformal transformation `g` of `Sᴺ` so that the
center of mass `∫ (g ∘ Φ) dμ` vanishes. It splits into three parts:

1. **Möbius dilations preserve the sphere** (`norm_mobius`). For `‖a‖ < 1`,
   `φₐ(x) = ((1 - |a|²) x + 2(1 + ⟨a,x⟩) a) / (1 + 2⟨a,x⟩ + |a|²)` maps the unit sphere to
   itself, and `φ₀ = id`. Proved here by real inner-product algebra.
2. **Topological step** (`exists_balanced_of_brouwer`). A center-of-mass map `C` that is
   continuous on the closed unit ball and equals the identity on the boundary sphere has a zero.
   This is proved from the Brouwer fixed-point property of the closed ball (`BrouwerProperty`).
3. **Analytic step.** For a measure without atoms, `a ↦ ∫ φₐ ∘ Φ dμ` extends continuously to
   the closed ball with boundary values `a ↦ a` (mass concentrates at `a`). This uses dominated
   convergence on a family of conformal maps and is **taken as a hypothesis**
   (`hC_cont`, `hC_bdry` below).

Mathlib does not yet contain Brouwer's theorem in dimension `≥ 2`, so `BrouwerProperty` is an
explicit hypothesis there. In dimension one it is **proved** from the intermediate value
theorem (`brouwerProperty_real`), which makes the one-dimensional balancing unconditional
apart from the analytic step.
-/

@[expose] public section

namespace YauFirstEigenvalue.Inequalities.Hersch

open Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- The conformal (Möbius) dilation of the unit sphere with center `a`, `‖a‖ < 1`. -/
noncomputable def mobius (a x : E) : E :=
  (1 + 2 * ⟪a, x⟫ + ‖a‖ ^ 2)⁻¹ • ((1 - ‖a‖ ^ 2) • x + (2 * (1 + ⟪a, x⟫)) • a)

theorem mobius_zero (x : E) : mobius 0 x = x := by
  simp [mobius]

/-- The denominator `1 + 2⟨a,x⟩ + |a|²` is positive on the unit sphere when `‖a‖ < 1`. -/
theorem mobius_denom_pos {a x : E} (ha : ‖a‖ < 1) (hx : ‖x‖ = 1) :
    0 < 1 + 2 * ⟪a, x⟫ + ‖a‖ ^ 2 := by
  have h1 : |⟪a, x⟫| ≤ ‖a‖ * ‖x‖ := abs_real_inner_le_norm a x
  rw [hx, mul_one] at h1
  have h2 := neg_abs_le ⟪a, x⟫
  have h0 := norm_nonneg a
  nlinarith

/-- **Möbius dilations preserve the unit sphere.** -/
theorem norm_mobius {a x : E} (ha : ‖a‖ < 1) (hx : ‖x‖ = 1) : ‖mobius a x‖ = 1 := by
  have hD := mobius_denom_pos ha hx
  set s := ⟪a, x⟫
  set r := ‖a‖ ^ 2
  have hnum : ‖(1 - r) • x + (2 * (1 + s)) • a‖ ^ 2 = (1 + 2 * s + r) ^ 2 := by
    rw [@norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm, hx]
    simp only [Real.norm_eq_abs]
    rw [mul_pow, mul_pow, sq_abs, sq_abs]
    change (1 - r) ^ 2 * 1 ^ 2 + 2 * ((1 - r) * (2 * (1 + s) * s)) + (2 * (1 + s)) ^ 2 * r = _
    ring
  have hnn : 0 ≤ ‖(1 - r) • x + (2 * (1 + s)) • a‖ := norm_nonneg _
  have hn : ‖(1 - r) • x + (2 * (1 + s)) • a‖ = 1 + 2 * s + r := by
    have := (pow_left_inj₀ hnn hD.le two_ne_zero).mp hnum
    exact this
  unfold mobius
  rw [norm_smul, hn, Real.norm_eq_abs, abs_inv, abs_of_pos hD]
  exact inv_mul_cancel₀ hD.ne'

/-- The Brouwer fixed-point property of the closed unit ball of `E`. -/
def BrouwerProperty (E : Type*) [NormedAddCommGroup E] : Prop :=
  ∀ f : E → E, ContinuousOn f (closedBall 0 1) → Set.MapsTo f (closedBall 0 1) (closedBall 0 1) →
    ∃ x ∈ closedBall (0 : E) 1, f x = x

/-- **Brouwer in dimension one**, from the intermediate value theorem. -/
theorem brouwerProperty_real : BrouwerProperty ℝ := by
  intro f hf hmaps
  have hI : closedBall (0 : ℝ) 1 = Set.Icc (-1) 1 := by
    rw [Real.closedBall_eq_Icc]; norm_num
  rw [hI] at hf hmaps ⊢
  have hg : ContinuousOn (fun x => f x - x) (Set.Icc (-1) 1) := hf.sub continuousOn_id
  have ha := hmaps (Set.left_mem_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1))
  have hb := hmaps (Set.right_mem_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1))
  have h0 : (0 : ℝ) ∈ Set.Icc (f 1 - 1) (f (-1) - -1) :=
    ⟨by linarith [hb.2], by linarith [ha.1]⟩
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ 1) hg h0
  exact ⟨c, hc, by simpa [sub_eq_zero] using hc0⟩

/-- **Topological balancing step.** If `C` is continuous on the closed unit ball and is the
identity on the unit sphere, then `C` vanishes somewhere in the ball, given Brouwer. -/
theorem exists_zero_of_brouwer (hB : BrouwerProperty E) (C : E → E)
    (hC_cont : ContinuousOn C (closedBall 0 1)) (hC_bdry : ∀ a, ‖a‖ = 1 → C a = a) :
    ∃ a ∈ closedBall (0 : E) 1, C a = 0 := by
  by_contra hcon
  push Not at hcon
  set f : E → E := fun a => -(‖C a‖⁻¹ • C a)
  have hnz : ∀ a ∈ closedBall (0 : E) 1, ‖C a‖ ≠ 0 := fun a ha => norm_ne_zero_iff.mpr (hcon a ha)
  have hf_cont : ContinuousOn f (closedBall 0 1) :=
    ((hC_cont.norm.inv₀ hnz).smul hC_cont).neg
  have hf_norm : ∀ a ∈ closedBall (0 : E) 1, ‖f a‖ = 1 := by
    intro a ha
    simp only [f, norm_neg, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (hnz a ha)
  have hmaps : Set.MapsTo f (closedBall 0 1) (closedBall 0 1) := by
    intro a ha; simp [mem_closedBall, dist_zero_right, hf_norm a ha]
  obtain ⟨a, ha, hfa⟩ := hB f hf_cont hmaps
  have hna : ‖a‖ = 1 := by rw [← hfa]; exact hf_norm a ha
  have hCa := hC_bdry a hna
  have : a = -a := by
    conv_lhs => rw [← hfa]
    simp only [f, hCa, hna, inv_one, one_smul]
  have h2 : (2 : ℝ) • a = 0 := by rw [two_smul]; nth_rewrite 1 [this]; exact neg_add_cancel a
  have : a = 0 := by
    rcases smul_eq_zero.mp h2 with h | h
    · norm_num at h
    · exact h
  rw [this, norm_zero] at hna
  exact zero_ne_one hna

/-- **Hersch–Yang–Yau balancing (reduction to Brouwer).** Let `Φ : Σ → S` be any map into the
unit sphere of `E`, and let `C a` be the center of mass of `φₐ ∘ Φ` for `‖a‖ < 1`. Assume the
analytic step: `C` extends continuously to the closed ball with `C a = a` on the boundary (this
is where the measure must have no atoms). Then some Möbius dilation balances `Φ`: if the zero
`a` is interior, `C a = ∫ φₐ ∘ Φ = 0`, and each balanced map still lands on the sphere. -/
theorem hersch_balancing (hB : BrouwerProperty E) {S : Type*} (Φ : S → E)
    (hΦ : ∀ p, ‖Φ p‖ = 1) (C : E → E)
    (hC_cont : ContinuousOn C (closedBall 0 1)) (hC_bdry : ∀ a, ‖a‖ = 1 → C a = a) :
    ∃ a ∈ closedBall (0 : E) 1, C a = 0 ∧ ‖a‖ < 1 ∧ ∀ p, ‖mobius a (Φ p)‖ = 1 := by
  obtain ⟨a, ha, hCa⟩ := exists_zero_of_brouwer hB C hC_cont hC_bdry
  have hlt : ‖a‖ < 1 := by
    rcases (mem_closedBall_zero_iff.mp ha).lt_or_eq with h | h
    · exact h
    · exfalso
      rw [hC_bdry a h] at hCa
      rw [hCa, norm_zero] at h
      exact zero_ne_one h
  exact ⟨a, ha, hCa, hlt, fun p => norm_mobius hlt (hΦ p)⟩

/-- **One-dimensional balancing, unconditional on Brouwer.** -/
theorem hersch_balancing_real {S : Type*} (Φ : S → ℝ) (hΦ : ∀ p, ‖Φ p‖ = 1) (C : ℝ → ℝ)
    (hC_cont : ContinuousOn C (closedBall 0 1)) (hC_bdry : ∀ a, ‖a‖ = 1 → C a = a) :
    ∃ a ∈ closedBall (0 : ℝ) 1, C a = 0 ∧ ‖a‖ < 1 ∧ ∀ p, ‖mobius a (Φ p)‖ = 1 :=
  hersch_balancing brouwerProperty_real Φ hΦ C hC_cont hC_bdry

/-! ### Quantitative denominator bound and uniform norm bound -/

/-- Quantitative form: `1 + 2⟨a,x⟩ + |a|² ≥ (1 - |a|)²` on the unit sphere. -/
theorem mobius_denom_ge {a x : E} (hx : ‖x‖ = 1) :
    (1 - ‖a‖) ^ 2 ≤ 1 + 2 * ⟪a, x⟫ + ‖a‖ ^ 2 := by
  have h1 : |⟪a, x⟫| ≤ ‖a‖ * ‖x‖ := abs_real_inner_le_norm a x
  rw [hx, mul_one] at h1
  have h2 := neg_abs_le ⟪a, x⟫
  nlinarith

theorem sq_one_sub_norm_pos {a : E} (ha : ‖a‖ < 1) : 0 < (1 - ‖a‖) ^ 2 := by
  have : 0 < 1 - ‖a‖ := by linarith
  positivity

/-- Uniform bound `‖φₐ(x)‖ ≤ 1` on the unit sphere. -/
theorem norm_mobius_le_one {a x : E} (ha : ‖a‖ < 1) (hx : ‖x‖ = 1) : ‖mobius a x‖ ≤ 1 :=
  (norm_mobius ha hx).le

/-! ### Continuity of `φ` in the center -/

theorem continuousAt_mobius_left {a x : E} (h : 1 + 2 * ⟪a, x⟫ + ‖a‖ ^ 2 ≠ 0) :
    ContinuousAt (fun b => mobius b x) a := by
  unfold mobius
  refine ContinuousAt.smul (ContinuousAt.inv₀ ?_ h) ?_ <;> fun_prop

/-- At a boundary center `y` the dilation collapses everything except `-y` to `y`. -/
theorem mobius_boundary {x y : E} (hy : ‖y‖ = 1) (hxy : 1 + ⟪y, x⟫ ≠ 0) : mobius y x = y := by
  unfold mobius
  rw [hy]
  have h2 : (1 + 2 * ⟪y, x⟫ + 1 ^ 2) = 2 * (1 + ⟪y, x⟫) := by ring
  rw [h2]
  simp only [one_pow, sub_self, zero_smul, zero_add, smul_smul]
  rw [inv_mul_cancel₀ (mul_ne_zero two_ne_zero hxy), one_smul]

theorem one_add_inner_pos {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : x ≠ -y) :
    0 < 1 + ⟪y, x⟫ := by
  have hne : y + x ≠ 0 := by
    intro h; apply hxy; rw [eq_neg_iff_add_eq_zero, add_comm]; exact h
  have hpos : 0 < ‖y + x‖ ^ 2 := by positivity
  rw [@norm_add_sq_real, hx, hy] at hpos
  linarith

/-! ### The analytic step: center of mass of a measure on the sphere

Let `μ` be a finite measure on `E` concentrated on the unit sphere. Its conformal center of mass
is `C a = ∫ φₐ dμ`. We prove that `C` is continuous on the open ball (dominated convergence with
bound `1`) and, if `μ` is a probability measure without atoms, that `C a → y` as `a → y` from
inside the ball, for every `y` on the sphere. The extension by the identity on the sphere then
discharges `hC_cont` and `hC_bdry` of `hersch_balancing`. -/

section Measure

open MeasureTheory Filter Topology

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

theorem measurable_mobius (a : E) : Measurable (mobius a) := by
  unfold mobius
  fun_prop

/-- The conformal center of mass `a ↦ ∫ φₐ dμ`. -/
noncomputable def centerOfMass (μ : Measure E) (a : E) : E := ∫ x, mobius a x ∂μ

theorem continuousOn_centerOfMass (μ : Measure E) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ = 1) : ContinuousOn (centerOfMass μ) (ball 0 1) := by
  refine continuousOn_of_dominated (bound := fun _ => 1)
    (fun a _ => (measurable_mobius a).aestronglyMeasurable) ?_ (integrable_const 1) ?_
  · intro a ha
    have ha' : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
    filter_upwards [hμ] with x hx using norm_mobius_le_one ha' hx
  · filter_upwards [hμ] with x hx
    intro a ha
    exact (continuousAt_mobius_left
      (mobius_denom_pos (mem_ball_zero_iff.mp ha) hx).ne').continuousWithinAt

/-- **Boundary behavior.** For an atomless probability measure on the sphere, `∫ φₐ dμ → y`
as `a → y` inside the ball. -/
theorem tendsto_centerOfMass_boundary (μ : Measure E) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ = 1) {y : E} (hy : ‖y‖ = 1) :
    Tendsto (centerOfMass μ) (𝓝[ball 0 1] y) (𝓝 y) := by
  have hint : ∫ _x, y ∂μ = y := by simp
  rw [show (𝓝 y) = 𝓝 (∫ _x, y ∂μ) by rw [hint]]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun a => (measurable_mobius a).aestronglyMeasurable) ?_
    (integrable_const 1) ?_
  · filter_upwards [self_mem_nhdsWithin] with a ha
    filter_upwards [hμ] with x hx using norm_mobius_le_one (mem_ball_zero_iff.mp ha) hx
  · have hne : ∀ᵐ x ∂μ, x ≠ -y := by
      have : ({-y} : Set E)ᶜ ∈ ae μ := compl_mem_ae_iff.mpr (measure_singleton _)
      filter_upwards [this] with x hx using hx
    filter_upwards [hμ, hne] with x hx hxy
    have hpos := one_add_inner_pos hx hy hxy
    have hD : 1 + 2 * ⟪y, x⟫ + ‖y‖ ^ 2 ≠ 0 := by rw [hy]; linarith
    have hc := (continuousAt_mobius_left hD).tendsto
    rw [mobius_boundary hy hpos.ne'] at hc
    exact hc.mono_left nhdsWithin_le_nhds

/-- The center of mass extended by the identity outside the open ball. -/
noncomputable def centerOfMassExt (μ : Measure E) (a : E) : E :=
  if ‖a‖ < 1 then centerOfMass μ a else a

theorem centerOfMassExt_bdry (μ : Measure E) (a : E) (ha : ‖a‖ = 1) :
    centerOfMassExt μ a = a := by
  simp [centerOfMassExt, ha]

/-- **Analytic step, discharged.** The extended center-of-mass map is continuous on the closed
ball for an atomless probability measure on the sphere. -/
theorem continuousOn_centerOfMassExt (μ : Measure E) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ = 1) : ContinuousOn (centerOfMassExt μ) (closedBall 0 1) := by
  intro a ha
  rcases (mem_closedBall_zero_iff.mp ha).lt_or_eq with h | h
  · have hb : ball (0 : E) 1 ∈ 𝓝 a := isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr h)
    have hc := (continuousOn_centerOfMass μ hμ).continuousAt hb
    refine (hc.congr ?_).continuousWithinAt
    filter_upwards [hb] with b hb'
    simp [centerOfMassExt, mem_ball_zero_iff.mp hb']
  · change Tendsto _ _ _
    rw [centerOfMassExt_bdry μ a h, ← ball_union_sphere, nhdsWithin_union]
    refine Tendsto.sup ?_ ?_
    · refine (tendsto_centerOfMass_boundary μ hμ h).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with b hb'
      simp [centerOfMassExt, mem_ball_zero_iff.mp hb']
    · refine (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with b hb'
      exact (centerOfMassExt_bdry μ b (mem_sphere_zero_iff_norm.mp hb')).symm

/-- **Hersch–Yang–Yau balancing for measures, analytic step discharged.** For an atomless
probability measure `μ` on the unit sphere, given Brouwer, some Möbius dilation with `‖a‖ < 1`
has vanishing center of mass `∫ φₐ dμ = 0`. -/
theorem hersch_balancing_measure (hB : BrouwerProperty E) (μ : Measure E)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (hμ : ∀ᵐ x ∂μ, ‖x‖ = 1) :
    ∃ a : E, ‖a‖ < 1 ∧ ∫ x, mobius a x ∂μ = 0 := by
  obtain ⟨a, ha, hCa⟩ := exists_zero_of_brouwer hB (centerOfMassExt μ)
    (continuousOn_centerOfMassExt μ hμ) (centerOfMassExt_bdry μ)
  have hlt : ‖a‖ < 1 := by
    rcases (mem_closedBall_zero_iff.mp ha).lt_or_eq with h | h
    · exact h
    · exfalso
      rw [centerOfMassExt_bdry μ a h] at hCa
      rw [hCa, norm_zero] at h
      exact zero_ne_one h
  refine ⟨a, hlt, ?_⟩
  have : centerOfMassExt μ a = ∫ x, mobius a x ∂μ := by
    simp [centerOfMassExt, centerOfMass, hlt]
  rw [← this, hCa]

/-- **One-dimensional measure balancing, fully unconditional.** -/
theorem hersch_balancing_measure_real (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ = 1) : ∃ a : ℝ, ‖a‖ < 1 ∧ ∫ x, mobius a x ∂μ = 0 :=
  hersch_balancing_measure brouwerProperty_real μ hμ

end Measure

end YauFirstEigenvalue.Inequalities.Hersch
