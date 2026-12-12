module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Algebra.Order.IntermediateValue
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
  push_neg at hcon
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
theorem hersch_balancing (hB : BrouwerProperty E) {Σ' : Type*} (Φ : Σ' → E)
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
theorem hersch_balancing_real {Σ' : Type*} (Φ : Σ' → ℝ) (hΦ : ∀ p, ‖Φ p‖ = 1) (C : ℝ → ℝ)
    (hC_cont : ContinuousOn C (closedBall 0 1)) (hC_bdry : ∀ a, ‖a‖ = 1 → C a = a) :
    ∃ a ∈ closedBall (0 : ℝ) 1, C a = 0 ∧ ‖a‖ < 1 ∧ ∀ p, ‖mobius a (Φ p)‖ = 1 :=
  hersch_balancing brouwerProperty_real Φ hΦ C hC_cont hC_bdry

end YauFirstEigenvalue.Inequalities.Hersch
