module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Tactic

/-!
# Balancing as an optimization problem on the Poincaré ball

A point `a` of the unit ball `B` (hyperbolic space) is a conformal motion of the unit sphere, with
conformal factor `s_a(x) = (1 - |a|²) / |x - a|²`. For a probability measure `m` on the sphere let
`F(a) = ∫ log s_a dm`, minus the mean Busemann function of `m`.

* `logFactor_le`: a sharp chord bound for `log s_a`. It is affine in `⟪a, x⟫`.
* `logConf_nonpos`: if `m` has barycentre `0`, then `F ≤ 0 = F(0)`: the origin is a global
  maximum.
* `balanced_iff_isMax`: the converse holds too. So "barycentre `0`" *is* "the origin maximizes `F`".
* `ae_antipodal_of_eq`: the maximum is attained elsewhere, at `a ≠ 0`, only if `m` lives on the two
  points `± a / |a|`.

For Yau's conjecture take for `m` the normalized Green measure of a nodal domain of an eigenfunction
with `λ < n` (`NodalBalance.NodalDomain`): its barycentre is `0`, so *every* nodal domain of a
counterexample has its conformal centre at the origin.
-/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace YauFirstEigenvalue.PoincareBall

/-- `log` of the conformal factor in terms of `r = |a|` and `t = ⟪a, x⟫`. -/
noncomputable def logFactor (r t : ℝ) : ℝ := Real.log ((1 - r ^ 2) / (1 + r ^ 2 - 2 * t))

theorem denom_pos {r t : ℝ} (hr : r < 1) (ht : t ≤ r) : 0 < 1 + r ^ 2 - 2 * t := by
  nlinarith [sq_pos_of_pos (sub_pos.2 hr)]

theorem num_pos {r : ℝ} (h0 : 0 ≤ r) (hr : r < 1) : 0 < 1 - r ^ 2 := by nlinarith

/-- The slope of the chord. -/
noncomputable def slope (r : ℝ) : ℝ := Real.log ((1 + r) / (1 - r)) / r

/-- **Chord bound**, strict in the interior. -/
theorem logFactor_lt {r t : ℝ} (h0 : 0 < r) (hr : r < 1) (h1 : -r < t) (h2 : t < r) :
    logFactor r t < slope r * t := by
  have hp : 0 < 1 + r := by linarith
  have hm : 0 < 1 - r := by linarith
  -- the denominator is a convex combination of `(1 + r)²` and `(1 - r)²`
  have hx : (1 + r) ^ 2 ∈ Ioi (0 : ℝ) := mem_Ioi.2 (by positivity)
  have hy : (1 - r) ^ 2 ∈ Ioi (0 : ℝ) := mem_Ioi.2 (by positivity)
  have hxy : (1 + r) ^ 2 ≠ (1 - r) ^ 2 := by
    intro h
    nlinarith
  have ha : 0 < (r - t) / (2 * r) := div_pos (by linarith) (by linarith)
  have hb : 0 < (r + t) / (2 * r) := div_pos (by linarith) (by linarith)
  have hab : (r - t) / (2 * r) + (r + t) / (2 * r) = 1 := by
    field_simp
    ring
  have hc := strictConcaveOn_log_Ioi.2 hx hy hxy ha hb hab
  have he : (r - t) / (2 * r) * (1 + r) ^ 2 + (r + t) / (2 * r) * (1 - r) ^ 2
      = 1 + r ^ 2 - 2 * t := by
    field_simp
    ring
  simp only [smul_eq_mul] at hc
  rw [he, Real.log_pow, Real.log_pow] at hc
  have hf : (1 - r ^ 2) = (1 - r) * (1 + r) := by ring
  rw [logFactor, slope, Real.log_div (num_pos h0.le hr).ne' (denom_pos hr h2.le).ne', hf,
    Real.log_mul hm.ne' hp.ne', Real.log_div hp.ne' hm.ne']
  have : (Real.log (1 + r) - Real.log (1 - r)) / r * t = Real.log (1 - r) + Real.log (1 + r) -
      ((r - t) / (2 * r) * ((2 : ℕ) * Real.log (1 + r)) +
        (r + t) / (2 * r) * ((2 : ℕ) * Real.log (1 - r))) := by
    push_cast
    field_simp
    ring
  linarith

/-- The chord bound on the closed interval; equality holds at both ends. -/
theorem logFactor_le {r t : ℝ} (h0 : 0 < r) (hr : r < 1) (h1 : -r ≤ t) (h2 : t ≤ r) :
    logFactor r t ≤ slope r * t := by
  have hp : 0 < 1 + r := by linarith
  have hm : 0 < 1 - r := by linarith
  rcases h1.eq_or_lt with rfl | h1
  · have e : (1 - r ^ 2) / (1 + r ^ 2 - 2 * -r) = ((1 + r) / (1 - r))⁻¹ := by
      rw [inv_div, show 1 + r ^ 2 - 2 * -r = (1 + r) * (1 + r) by ring,
        show 1 - r ^ 2 = (1 - r) * (1 + r) by ring, mul_div_mul_right _ _ hp.ne']
    rw [logFactor, slope, e, Real.log_inv]
    field_simp
    exact le_rfl
  rcases h2.eq_or_lt with rfl | h2
  · have e : (1 - t ^ 2) / (1 + t ^ 2 - 2 * t) = (1 + t) / (1 - t) := by
      rw [show 1 + t ^ 2 - 2 * t = (1 - t) * (1 - t) by ring,
        show 1 - t ^ 2 = (1 + t) * (1 - t) by ring, mul_div_mul_right _ _ hm.ne']
    rw [logFactor, slope, e]
    field_simp
    exact le_rfl
  · exact (logFactor_lt h0 hr h1 h2).le

/-- A lower bound with the exact first-order term, used for the converse. -/
theorem le_logFactor {r t : ℝ} (h0 : 0 ≤ r) (hr : r ^ 2 ≤ 1 / 2) (ht : t ≤ r) :
    2 * t - 3 * r ^ 2 ≤ logFactor r t := by
  have hr1 : r < 1 := by nlinarith
  have hn := num_pos h0 hr1
  have hd := denom_pos hr1 ht
  rw [logFactor, Real.log_div hn.ne' hd.ne']
  have a := Real.log_le_sub_one_of_pos hd
  have b := Real.log_le_sub_one_of_pos (inv_pos.2 hn)
  rw [Real.log_inv] at b
  have c : (1 - r ^ 2)⁻¹ - 1 ≤ 2 * r ^ 2 := by
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hn]
    nlinarith [sq_nonneg r]
  linarith

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace X]

/-- `log` of the conformal factor `(1 - |a|²) / |x - a|²`. -/
noncomputable def logConf (a x : E) : ℝ := Real.log ((1 - ‖a‖ ^ 2) / ‖x - a‖ ^ 2)

theorem logConf_eq {a x : E} (hx : ‖x‖ = 1) : logConf a x = logFactor ‖a‖ ⟪x, a⟫_ℝ := by
  rw [logConf, logFactor, norm_sub_sq_real, hx]
  congr 2
  ring

theorem abs_inner_le {a x : E} (hx : ‖x‖ = 1) : |⟪x, a⟫_ℝ| ≤ ‖a‖ := by
  simpa [hx] using abs_real_inner_le_norm x a

/-- `m` is a probability measure on `X`, mapped to the unit sphere by `x`. -/
structure SphereMeasure (m : Measure X) (x : X → E) : Prop where
  prob : IsProbabilityMeasure m
  meas : AEStronglyMeasurable x m
  norm_one : ∀ᵐ p ∂m, ‖x p‖ = 1

namespace SphereMeasure

variable {m : Measure X} {x : X → E}

theorem integrable_inner (h : SphereMeasure m x) (a : E) :
    Integrable (fun p => ⟪x p, a⟫_ℝ) m := by
  have := h.prob
  refine (MemLp.of_bound (p := 1) (h.meas.inner aestronglyMeasurable_const) ‖a‖
    ?_).integrable le_rfl
  filter_upwards [h.norm_one] with p hp using abs_inner_le hp

theorem integrable_logConf (h : SphereMeasure m x) {a : E} (ha : ‖a‖ < 1) :
    Integrable (fun p => logConf a (x p)) m := by
  have := h.prob
  have hm : AEStronglyMeasurable (fun p => logConf a (x p)) m := by
    have h1 : AEMeasurable (fun p => ‖x p - a‖) m :=
      (h.meas.sub aestronglyMeasurable_const).norm.aemeasurable
    exact (Real.measurable_log.comp_aemeasurable
      (aemeasurable_const.div (h1.pow_const 2))).aestronglyMeasurable
  have hn := num_pos (norm_nonneg a) ha
  have hq : 0 < (1 - ‖a‖) ^ 2 := pow_pos (sub_pos.2 ha) 2
  refine (MemLp.of_bound (p := 1) hm
    (|Real.log (1 - ‖a‖ ^ 2)| + (|Real.log ((1 - ‖a‖) ^ 2)| + |Real.log 4|))
    ?_).integrable le_rfl
  filter_upwards [h.norm_one] with p hp
  have ht := abs_le.1 (abs_inner_le (a := a) hp)
  have hd := denom_pos ha ht.2
  rw [logConf_eq hp, logFactor, Real.log_div hn.ne' hd.ne', Real.norm_eq_abs]
  refine (abs_sub _ _).trans (add_le_add le_rfl (abs_le.2 ⟨?_, ?_⟩))
  · have := Real.log_le_log hq (show (1 - ‖a‖) ^ 2 ≤ 1 + ‖a‖ ^ 2 - 2 * ⟪x p, a⟫_ℝ by
      nlinarith [ht.2])
    linarith [neg_abs_le (Real.log ((1 - ‖a‖) ^ 2)), abs_nonneg (Real.log 4)]
  · have := Real.log_le_log hd (show 1 + ‖a‖ ^ 2 - 2 * ⟪x p, a⟫_ℝ ≤ 4 by
      nlinarith [ht.1, norm_nonneg a])
    linarith [le_abs_self (Real.log 4), abs_nonneg (Real.log ((1 - ‖a‖) ^ 2))]

/-- **The origin is a global maximum** of `F(a) = ∫ log s_a` on the ball if `m` is balanced. -/
theorem logConf_nonpos (h : SphereMeasure m x) (hb : ∀ v, ∫ p, ⟪x p, v⟫_ℝ ∂m = 0) {a : E}
    (ha : ‖a‖ < 1) : ∫ p, logConf a (x p) ∂m ≤ 0 := by
  have := h.prob
  rcases eq_or_ne a 0 with rfl | h0
  · refine (integral_eq_zero_of_ae ?_).le
    filter_upwards [h.norm_one] with p hp
    simp [logConf, hp]
  calc ∫ p, logConf a (x p) ∂m ≤ ∫ p, slope ‖a‖ * ⟪x p, a⟫_ℝ ∂m := by
        refine integral_mono_ae (h.integrable_logConf ha) ((h.integrable_inner a).const_mul _) ?_
        filter_upwards [h.norm_one] with p hp
        have ht := abs_le.1 (abs_inner_le (a := a) hp)
        rw [logConf_eq hp]
        exact logFactor_le (norm_pos_iff.2 h0) ha ht.1 ht.2
    _ = 0 := by rw [integral_const_mul, hb, mul_zero]

/-- **Balancing is an optimization problem.** The barycentre of `m` is `0` iff the origin maximizes
`F` over the Poincaré ball. -/
theorem balanced_iff_isMax (h : SphereMeasure m x) :
    (∀ v, ∫ p, ⟪x p, v⟫_ℝ ∂m = 0) ↔ ∀ a : E, ‖a‖ < 1 → ∫ p, logConf a (x p) ∂m ≤ 0 := by
  have := h.prob
  refine ⟨fun hb a ha => h.logConf_nonpos hb ha, fun hF => ?_⟩
  -- it suffices to exclude a positive first-order term
  have key : ∀ v, ∫ p, ⟪x p, v⟫_ℝ ∂m ≤ 0 := by
    intro v
    by_contra! hv
    set c := ∫ p, ⟪x p, v⟫_ℝ ∂m with hc
    have hN : 0 < 1 + ‖v‖ ^ 2 := by positivity
    -- move by `e • v` with `e` small
    obtain ⟨e, he0, he1, he2⟩ : ∃ e : ℝ, 0 < e ∧ e * ‖v‖ ^ 2 * 3 < 2 * c ∧
        (e * ‖v‖) ^ 2 ≤ 1 / 2 := by
      refine ⟨min (c / (3 * (1 + ‖v‖ ^ 2))) (1 / (2 * (1 + ‖v‖ ^ 2))), by positivity, ?_, ?_⟩
      · have h1 := min_le_left (c / (3 * (1 + ‖v‖ ^ 2))) (1 / (2 * (1 + ‖v‖ ^ 2)))
        rw [le_div_iff₀ (by positivity)] at h1
        have h2 : 0 < min (c / (3 * (1 + ‖v‖ ^ 2))) (1 / (2 * (1 + ‖v‖ ^ 2))) := by positivity
        nlinarith
      · have h1 := min_le_right (c / (3 * (1 + ‖v‖ ^ 2))) (1 / (2 * (1 + ‖v‖ ^ 2)))
        rw [le_div_iff₀ (by positivity)] at h1
        have h2 : 0 < min (c / (3 * (1 + ‖v‖ ^ 2))) (1 / (2 * (1 + ‖v‖ ^ 2))) := by positivity
        have h3 : min (c / (3 * (1 + ‖v‖ ^ 2))) (1 / (2 * (1 + ‖v‖ ^ 2))) * ‖v‖ ≤ 1 / 2 := by
          nlinarith [sq_nonneg (‖v‖ - 1), norm_nonneg v]
        have h4 : 0 ≤ min (c / (3 * (1 + ‖v‖ ^ 2))) (1 / (2 * (1 + ‖v‖ ^ 2))) * ‖v‖ := by
          positivity
        nlinarith
    have hnorm : ‖e • v‖ = e * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg he0.le]
    have hlt : ‖e • v‖ < 1 := by rw [hnorm]; nlinarith [mul_nonneg he0.le (norm_nonneg v)]
    have hle : ∫ p, (2 * ⟪x p, e • v⟫_ℝ - 3 * ‖e • v‖ ^ 2) ∂m ≤ ∫ p, logConf (e • v) (x p) ∂m := by
      refine integral_mono_ae (((h.integrable_inner _).const_mul _).sub (integrable_const _))
        (h.integrable_logConf hlt) ?_
      filter_upwards [h.norm_one] with p hp
      rw [logConf_eq hp]
      exact le_logFactor (norm_nonneg _) (by rw [hnorm]; exact he2)
        (abs_le.1 (abs_inner_le hp)).2
    rw [integral_sub ((h.integrable_inner _).const_mul _) (integrable_const _),
      integral_const_mul] at hle
    simp only [inner_smul_right, integral_const_mul, integral_const, probReal_univ, one_smul,
      hnorm] at hle
    have := hF _ hlt
    rw [← hc] at hle
    nlinarith [mul_pos he0 (sub_pos.2 he1)]
  intro v
  refine le_antisymm (key v) ?_
  have := key (-v)
  simp only [inner_neg_right, integral_neg] at this
  linarith

/-- **Uniqueness.** If a balanced `m` also has its maximum at some `a ≠ 0`, then `m` lives on the
two antipodal points `± a / |a|`. -/
theorem ae_antipodal_of_eq (h : SphereMeasure m x) (hb : ∀ v, ∫ p, ⟪x p, v⟫_ℝ ∂m = 0) {a : E}
    (ha : ‖a‖ < 1) (h0 : a ≠ 0) (heq : ∫ p, logConf a (x p) ∂m = 0) :
    ∀ᵐ p ∂m, x p = ‖a‖⁻¹ • a ∨ x p = -(‖a‖⁻¹ • a) := by
  have := h.prob
  have hr := norm_pos_iff.2 h0
  have hi := ((h.integrable_inner a).const_mul (slope ‖a‖)).sub (h.integrable_logConf ha)
  have hz : ∫ p, (slope ‖a‖ * ⟪x p, a⟫_ℝ - logConf a (x p)) ∂m = 0 := by
    rw [integral_sub ((h.integrable_inner a).const_mul _) (h.integrable_logConf ha), heq,
      integral_const_mul, hb, mul_zero, sub_zero]
  have hge : 0 ≤ᵐ[m] fun p => slope ‖a‖ * ⟪x p, a⟫_ℝ - logConf a (x p) := by
    filter_upwards [h.norm_one] with p hp
    have ht := abs_le.1 (abs_inner_le (a := a) hp)
    rw [logConf_eq hp]
    exact sub_nonneg.2 (logFactor_le hr ha ht.1 ht.2)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hge hi).1 hz, h.norm_one] with p hp hx
  have ht := abs_le.1 (abs_inner_le (a := a) hx)
  rw [logConf_eq hx] at hp
  simp only [Pi.zero_apply] at hp
  have hu : ‖‖a‖⁻¹ • a‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  rcases ht.1.eq_or_lt with h1 | h1
  · right
    rw [← neg_eq_iff_eq_neg, ← inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) (by rwa [norm_neg]) hu,
      inner_neg_left, inner_smul_right, ← h1]
    field_simp
  rcases ht.2.eq_or_lt with h2 | h2
  · left
    rw [← inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) hx hu, inner_smul_right, h2]
    field_simp
  · linarith [logFactor_lt hr ha h1 h2]

end SphereMeasure

end YauFirstEigenvalue.PoincareBall
