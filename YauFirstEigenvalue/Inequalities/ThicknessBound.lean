module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

/-!
# A lower bound for `T / W` from the thickness of a region of `S³`

Let `f` be harmonic in `Ω ⊂ S³`, `h = |∇f|`, `t = |∇²f|`, `T = ∫ t²`, `W = ∫ h²`. Bochner's formula
`Δ h² / 2 = t² + 2 h²`, multiplied by `ψ ≥ 0` with `ψ = 0` on `∂Ω`, and Kato's inequality give
`T ≥ ∫ 3/2 (1 + ψ) |∇h|² + h ⟨∇h, ∇ψ⟩ + 2 ψ h²`.

Let `∂Ω = Σ` be embedded and minimal with principal curvatures at most `Λ`, `ε = 1 / (1 + Λ²)`.
Take `ψ = (6/5) ε (x - x²/2)`, where `√ε x` is the distance to `Σ`, constant for `x ≥ 1`. On each
normal segment this leaves an inequality in one variable with the volume factor
`J = 1 - M sin²(√ε x)`, `M ≤ 1 / ε`. It is `segment_bound`. Together:

* `kato`: `3/2 |∇h|² ≤ t²`, in a frame.
* `segment_bound`: the one-dimensional inequality with constant `ε / 3`, for `ε ≤ 1/2`.
* `one_add_le`: hence `λ₁ ≥ 1 + 1 / (6 (1 + Λ²))`.

The geometric steps between these statements are written out in `results_hessian/THICKNESS.md`; they
enter here as hypotheses.
-/

@[expose] public section

open MeasureTheory intervalIntegral Set

namespace YauFirstEigenvalue.Thickness

/-- **Kato's inequality for harmonic functions in dimension 3**, in a frame whose first vector is
`∇f / |∇f|`: the first row of a symmetric trace-free matrix. -/
theorem kato (a b c p q r : ℝ) (htr : a + p + q = 0) :
    3 / 2 * (a ^ 2 + b ^ 2 + c ^ 2) ≤ a ^ 2 + p ^ 2 + q ^ 2 + 2 * (b ^ 2 + c ^ 2 + r ^ 2) := by
  obtain rfl : a = -(p + q) := by linarith
  linarith [sq_nonneg (p - q), sq_nonneg b, sq_nonneg c, sq_nonneg r]

/-- The volume factor along a normal segment, in the scaled distance `x ∈ [0, 1]`. `compare` says
that `J / (1 - x²)` is nondecreasing: `1 - x²` is the worst case. -/
structure Weight (J : ℝ → ℝ) : Prop where
  cont : Continuous J
  pos : ∀ x ∈ Ico (0 : ℝ) 1, 0 < J x
  nonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ J x
  anti : AntitoneOn J (Icc 0 1)
  compare : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, x ≤ y →
    J x * (1 - y ^ 2) ≤ J y * (1 - x ^ 2)

/-- **The volume factor of a minimal surface is an admissible weight.** `a = 1/L` with
`L² = 1 + Λ²`, `M = 1 + k²` with a principal curvature `k ≤ Λ`. -/
theorem weight_sin {M a : ℝ} (hM : 0 ≤ M) (ha : 0 < a) (ha1 : a ≤ 1) (hMa : M * a ^ 2 ≤ 1) :
    Weight fun x => 1 - M * Real.sin (a * x) ^ 2 := by
  have hpi := Real.pi_gt_three
  have hs0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ Real.sin (a * x) := fun x hx =>
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg ha.le hx.1)
      (by linarith [mul_le_mul ha1 hx.2 hx.1 zero_le_one])
  have hsq : ∀ x ∈ Icc (0 : ℝ) 1, M * Real.sin (a * x) ^ 2 ≤ x ^ 2 := by
    intro x hx
    have h1 := pow_le_pow_left₀ (hs0 x hx) (Real.sin_le (mul_nonneg ha.le hx.1)) 2
    have h2 := mul_le_mul_of_nonneg_left h1 hM
    have h3 := mul_le_mul_of_nonneg_right hMa (sq_nonneg x)
    linarith
  refine ⟨by fun_prop, fun x hx => ?_, fun x hx => ?_, fun x hx y hy hxy => ?_,
    fun x hx y hy hxy => ?_⟩
  · have := hsq x ⟨hx.1, hx.2.le⟩
    have h1 := mul_pos (sub_pos.2 hx.2) (by linarith [hx.1] : 0 < 1 + x)
    linarith
  · have := hsq x hx
    have h1 := mul_nonneg (sub_nonneg.2 hx.2) (by linarith [hx.1] : 0 ≤ 1 + x)
    linarith
  · have h1 : Real.sin (a * x) ≤ Real.sin (a * y) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [mul_nonneg ha.le hx.1])
        (by linarith [mul_le_mul ha1 hy.2 hy.1 zero_le_one]) (mul_le_mul_of_nonneg_left hxy ha.le)
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hs0 x hx) h1 2) hM
    linarith
  · -- concavity of the sine: `x sin (a y) ≤ y sin (a x)`
    rcases hy.1.eq_or_lt with h0 | h0
    · obtain rfl : x = y := le_antisymm hxy (h0 ▸ hx.1)
      exact le_rfl
    have h1 : x * Real.sin (a * y) ≤ y * Real.sin (a * x) := by
      have hy2 : a * y ∈ Icc 0 Real.pi :=
        ⟨mul_nonneg ha.le hy.1, by linarith [mul_le_mul ha1 hy.2 hy.1 zero_le_one]⟩
      have hc := strictConcaveOn_sin_Icc.concaveOn.2 (left_mem_Icc.2 Real.pi_pos.le) hy2
        (sub_nonneg.2 (div_le_one_of_le₀ hxy hy.1)) (div_nonneg hx.1 hy.1)
        (sub_add_cancel 1 (x / y))
      have h2 : (1 - x / y) • (0 : ℝ) + (x / y) • (a * y) = a * x := by
        simp only [smul_eq_mul]; field_simp; ring
      rw [h2] at hc
      simp only [smul_eq_mul, Real.sin_zero, mul_zero, zero_add] at hc
      have h3 := mul_le_mul_of_nonneg_left hc hy.1
      have h4 : y * (x / y * Real.sin (a * y)) = x * Real.sin (a * y) := by field_simp
      linarith
    have h2 := pow_le_pow_left₀ (mul_nonneg hx.1 (hs0 y hy)) h1 2
    set X := Real.sin (a * x) ^ 2
    set Y := Real.sin (a * y) ^ 2
    have h3 : x ^ 2 * Y ≤ y ^ 2 * X := by rw [mul_pow, mul_pow] at h2; exact h2
    have h4 : M * X ≤ x ^ 2 := hsq x hx
    have h5 : 0 ≤ y ^ 2 - x ^ 2 := by linarith [pow_le_pow_left₀ hx.1 hxy 2]
    rcases hx.1.eq_or_lt with hx0 | hx0
    · have hX : X = 0 := by simp [X, ← hx0]
      have h6 := hsq y hy
      rw [hX, ← hx0]
      linarith
    · have h6 : 0 ≤ (y ^ 2 - x ^ 2) * (x ^ 2 - M * X) := mul_nonneg h5 (by linarith)
      have h7 : 0 ≤ (1 - x ^ 2) * (M * (y ^ 2 * X - x ^ 2 * Y)) := by
        have := mul_nonneg (sub_nonneg.2 hx.2) (by linarith : 0 ≤ 1 + x)
        exact mul_nonneg (by linarith) (mul_nonneg hM (by linarith))
      have h8 : 0 ≤ x ^ 2 * ((1 - M * Y) * (1 - x ^ 2) - (1 - M * X) * (1 - y ^ 2)) := by
        linarith
      linarith [nonneg_of_mul_nonneg_right h8 (by positivity)]

/-- The coefficient `1/3 - (6/5)(2x - x²) + γ²/6 (1 - x)²` with `γ = 31/15`. -/
noncomputable def coeff (x : ℝ) : ℝ :=
  1 / 3 - 6 / 5 * (2 * x - x ^ 2) + (31 / 15) ^ 2 / 6 * (1 - x) ^ 2

theorem continuous_coeff : Continuous coeff := by unfold coeff; fun_prop

theorem coeff_anti {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 1) : coeff y ≤ coeff x := by
  have h : 0 ≤ (y - x) * (2 - x - y) := mul_nonneg (by linarith) (by linarith)
  unfold coeff
  linarith

theorem coeff_one : coeff 1 = -(13 / 15) := by unfold coeff; norm_num

/-- For the worst weight `1 - x²` the mean of the coefficient is negative. -/
theorem integral_coeff : ∫ x in (0 : ℝ)..1, coeff x * (1 - x ^ 2) ≤ 0 := by
  have h : ∀ x : ℝ, HasDerivAt (fun x => (1 / 3 + (31 / 15) ^ 2 / 6) * x
      - (12 / 5 + (31 / 15) ^ 2 / 3) * (x ^ 2 / 2) + (6 / 5 - 1 / 3) * (x ^ 3 / 3)
      + (12 / 5 + (31 / 15) ^ 2 / 3) * (x ^ 4 / 4) - (6 / 5 + (31 / 15) ^ 2 / 6) * (x ^ 5 / 5))
      (coeff x * (1 - x ^ 2)) x := by
    intro x
    have := (((((hasDerivAt_id x).const_mul (1 / 3 + (31 / 15 : ℝ) ^ 2 / 6)).sub
      (((hasDerivAt_pow 2 x).div_const 2).const_mul (12 / 5 + (31 / 15 : ℝ) ^ 2 / 3))).add
      (((hasDerivAt_pow 3 x).div_const 3).const_mul (6 / 5 - 1 / 3 : ℝ))).add
      (((hasDerivAt_pow 4 x).div_const 4).const_mul (12 / 5 + (31 / 15 : ℝ) ^ 2 / 3))).sub
      (((hasDerivAt_pow 5 x).div_const 5).const_mul (6 / 5 + (31 / 15 : ℝ) ^ 2 / 6))
    refine this.congr_deriv ?_
    unfold coeff
    push_cast
    ring
  have hc : Continuous fun x => coeff x * (1 - x ^ 2) :=
    continuous_coeff.mul (by fun_prop)
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => h x) (hc.intervalIntegrable _ _)]
  norm_num

/-- The mean of the coefficient is negative for every admissible weight. -/
theorem integral_coeff_mul {J : ℝ → ℝ} (hJ : Weight J) :
    ∫ x in (0 : ℝ)..1, coeff x * J x ≤ 0 := by
  obtain ⟨z, hz, hz0⟩ : ∃ z ∈ Icc (0 : ℝ) 1, coeff z = 0 := by
    have := intermediate_value_Icc' zero_le_one continuous_coeff.continuousOn
    exact this ⟨by rw [coeff_one]; norm_num, by unfold coeff; norm_num⟩
  have hz1 : z < 1 := lt_of_le_of_ne hz.2 fun h => by
    rw [h, coeff_one] at hz0; norm_num at hz0
  have hzz : 0 < 1 - z ^ 2 := by
    have := mul_pos (sub_pos.2 hz1) (by linarith [hz.1] : 0 < 1 + z)
    linarith
  have key : ∀ x ∈ Icc (0 : ℝ) 1,
      (1 - z ^ 2) * (coeff x * J x) ≤ J z * (coeff x * (1 - x ^ 2)) := by
    intro x hx
    rcases le_total x z with h | h
    · have h1 : 0 ≤ coeff x := hz0 ▸ coeff_anti h hz.2
      linarith [mul_le_mul_of_nonneg_left (hJ.compare x hx z hz h) h1]
    · have h1 : coeff x ≤ 0 := hz0 ▸ coeff_anti h hx.2
      linarith [mul_le_mul_of_nonpos_left (hJ.compare z hz x hx h) h1]
  have h2 := integral_mono_on (μ := volume) zero_le_one
    (((continuous_coeff.mul hJ.cont).const_mul (1 - z ^ 2)).intervalIntegrable 0 1)
    (((continuous_coeff.mul (by fun_prop : Continuous fun x : ℝ => 1 - x ^ 2)).const_mul
      (J z)).intervalIntegrable 0 1) key
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h2
  simp only [Pi.mul_apply] at h2
  have h3 := mul_nonpos_of_nonneg_of_nonpos (hJ.nonneg z hz) integral_coeff
  by_contra! h4
  linarith [mul_pos hzz h4]

/-- **The inequality on one normal segment.** `h` is `|∇f|` along the segment, `g` its derivative in
`x`. The constant is `ε / 3`. -/
theorem segment_bound {J h g : ℝ → ℝ} (hJ : Weight J) (hd : ∀ x, HasDerivAt h (g x) x)
    (hg : Continuous g) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ε / 3 * ∫ x in (0 : ℝ)..1, J x * h x ^ 2 ≤
      ∫ x in (0 : ℝ)..1, J x * (3 / 2 * g x ^ 2 / ε + 6 / 5 * (1 - x) * (h x * g x)
        + ε * (6 / 5 * (2 * x - x ^ 2)) * h x ^ 2) := by
  have hc : Continuous h := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hJc := hJ.cont
  have hcc := continuous_coeff
  have hJ0 : 0 < ∫ x in (0 : ℝ)..1, J x :=
    intervalIntegral_pos_of_pos_on (hJc.intervalIntegrable _ _)
      (fun x hx => hJ.pos x ⟨hx.1.le, hx.2⟩) zero_lt_one
  -- shift the coefficient by a constant `δ ≥ 0` so that its mean is zero
  obtain ⟨δ, hδ, hmean⟩ : ∃ δ : ℝ, 0 ≤ δ ∧ ∫ x in (0 : ℝ)..1, (coeff x + δ) * J x = 0 := by
    refine ⟨-(∫ x in (0 : ℝ)..1, coeff x * J x) / ∫ x in (0 : ℝ)..1, J x,
      div_nonneg (neg_nonneg.2 (integral_coeff_mul hJ)) hJ0.le, ?_⟩
    simp_rw [add_mul]
    rw [integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
    field_simp
    ring
  set F : ℝ → ℝ := fun x => (coeff x + δ) * J x with hF
  have hFc : Continuous F := by fun_prop
  set Q : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..x, F y with hQ
  have hQd : ∀ x, HasDerivAt Q (F x) x := fun x =>
    integral_hasDerivAt_right (hFc.intervalIntegrable _ _)
      (hFc.stronglyMeasurableAtFilter _ _) hFc.continuousAt
  have hQc : Continuous Q := continuous_iff_continuousAt.2 fun x => (hQd x).continuousAt
  have hQ0 : Q 0 = 0 := by simp [hQ]
  have hQ1 : Q 1 = 0 := hmean
  have hQs : ∀ x, Q x = ∫ y in x..1, -F y := fun x => by
    have : (∫ y in (0 : ℝ)..x, F y) + (∫ y in x..1, F y) = ∫ y in (0 : ℝ)..1, F y :=
      integral_add_adjacent_intervals (hFc.intervalIntegrable (μ := volume) 0 x)
      (hFc.intervalIntegrable x 1)
    rw [intervalIntegral.integral_neg]
    have h1 : ∫ y in (0 : ℝ)..1, F y = 0 := hmean
    simp only [hQ]
    linarith
  have hQnn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ Q x := by
    intro x hx
    rcases le_total 0 (coeff x + δ) with h1 | h1
    · refine integral_nonneg hx.1 fun y hy => mul_nonneg ?_ (hJ.nonneg y ⟨hy.1, hy.2.trans hx.2⟩)
      linarith [coeff_anti hy.2 hx.2]
    · rw [hQs]
      refine integral_nonneg hx.2 fun y hy => neg_nonneg.2
        (mul_nonpos_of_nonpos_of_nonneg ?_ (hJ.nonneg y ⟨hx.1.trans hy.1, hy.2⟩))
      linarith [coeff_anti hy.1 hy.2]
  have hQle : ∀ x ∈ Icc (0 : ℝ) 1, Q x ≤ 13 / 15 * (1 - x) * J x := by
    intro x hx
    rw [hQs]
    have h1 : ∀ y ∈ Icc x 1, -F y ≤ 13 / 15 * J x := by
      intro y hy
      have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨hx.1.trans hy.1, hy.2⟩
      have h2 := coeff_anti hy.2 le_rfl
      rw [coeff_one] at h2
      have h3 := mul_le_mul_of_nonneg_right (by linarith : -(coeff y + δ) ≤ 13 / 15)
        (hJ.nonneg y hy')
      have h4 := hJ.anti hx hy' hy.1
      simp only [hF]
      linarith
    have h5 := integral_mono_on (μ := volume) hx.2 (hFc.neg.intervalIntegrable x 1)
      (continuous_const.intervalIntegrable x 1) h1
    rw [intervalIntegral.integral_const, smul_eq_mul] at h5
    simp only [Pi.neg_apply] at h5
    linarith
  -- the total derivative of `Q h²` integrates to zero
  have hzero : ∫ x in (0 : ℝ)..1, (F x * h x ^ 2 + Q x * (2 * h x * g x)) = 0 := by
    have hD : ∀ x, HasDerivAt (fun x => Q x * h x ^ 2)
        (F x * h x ^ 2 + Q x * (2 * h x * g x)) x := fun x => by
      refine ((hQd x).mul ((hd x).pow 2)).congr_deriv ?_
      simp
    rw [integral_eq_sub_of_hasDerivAt (fun x _ => hD x)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    simp [hQ0, hQ1]
  have hpt : ∀ x ∈ Icc (0 : ℝ) 1, ε / 3 * (J x * h x ^ 2)
      - ε * (F x * h x ^ 2 + Q x * (2 * h x * g x)) ≤
      J x * (3 / 2 * g x ^ 2 / ε + 6 / 5 * (1 - x) * (h x * g x)
        + ε * (6 / 5 * (2 * x - x ^ 2)) * h x ^ 2) := by
    intro x hx
    have hj := hJ.nonneg x hx
    have hq := hQnn x hx
    have hq' := hQle x hx
    have hx1 : 0 ≤ 1 - x := by linarith [hx.2]
    obtain ⟨k, hk⟩ : ∃ k, g x = ε * k := ⟨g x / ε, by field_simp⟩
    -- the coefficient of the mixed term is at most `γ (1 - x) J`
    set m := 6 / 5 * (1 - x) * J x + 2 * ε * Q x with hm
    have hm0 : 0 ≤ m := by positivity
    have hm1 : m ≤ 31 / 15 * ((1 - x) * J x) := by
      have := mul_le_mul (by linarith : 2 * ε ≤ 1) hq' hq zero_le_one
      linarith
    have hgoal : 0 ≤ 3 / 2 * J x * k ^ 2 + m * (h x * k)
        + (31 / 15) ^ 2 / 6 * (1 - x) ^ 2 * J x * h x ^ 2 := by
      have h1 : |m * (h x * k)| ≤ 31 / 15 * ((1 - x) * J x) * |h x * k| := by
        rw [abs_mul, abs_of_nonneg hm0]
        exact mul_le_mul_of_nonneg_right hm1 (abs_nonneg _)
      have h2 : 0 ≤ J x * (3 / 2 * (|k| - 31 / 45 * (1 - x) * |h x|) ^ 2) := by positivity
      have h3 : |h x * k| = |h x| * |k| := abs_mul _ _
      have h4 : |k| ^ 2 = k ^ 2 := sq_abs _
      have h5 : |h x| ^ 2 = h x ^ 2 := sq_abs _
      have h6 := neg_abs_le (m * (h x * k))
      rw [h3] at h1
      have h7 : J x * (3 / 2 * (|k| - 31 / 45 * (1 - x) * |h x|) ^ 2) =
          3 / 2 * J x * |k| ^ 2 - 31 / 15 * ((1 - x) * J x) * (|h x| * |k|)
            + (31 / 15) ^ 2 / 6 * (1 - x) ^ 2 * J x * |h x| ^ 2 := by ring
      rw [h4, h5] at h7
      linarith
    have hδ' : 0 ≤ ε * (δ * J x * h x ^ 2) := by positivity
    have h8 := mul_nonneg hε.le hgoal
    have h9 : J x * (3 / 2 * g x ^ 2 / ε + 6 / 5 * (1 - x) * (h x * g x)
        + ε * (6 / 5 * (2 * x - x ^ 2)) * h x ^ 2) - (ε / 3 * (J x * h x ^ 2)
        - ε * (F x * h x ^ 2 + Q x * (2 * h x * g x))) =
        ε * (3 / 2 * J x * k ^ 2 + m * (h x * k)
        + (31 / 15) ^ 2 / 6 * (1 - x) ^ 2 * J x * h x ^ 2) + ε * (δ * J x * h x ^ 2) := by
      rw [hk]
      simp only [hF, hm, coeff]
      field_simp
      ring
    linarith
  have hfin := integral_mono_on (μ := volume) zero_le_one
    ((by fun_prop : Continuous fun x => ε / 3 * (J x * h x ^ 2)
      - ε * (F x * h x ^ 2 + Q x * (2 * h x * g x))).intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun x => J x * (3 / 2 * g x ^ 2 / ε + 6 / 5 * (1 - x) * (h x * g x)
        + ε * (6 / 5 * (2 * x - x ^ 2)) * h x ^ 2)).intervalIntegrable 0 1) hpt
  rw [integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hzero] at hfin
  linarith

/-- **Consequence for the first eigenvalue**: `λ₁ ≥ 1 + 1 / (6 (1 + Λ²))`, `L2 = 1 + Λ²`. `hid` is
the two-sided Reilly identity for the harmonic extension; `h₁`, `h₂` are the bounds on the sides. -/
theorem one_add_le {lam L2 W₁ W₂ T₁ T₂ : ℝ} (hL : 0 < L2) (hW : 0 < W₁ + W₂)
    (hid : (2 * lam - 2) * (W₁ + W₂) = T₁ + T₂)
    (h₁ : 1 / (3 * L2) * W₁ ≤ T₁) (h₂ : 1 / (3 * L2) * W₂ ≤ T₂) : 1 + 1 / (6 * L2) ≤ lam := by
  have h : 1 / (3 * L2) * (W₁ + W₂) ≤ (2 * lam - 2) * (W₁ + W₂) := by linarith
  have h1 := le_of_mul_le_mul_right h hW
  have h2 : 1 / (3 * L2) = 2 * (1 / (6 * L2)) := by field_simp; norm_num
  linarith

end YauFirstEigenvalue.Thickness
