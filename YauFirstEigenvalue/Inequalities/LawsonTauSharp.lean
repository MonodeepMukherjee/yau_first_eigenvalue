module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import YauFirstEigenvalue.Inequalities.LawsonTau

/-!
# The first eigenvalue of `τ_{m,k}`, sharp as `m → ∞`

With `a = ∫₀^{π/2} dy / w = K(κ) / m` and `b = ∫₀^{π/2} w dy = m E(κ)` (complete elliptic integrals
of modulus `κ = √(1 - k² / m²)`) and `c = 4 a / b = 4 K(κ) / (m² E(κ))`:

* `rayleigh_one`: the test function `e^{2ix}`, which lives on every `τ_{m,k}`, has Rayleigh
  quotient `c`. So `λ₁ ≤ c`.
* `Mode.sharp_sector_le`: every mode of a sector `j ≥ 2` has `c / (1 + 4 a²) ≤ λ`.
* `Mode.sharp_lower_bound`: for `m ≥ 7` this holds for every mode with `λ > 0`, because the sectors
  `j = 0, 1` start above `tanh F / F > c`.
* `quarterInv_le`: `a ≤ (π / 2) F / √(m² - k²)`, `cosh F = m / k`, so `4 a² = O(log² m / m²)`.

Hence `c / (1 + 4 a²) ≤ λ₁ ≤ c` for `m ≥ 7`: the first eigenvalue is `4 K / (m² E)` up to a
factor that tends to `1`, uniformly in `k`. The steps from modes and test functions to `λ₁` are the
standard ones named in `LawsonTau`.
-/

@[expose] public section

open Real Set Filter Topology

namespace YauFirstEigenvalue.LawsonTau

variable {m k lam : ℝ} {j : ℕ} {u v : ℝ → ℝ}

/-- `a = ∫₀^{π/2} dy / w`, equal to `K(κ) / m`. -/
noncomputable def quarterInv (m k : ℝ) : ℝ := ∫ y in 0..π / 2, 1 / w m k y

/-- `b = ∫₀^{π/2} w dy`, equal to `m E(κ)`. -/
noncomputable def quarterLength (m k : ℝ) : ℝ := ∫ y in 0..π / 2, w m k y

theorem continuous_inv_w (hk : 0 < k) (hkm : k ≤ m) : Continuous fun y => 1 / w m k y :=
  continuous_const.div continuous_w fun y => (w_pos hk hkm y).ne'

theorem quarterInv_pos (hk : 0 < k) (hkm : k ≤ m) : 0 < quarterInv m k :=
  intervalIntegral.intervalIntegral_pos_of_pos
    ((continuous_inv_w hk hkm).intervalIntegrable _ _) (fun y => one_div_pos.2 (w_pos hk hkm y))
    (by positivity)

theorem quarterLength_pos (hk : 0 < k) (hkm : k ≤ m) : 0 < quarterLength m k :=
  intervalIntegral.intervalIntegral_pos_of_pos (continuous_w.intervalIntegrable _ _)
    (fun y => w_pos hk hkm y) (by positivity)

/-! ### A supersolution for the sectors `j ≥ 2` -/

theorem eq_of_hasDerivAt_zero {F : ℝ → ℝ} (h : ∀ y, HasDerivAt F 0 y) (x y : ℝ) : F x = F y :=
  is_const_of_deriv_eq_zero (fun y => (h y).differentiableAt) (fun y => (h y).deriv) x y

/-- The solution of `(w φ')' = 4 / w - c w`, `c = 4 a / b`, is `π`-periodic. Normalized to
`min φ = 1` it satisfies `φ ≤ 1 + 4 a²`. -/
theorem exists_supersolution (hk : 0 < k) (hkm : k ≤ m) :
    ∃ φ ψ : ℝ → ℝ, (∀ y, HasDerivAt φ (ψ y / w m k y) y) ∧
      (∀ y, HasDerivAt ψ
        (4 / w m k y - 4 * quarterInv m k / quarterLength m k * w m k y) y) ∧
      (∀ y, φ (y + π) = φ y) ∧ ∀ y, 1 ≤ φ y ∧ φ y ≤ 1 + 4 * quarterInv m k ^ 2 := by
  have hw := w_pos hk hkm
  have hπ := pi_pos
  have ha0 := quarterInv_pos hk hkm
  have hb0 := quarterLength_pos hk hkm
  set a := quarterInv m k with ha
  set b := quarterLength m k with hb
  set c := 4 * a / b with hc
  have hcb : c * b = 4 * a := div_mul_cancel₀ _ hb0.ne'
  have hc0 : 0 < c := by positivity
  -- the primitives of `1 / w` and `w`
  set A : ℝ → ℝ := fun y => ∫ t in 0..y, 1 / w m k t with hAdef
  set B : ℝ → ℝ := fun y => ∫ t in 0..y, w m k t with hBdef
  have hA : ∀ y, HasDerivAt A (1 / w m k y) y := fun y =>
    ((continuous_inv_w hk hkm).integral_hasStrictDerivAt 0 y).hasDerivAt
  have hB : ∀ y, HasDerivAt B (w m k y) y := fun y =>
    (continuous_w.integral_hasStrictDerivAt 0 y).hasDerivAt
  have hA0 : A 0 = 0 := intervalIntegral.integral_same
  have hB0 : B 0 = 0 := intervalIntegral.integral_same
  have hAm : Monotone A := monotone_of_deriv_nonneg (fun y => (hA y).differentiableAt)
    fun y => by rw [(hA y).deriv]; exact (one_div_pos.2 (hw y)).le
  have hBm : Monotone B := monotone_of_deriv_nonneg (fun y => (hB y).differentiableAt)
    fun y => by rw [(hB y).deriv]; exact (hw y).le
  have hAa : A (π / 2) = a := rfl
  have hBb : B (π / 2) = b := rfl
  -- the flux `G = 4 A - c B`
  set G : ℝ → ℝ := fun y => 4 * A y - c * B y with hGdef
  have hG : ∀ y, HasDerivAt G (4 / w m k y - c * w m k y) y := fun y =>
    (((hA y).const_mul 4).sub ((hB y).const_mul c)).congr_deriv (by ring)
  have hG0 : G 0 = 0 := by simp only [hGdef, hA0, hB0]; ring
  have hG1 : G (π / 2) = 0 := by simp only [hGdef, hAa, hBb, hcb]; ring
  have hGodd : ∀ y, G (-y) = -G y := fun y => by
    have h := eq_of_hasDerivAt_zero (F := fun y => G (-y) + G y) (fun y => by
      refine (((hG (-y)).comp y (hasDerivAt_neg y)).add (hG y)).congr_deriv ?_
      rw [w_neg]
      ring) y 0
    simp only [neg_zero, hG0, add_zero] at h
    linarith
  have hGper : ∀ y, G (y + π) = G y := fun y => by
    have h := eq_of_hasDerivAt_zero (F := fun y => G (y + π) - G y) (fun y => by
      refine (((hG (y + π)).comp_add_const y π).sub (hG y)).congr_deriv ?_
      rw [w_add_pi]
      ring) y (-(π / 2))
    simp only [show -(π / 2) + π = π / 2 by ring, hGodd, hG1, neg_zero, sub_zero] at h
    linarith
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun y => (hG y).continuousAt
  -- the solution `H`, `w H' = G`
  set H : ℝ → ℝ := fun y => ∫ t in 0..y, G t / w m k t with hHdef
  have hH : ∀ y, HasDerivAt H (G y / w m k y) y := fun y =>
    ((hGc.div continuous_w fun y => (hw y).ne').integral_hasStrictDerivAt 0 y).hasDerivAt
  have hHeven : ∀ y, H (-y) = H y := fun y => by
    have h := eq_of_hasDerivAt_zero (F := fun y => H (-y) - H y) (fun y => by
      refine (((hH (-y)).comp y (hasDerivAt_neg y)).sub (hH y)).congr_deriv ?_
      rw [w_neg, hGodd]
      ring) y 0
    simp only [neg_zero, sub_self] at h
    linarith
  have hHper : ∀ y, H (y + π) = H y := fun y => by
    have h := eq_of_hasDerivAt_zero (F := fun y => H (y + π) - H y) (fun y => by
      refine (((hH (y + π)).comp_add_const y π).sub (hH y)).congr_deriv ?_
      rw [w_add_pi, hGper]
      ring) y (-(π / 2))
    simp only [show -(π / 2) + π = π / 2 by ring, hHeven, sub_self] at h
    linarith
  have hHc : Continuous H := continuous_iff_continuousAt.2 fun y => (hH y).continuousAt
  -- on a quarter circle `|G| ≤ 4 a`, so `H` varies by at most `4 a ∫ 1 / w = 4 a²`
  have hGb : ∀ y ∈ Icc 0 (π / 2), -(4 * a) ≤ G y ∧ G y ≤ 4 * a := fun y hy => by
    have h1 : 0 ≤ A y := hA0 ▸ hAm hy.1
    have h2 : A y ≤ a := hAa ▸ hAm hy.2
    have h3 : 0 ≤ c * B y := mul_nonneg hc0.le (hB0 ▸ hBm hy.1)
    have h4 : c * B y ≤ 4 * a := hcb ▸ mul_le_mul_of_nonneg_left (hBb ▸ hBm hy.2) hc0.le
    exact ⟨by simp only [hGdef]; linarith, by simp only [hGdef]; linarith⟩
  have hosc : ∀ y ∈ Icc 0 (π / 2), ∀ z ∈ Icc 0 (π / 2), H y - H z ≤ 4 * a ^ 2 := by
    have hanti : AntitoneOn (fun y => H y - 4 * a * A y) (Icc 0 (π / 2)) := by
      have hd : ∀ y, HasDerivAt (fun y => H y - 4 * a * A y) ((G y - 4 * a) / w m k y) y :=
        fun y => ((hH y).sub ((hA y).const_mul (4 * a))).congr_deriv (by ring)
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun y _ => (hd y).continuousAt.continuousWithinAt)
        (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y hy => ?_
      rw [(hd y).deriv]
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.2 (hGb y (interior_subset hy)).2) (hw y).le
    have hmono : MonotoneOn (fun y => H y + 4 * a * A y) (Icc 0 (π / 2)) := by
      have hd : ∀ y, HasDerivAt (fun y => H y + 4 * a * A y) ((G y + 4 * a) / w m k y) y :=
        fun y => ((hH y).add ((hA y).const_mul (4 * a))).congr_deriv (by ring)
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun y _ => (hd y).continuousAt.continuousWithinAt)
        (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y hy => ?_
      rw [(hd y).deriv]
      exact div_nonneg (by linarith [(hGb y (interior_subset hy)).1]) (hw y).le
    intro y hy z hz
    have hy1 : 0 ≤ A y := hA0 ▸ hAm hy.1
    have hy2 : A y ≤ a := hAa ▸ hAm hy.2
    have hz1 : 0 ≤ A z := hA0 ▸ hAm hz.1
    have hz2 : A z ≤ a := hAa ▸ hAm hz.2
    rcases le_total z y with h | h
    · have h1 := hanti hz hy h
      simp only at h1
      nlinarith
    · have h1 := hmono hy hz h
      simp only at h1
      nlinarith
  -- every value of `H` is taken on the quarter circle
  have hfold : ∀ y, ∃ z ∈ Icc 0 (π / 2), H z = H y := fun y => by
    obtain ⟨t, ht, hty⟩ :=
      (show Function.Periodic H π from hHper).exists_mem_Ico hπ y (-(π / 2))
    refine ⟨|t|, ⟨abs_nonneg t, abs_le.2 ⟨ht.1, by linarith [ht.2]⟩⟩, ?_⟩
    rcases abs_choice t with h | h
    · rw [h, hty]
    · rw [h, hHeven, hty]
  obtain ⟨z₀, hz₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 (show (0 : ℝ) ≤ π / 2 by positivity)) hHc.continuousOn
  refine ⟨fun y => 1 + (H y - H z₀), G, fun y => ((hH y).sub_const _).const_add 1, hG,
    fun y => by simp only [hHper], fun y => ?_⟩
  obtain ⟨z, hz, hzy⟩ := hfold y
  have h1 : H z₀ ≤ H z := hmin hz
  have h2 := hosc z hz z₀ hz₀
  rw [hzy] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- **The sectors `j ≥ 2`**: `c / (1 + 4 a²) ≤ lam`, with `c = 4 a / b = 4 K / (m² E)`. -/
theorem Mode.sharp_sector_le (hk : 0 < k) (hkm : k ≤ m) (h : Mode m k j lam u v)
    (hper : ∀ y, u (y + 2 * π) = u y) (hj : 2 ≤ j) :
    4 * quarterInv m k / quarterLength m k / (1 + 4 * quarterInv m k ^ 2) ≤ lam := by
  obtain ⟨φ, ψ, hφ, hψ, hφper, hb⟩ := exists_supersolution hk hkm
  refine h.barta_circle hk hkm hper hφ hψ
    (fun y => by rw [two_mul, ← add_assoc, hφper, hφper]) (fun y => by linarith [(hb y).1])
    fun y => ?_
  have hw := w_pos hk hkm y
  have ha0 := quarterInv_pos hk hkm
  have hb0 := quarterLength_pos hk hkm
  set c := 4 * quarterInv m k / quarterLength m k
  have hc : 0 ≤ c := by positivity
  have hM : 0 < 1 + 4 * quarterInv m k ^ 2 := by positivity
  have h1 : c / (1 + 4 * quarterInv m k ^ 2) * φ y ≤ c := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hM]
    exact mul_le_mul_of_nonneg_left (hb y).2 hc
  have hj' : (4 : ℝ) ≤ (j : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ j := by exact_mod_cast hj
    nlinarith
  have h2 : 4 / w m k y ≤ (j : ℝ) ^ 2 / w m k y * φ y :=
    (div_le_div_of_nonneg_right hj' hw.le).trans
      (le_mul_of_one_le_right (by positivity) (hb y).1)
  have h3 := mul_le_mul_of_nonneg_right h1 hw.le
  linarith

/-! ### The matching test function `e^{2ix}` -/

theorem integral_circle {f : ℝ → ℝ} (hf : Continuous f) (heven : ∀ y, f (-y) = f y)
    (hper : ∀ y, f (y + π) = f y) : ∫ y in 0..2 * π, f y = 4 * ∫ y in 0..π / 2, f y := by
  have hi : ∀ a b, IntervalIntegrable f MeasureTheory.volume a b := fun a b =>
    hf.intervalIntegrable a b
  have h1 : ∫ y in π..2 * π, f y = ∫ y in 0..π, f y := by
    have := intervalIntegral.integral_comp_add_right f π (a := 0) (b := π)
    simp only [hper, zero_add] at this
    rw [this, two_mul]
  have h2 : ∫ y in π / 2..π, f y = ∫ y in 0..π / 2, f y := by
    have := intervalIntegral.integral_comp_sub_left f π (a := 0) (b := π / 2)
    have e : ∀ x, f (π - x) = f x := fun x => by
      rw [show π - x = -x + π by ring, hper, heven]
    simp only [e, sub_zero] at this
    rw [this, show π - π / 2 = π / 2 by ring]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 π) (hi π (2 * π)), h1,
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (π / 2)) (hi (π / 2) π), h2]
  ring

/-- `e^{2ix}` is a function on every `τ_{m,k}`. -/
theorem deck_one (m k : ℕ) : Deck m k 2 fun _ => 1 := by
  refine ⟨fun _ => rfl, ?_⟩
  split_ifs <;> simp

/-- **The Rayleigh quotient of `e^{2ix}` is `c = 4 a / b = 4 K / (m² E)`.** -/
theorem rayleigh_one (hk : 0 < k) (hkm : k ≤ m) :
    rayleigh m k 2 (fun _ => 1) (fun _ => 0) = 4 * quarterInv m k / quarterLength m k := by
  have e1 : ∫ y in 0..2 * π, (w m k y * (0 : ℝ) ^ 2 + ((2 : ℕ) : ℝ) ^ 2 * (1 : ℝ) ^ 2 / w m k y)
      = 4 * (4 * quarterInv m k) := by
    have h := integral_circle (continuous_inv_w hk hkm) (fun y => by rw [w_neg])
      fun y => by rw [w_add_pi]
    rw [quarterInv, ← h, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    norm_num
    ring
  have e2 : ∫ y in 0..2 * π, w m k y * (1 : ℝ) ^ 2 = 4 * quarterLength m k := by
    simp only [one_pow, mul_one]
    exact integral_circle continuous_w w_neg w_add_pi
  rw [rayleigh, e1, e2, mul_div_mul_left _ _ four_ne_zero]

/-! ### The sectors `j = 0, 1` lie higher for `m ≥ 7` -/

theorem le_quarterLength (hk : 0 < k) (hkm : k ≤ m) : m ≤ quarterLength m k := by
  have hm := hk.trans_le hkm
  have h : ∫ y in 0..π / 2, m * cos y = m := by
    rw [intervalIntegral.integral_const_mul, integral_cos]
    simp
  rw [quarterLength]
  refine h.symm.le.trans (intervalIntegral.integral_mono_on (by positivity)
    ((continuous_const.mul continuous_cos).intervalIntegrable _ _)
    (continuous_w.intervalIntegrable _ _) fun y _ => le_sqrt_of_sq_le ?_)
  nlinarith [mul_nonneg (sq_nonneg k) (sq_nonneg (sin y))]

theorem mul_rho (hk : 0 < k) : k * rho m k = √(m ^ 2 - k ^ 2) := by
  rw [rho, mul_div_cancel₀ _ hk.ne']

/-- `a ≤ (π / 2) F / √(m² - k²)`, from `sin s ≥ 2 s / π`. -/
theorem quarterInv_le (hk : 0 < k) (hkm : k < m) :
    quarterInv m k ≤ π / 2 * angleMax m k / √(m ^ 2 - k ^ 2) := by
  have hπ := pi_pos
  have hρ := rho_pos hk hkm
  set β := 2 / π * rho m k with hβ
  have hβ0 : 0 < β := by positivity
  have hs : ∀ y : ℝ, 0 < √(1 + (β * (π / 2 - y)) ^ 2) := fun y => sqrt_pos.2 (by positivity)
  have hP : ∀ y, HasDerivAt (fun y => -(arsinh (β * (π / 2 - y)) / (k * β)))
      (1 / (k * √(1 + (β * (π / 2 - y)) ^ 2))) y := fun y => by
    have h := ((((hasDerivAt_id y).const_sub (π / 2)).const_mul β).arsinh.div_const (k * β)).neg
    refine h.congr_deriv ?_
    have := (hs y).ne'
    simp only [id_eq, smul_eq_mul]
    field_simp
  have hcont : Continuous fun y => 1 / (k * √(1 + (β * (π / 2 - y)) ^ 2)) :=
    continuous_const.div (by fun_prop) fun y => (mul_pos hk (hs y)).ne'
  have hint : ∫ y in 0..π / 2, 1 / (k * √(1 + (β * (π / 2 - y)) ^ 2))
      = π / 2 * angleMax m k / √(m ^ 2 - k ^ 2) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hP y)
      (hcont.intervalIntegrable _ _), ← mul_rho hk, angleMax]
    have e : β * (π / 2 - 0) = rho m k := by rw [hβ]; field_simp; ring
    rw [e, sub_self, mul_zero, arsinh_zero, hβ]
    field_simp
    ring
  rw [← hint, quarterInv]
  refine intervalIntegral.integral_mono_on (by positivity)
    ((continuous_inv_w hk hkm.le).intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
    fun y hy => one_div_le_one_div_of_le (mul_pos hk (hs y)) ?_
  -- `k √(1 + β² s²) ≤ w`, with `s = π/2 - y`
  have h1 : 2 / π * (π / 2 - y) ≤ cos y := by
    rw [← sin_pi_div_two_sub]
    exact mul_le_sin (by linarith [hy.2]) (by linarith [hy.1])
  have h0 : 0 ≤ 2 / π * (π / 2 - y) := mul_nonneg (by positivity) (by linarith [hy.2])
  have h2 : (2 / π * (π / 2 - y)) ^ 2 ≤ cos y ^ 2 := pow_le_pow_left₀ h0 h1 2
  have h3 : (k * rho m k) ^ 2 = m ^ 2 - k ^ 2 := by rw [mul_rho hk, sq_sqrt_diff hk hkm]
  refine le_sqrt_of_sq_le ?_
  rw [mul_pow, sq_sqrt (by positivity)]
  calc k ^ 2 * (1 + (β * (π / 2 - y)) ^ 2)
      = k ^ 2 + (k * rho m k) ^ 2 * (2 / π * (π / 2 - y)) ^ 2 := by rw [hβ]; ring
    _ ≤ k ^ 2 + (k * rho m k) ^ 2 * cos y ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (k * rho m k))]
    _ = m ^ 2 * cos y ^ 2 + k ^ 2 * sin y ^ 2 := by
        rw [h3]
        linear_combination -k ^ 2 * sin_sq_add_cos_sq y

/-- `tanh F / F = √(m² - k²) / (m F)`. -/
theorem neckConst_eq (hk : 0 < k) (hkm : k < m) :
    neckConst m k = √(m ^ 2 - k ^ 2) / (m * angleMax m k) := by
  have hm := hk.trans hkm
  have h : tanh (angleMax m k) = √(m ^ 2 - k ^ 2) / m := by
    rw [tanh_eq_sinh_div_cosh, cosh_angleMax hk hkm, angleMax, sinh_arsinh, rho]
    field_simp
  rw [neckConst, h, div_div]

/-- If `2 π F² < m² - k²`, the test function `e^{2ix}` beats the sectors `j = 0, 1`. -/
theorem test_lt_neckConst (hk : 0 < k) (hkm : k < m)
    (hF : 2 * π * angleMax m k ^ 2 < m ^ 2 - k ^ 2) :
    4 * quarterInv m k / quarterLength m k < neckConst m k := by
  have hm := hk.trans hkm
  have hF0 := angleMax_pos hk hkm
  have ha0 := quarterInv_pos hk hkm.le
  have hS : 0 < √(m ^ 2 - k ^ 2) := sqrt_pos.2 (sq_diff_pos hk hkm)
  calc 4 * quarterInv m k / quarterLength m k
      ≤ 4 * (π / 2 * angleMax m k / √(m ^ 2 - k ^ 2)) / m :=
        div_le_div₀ (by positivity) (by linarith [quarterInv_le hk hkm]) hm
          (le_quarterLength hk hkm.le)
    _ < neckConst m k := by
        rw [neckConst_eq hk hkm, div_lt_div_iff₀ hm (mul_pos hm hF0), mul_div_assoc',
          div_mul_eq_mul_div, div_lt_iff₀ hS]
        have h2 := sq_sqrt_diff hk hkm
        nlinarith [mul_lt_mul_of_pos_left hF hm]

/-- The Taylor polynomial of `(exp x - 1) / 2` is a lower bound for `sinh x`, `x > 0`. -/
theorem taylor_lt_sinh {x : ℝ} (hx : 0 < x) :
    x / 2 * (1 + x / 2 + x ^ 2 / 6 + x ^ 3 / 24 + x ^ 4 / 120 + x ^ 5 / 720) < sinh x := by
  have h1 := sum_le_exp_of_nonneg hx.le 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1
  have h2 : exp (-x) < 1 := exp_zero ▸ exp_lt_exp.2 (neg_lt_zero.2 hx)
  rw [sinh_eq]
  norm_num at h1
  linarith

/-- `sinh x > 2.51 x` for `x ≥ 2.76`. -/
theorem mul_lt_sinh {x : ℝ} (hx : 2.76 ≤ x) : 2.51 * x < sinh x := by
  have hx0 : 0 < x := by linarith
  refine lt_trans ?_ (taylor_lt_sinh hx0)
  have p2 : (2.76 : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) hx 2
  have p3 : (2.76 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx 3
  have p4 : (2.76 : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by norm_num) hx 4
  have p5 : (2.76 : ℝ) ^ 5 ≤ x ^ 5 := pow_le_pow_left₀ (by norm_num) hx 5
  have key : 5.02 < 1 + x / 2 + x ^ 2 / 6 + x ^ 3 / 24 + x ^ 4 / 120 + x ^ 5 / 720 := by
    norm_num at p2 p3 p4 p5 hx ⊢
    linarith
  linarith [mul_lt_mul_of_pos_left key (half_pos hx0)]

/-- `2 π F² < m² - k²` for all integers `m ≥ 7` and `1 ≤ k < m`. -/
theorem angleMax_sq_lt {m k : ℕ} (hk : 0 < k) (hkm : k < m) (hm : 7 ≤ m) :
    2 * π * angleMax m k ^ 2 < (m : ℝ) ^ 2 - (k : ℝ) ^ 2 := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hkm' : (k : ℝ) < m := Nat.cast_lt.2 hkm
  have hm' : (7 : ℝ) ≤ m := by exact_mod_cast hm
  have hF0 := angleMax_pos hk' hkm'
  set S := √((m : ℝ) ^ 2 - (k : ℝ) ^ 2) with hSdef
  have hS : 0 < S := sqrt_pos.2 (sq_diff_pos hk' hkm')
  have hS2 : S ^ 2 = (m : ℝ) ^ 2 - (k : ℝ) ^ 2 := sq_sqrt_diff hk' hkm'
  -- it is enough that `F < S / 2.51`, that is `S / k < sinh (S / 2.51)`
  have hF : angleMax m k < S / 2.51 := by
    rw [angleMax, ← arsinh_sinh (S / 2.51), arsinh_lt_arsinh]
    change S / k < _
    have hx : 0 < S / 2.51 := by positivity
    have hself : S / 2.51 ≤ sinh (S / 2.51) := self_le_sinh_iff.2 hx.le
    rcases Nat.lt_or_ge k 3 with h3 | h3
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hk2 : (k : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 h3
      have h4 : 2.51 * (S / 2.51) = S := by field_simp
      interval_cases k
      · have h1 : 6.928 ≤ S := by
          by_contra! hlt
          norm_num at hS2 hlt
          nlinarith
        have h2 := mul_lt_sinh (x := S / 2.51) (by rw [le_div_iff₀ (by norm_num)]; linarith)
        rw [h4] at h2
        simpa using h2
      · have h1 : 6.7 ≤ S := by
          by_contra! hlt
          norm_num at hS2 hlt
          nlinarith
        have h5 : 2.66 ≤ S / 2.51 := by rw [le_div_iff₀ (by norm_num)]; linarith
        refine lt_trans ?_ (taylor_lt_sinh hx)
        have h6 : 2.51 < 1 + S / 2.51 / 2 + (S / 2.51) ^ 2 / 6 + (S / 2.51) ^ 3 / 24
            + (S / 2.51) ^ 4 / 120 + (S / 2.51) ^ 5 / 720 := by
          have p2 : (2.66 : ℝ) ^ 2 ≤ (S / 2.51) ^ 2 := pow_le_pow_left₀ (by norm_num) h5 2
          have p3 : 0 < (S / 2.51) ^ 3 := by positivity
          have p4 : 0 < (S / 2.51) ^ 4 := by positivity
          have p5 : 0 < (S / 2.51) ^ 5 := by positivity
          linarith
        have h7 := mul_lt_mul_of_pos_left h6 (half_pos hx)
        push_cast
        linarith
    · have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast h3
      refine lt_of_lt_of_le ?_ hself
      exact div_lt_div_of_pos_left hS (by norm_num) (by linarith)
  have hπ : 2 * π < 6.3 := by linarith [pi_lt_d2]
  have h1 : angleMax m k * 2.51 < S := (lt_div_iff₀ (by norm_num)).1 hF
  have h2 : (angleMax m k * 2.51) ^ 2 < S ^ 2 := pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
  have h3 : 0 < angleMax m k ^ 2 := by positivity
  rw [← hS2]
  nlinarith

/-- **Lower bound for every mode of `τ_{m,k}`, `m ≥ 7`**, matching the test function `e^{2ix}` up to
the factor `1 + 4 a²`. -/
theorem Mode.sharp_lower_bound {m k : ℕ} (hk : 0 < k) (hkm : k < m) (hm : 7 ≤ m)
    (h : Mode m k j lam u v) (hD : Deck m k j u) (hlam : 0 < lam) :
    4 * quarterInv m k / quarterLength m k / (1 + 4 * quarterInv m k ^ 2) ≤ lam := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hkm' : (k : ℝ) < m := Nat.cast_lt.2 hkm
  rcases lt_or_ge j 2 with hj | hj
  · have h1 := test_lt_neckConst hk' hkm' (angleMax_sq_lt hk hkm hm)
    have h2 := h.neck_le hk hkm hD hlam hj
    have ha0 := quarterInv_pos hk' hkm'.le
    have hb0 := quarterLength_pos hk' hkm'.le
    refine (div_le_self (by positivity) ?_).trans (h1.le.trans h2)
    linarith [sq_nonneg (quarterInv m k)]
  · exact h.sharp_sector_le hk' hkm'.le hD.1 hj

end YauFirstEigenvalue.LawsonTau
