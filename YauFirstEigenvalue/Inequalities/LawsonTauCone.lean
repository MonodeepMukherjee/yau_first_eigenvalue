module

public import YauFirstEigenvalue.Inequalities.LawsonTauImmersion

/-!
# Yau's bound `λ₁ ≥ 2` and the cone angle `2π`

For `α, β > 0` let `S³(α, β)` be the sphere with the metric
`dy² + α² cos² y dθ₁² + β² sin² y dθ₂²`, `0 ≤ y ≤ π / 2`. It has constant curvature `1` away from
two circles, where the cone angles are `2πα` and `2πβ`; its curvature is `≥ 1` in the sense of
Alexandrov exactly if `α, β ≤ 1`. The torus `T_{α,β} = {θ₁ = θ₂ mod π}` is embedded and minimal.
Its metric is `w² dx² + dy²` with `w² = α² cos² y + β² sin² y` and `(x, y) ~ (x + π, y + π)`.

For odd coprime `m`, `k` the map `(θ₁, θ₂) ↦ (m θ₁, k θ₂)` is a branched covering
`S³(m, k) → S³` that sends `T_{m,k}` isometrically onto `τ_{m,k}`. So the immersed torus `τ_{m,k}`
is an embedded minimal torus in a cone sphere with too large cone angles.

* `Mode.cone_le`: for `k ≤ m ≤ 1` every nonconstant mode of `T_{m,k}` has
  `min (1 + 1 / m²) (2 + 2 k² / m²) ≤ λ`. For `m = k` this is an equality.
* `Mode.two_le`: so `2 ≤ λ` if both cone angles are at most `2π`.
* `rayleigh_cos_lt_two`: if a cone angle is larger than `2π`, a coordinate function has Rayleigh
  quotient `< 2`.

The comparison functions are the coordinates `cos y`, `sin y` in the sector `j = 1` and the
derivative `w' ~ sin y cos y / w`, a Jacobi function, in the sector `j = 0`. `LawsonTauSpectrum`
states the threshold for `λ₁`: `λ₁(T_{α,β}) ≥ 2` if and only if `α, β ≤ 1`.
-/

@[expose] public section

open Real Set Filter Topology

namespace YauFirstEigenvalue.LawsonTau

variable {m k lam : ℝ} {j : ℕ} {u v : ℝ → ℝ}

/-- `e^{ijx} u(y)` is a function on the torus `T_{α,β}`, where `(x, y) ~ (x + π, y + π)`. -/
def TorusDeck (j : ℕ) (u : ℝ → ℝ) : Prop := ∀ y, u (y + π) = (-1) ^ j * u y

theorem TorusDeck.periodic (h : TorusDeck j u) (y : ℝ) : u (y + 2 * π) = u y := by
  rw [two_mul, ← add_assoc, h, h, ← mul_assoc, ← mul_pow]
  norm_num

/-- For odd `m`, `k` the torus `T_{m,k}` carries the same functions as `τ_{m,k}`. -/
theorem deck_iff_torusDeck {m k : ℕ} (hm : Odd m) (hk : Odd k) : Deck m k j u ↔ TorusDeck j u := by
  unfold Deck
  rw [ite_eq_right (Nat.not_even_iff_odd.2 hm), ite_eq_right (Nat.not_even_iff_odd.2 hk)]
  exact ⟨fun h => h.2, fun h => ⟨h.periodic, h⟩⟩

/-! ### The sector `j = 0`: a Jacobi function -/

/-- `p = sin y cos y / w`, a constant multiple of `w'`. -/
noncomputable def jac (m k y : ℝ) : ℝ := sin y * cos y / w m k y

/-- The flux `w p'`. -/
noncomputable def jacFlux (m k y : ℝ) : ℝ :=
  (m ^ 2 * cos y ^ 4 - k ^ 2 * sin y ^ 4) / w m k y ^ 2

theorem hasDerivAt_sin_mul_cos (y : ℝ) :
    HasDerivAt (fun y => sin y * cos y) (cos y ^ 2 - sin y ^ 2) y :=
  ((hasDerivAt_sin y).mul (hasDerivAt_cos y)).congr_deriv (by ring)

theorem hasDerivAt_jac (hk : 0 < k) (hkm : k ≤ m) (y : ℝ) :
    HasDerivAt (jac m k) (jacFlux m k y / w m k y) y := by
  have h0 := (w_pos hk hkm y).ne'
  refine ((hasDerivAt_sin_mul_cos y).div (hasDerivAt_w hk hkm y) h0).congr_deriv ?_
  rw [jacFlux]
  field_simp
  linear_combination (cos y ^ 2 - sin y ^ 2) * w_sq m k y

/-- **`-Δ p = (2 + 2 m² k² / w⁴) p`.** The factor is `2 + |A|²` for the second fundamental form
`A` of the surface, so `p` is a Jacobi function. -/
theorem hasDerivAt_jacFlux (hk : 0 < k) (hkm : k ≤ m) (y : ℝ) :
    HasDerivAt (jacFlux m k)
      (-((2 + 2 * m ^ 2 * k ^ 2 / w m k y ^ 4) * w m k y * jac m k y)) y := by
  have h0 := (w_pos hk hkm y).ne'
  have hD : ∀ y, w m k y ^ 2 ≠ 0 := fun y => pow_ne_zero 2 (w_pos hk hkm y).ne'
  have hD1 : HasDerivAt (fun y => w m k y ^ 2) (-(2 * (m ^ 2 - k ^ 2) * cos y * sin y)) y := by
    refine ((hasDerivAt_w hk hkm y).pow 2).congr_deriv ?_
    push_cast
    field_simp
  have hN : HasDerivAt (fun y => m ^ 2 * cos y ^ 4 - k ^ 2 * sin y ^ 4)
      (-(4 * m ^ 2 * cos y ^ 3 * sin y) - 4 * k ^ 2 * sin y ^ 3 * cos y) y := by
    refine ((((hasDerivAt_cos y).pow 4).const_mul (m ^ 2)).sub
      (((hasDerivAt_sin y).pow 4).const_mul (k ^ 2))).congr_deriv ?_
    push_cast
    ring
  refine (hN.div hD1 (hD y)).congr_deriv ?_
  have e : jac m k y = sin y * cos y / w m k y := rfl
  have h4 : w m k y ^ 4 = (m ^ 2 * cos y ^ 2 + k ^ 2 * sin y ^ 2) ^ 2 := by
    rw [← w_sq]; ring
  rw [e]
  field_simp
  rw [h4, w_sq]
  linear_combination (-(2 * m ^ 2 * k ^ 2 * (sin y * cos y) * (sin y ^ 2 + cos y ^ 2 + 1))) *
    sin_sq_add_cos_sq y

theorem Mode.flux_zero (h : Mode m k 0 lam u v) (y : ℝ) :
    HasDerivAt v (-(lam * w m k y * u y)) y :=
  (h.flux y).congr_deriv (by simp)

/-- Rotation invariant modes that vanish on both circles `y = 0` and `y = π / 2`. -/
theorem Mode.jac_le (hk : 0 < k) (hkm : k ≤ m) (h : Mode m k 0 lam u v) (h0 : u 0 = 0)
    (h1 : u (π / 2) = 0) : 2 + 2 * k ^ 2 / m ^ 2 ≤ lam := by
  have hπ := pi_pos
  obtain ⟨u', v', h', a, b, ha0, hab, hb1, ha, hb, hpos⟩ :=
    h.exists_nodal hk hkm (by positivity) h0 h1
  have hin : ∀ y ∈ Ioo a b, 0 < jac m k y := fun y hy =>
    div_pos (mul_pos (sin_pos_of_pos_of_lt_pi (by linarith [hy.1]) (by linarith [hy.2]))
      (cos_pos_of_mem_Ioo ⟨by linarith [hy.1], by linarith [hy.2]⟩)) (w_pos hk hkm y)
  have hcl : ∀ y ∈ Icc a b, 0 ≤ jac m k y := fun y hy =>
    div_nonneg (mul_nonneg
      (sin_nonneg_of_nonneg_of_le_pi (by linarith [hy.1]) (by linarith [hy.2]))
      (cos_nonneg_of_mem_Icc ⟨by linarith [hy.1], by linarith [hy.2]⟩)) (w_pos hk hkm y).le
  refine h'.barta_nodal hk hkm hab ha hb hpos (hasDerivAt_jac hk hkm) (hasDerivAt_jacFlux hk hkm)
    (fun y hy => ?_) hin (hcl a (left_mem_Icc.2 hab.le)) (hcl b (right_mem_Icc.2 hab.le))
  have hw := w_pos hk hkm y
  have hm := hk.trans_le hkm
  have hle : 2 * k ^ 2 / m ^ 2 ≤ 2 * m ^ 2 * k ^ 2 / w m k y ^ 4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le (w_le hk hkm y) 4)
      (show 0 ≤ 2 * k ^ 2 by positivity)
    linarith
  have h2 := mul_le_mul_of_nonneg_right hle (mul_pos hw (hin y hy)).le
  rw [Nat.cast_zero, zero_pow two_ne_zero, zero_div, zero_sub]
  linarith

/-- Rotation invariant modes that are critical on both circles. Here the flux `v = w u'` vanishes
at `0` and `π / 2`, solves `(v' / w)' = -lam v / w`, and is compared with `sin y cos y`. -/
theorem Mode.dual_le (hk : 0 < k) (hkm : k ≤ m) (h : Mode m k 0 lam u v) (hlam : 0 < lam)
    (h0 : v 0 = 0) (h1 : v (π / 2) = 0) : 3 + k ^ 2 / m ^ 2 ≤ lam := by
  have hπ := pi_pos
  obtain ⟨r, hr, hvr⟩ : ∃ r ∈ Ioo 0 (π / 2), v r ≠ 0 := by
    by_contra! hc
    have hr : π / 4 ∈ Ioo 0 (π / 2) := ⟨by positivity, by linarith⟩
    have e : v =ᶠ[𝓝 (π / 4)] fun _ => 0 := eventually_of_mem (isOpen_Ioo.mem_nhds hr) hc
    have h2 := (h.flux_zero _).unique ((hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq e)
    exact h.no_double_zero hk hkm ((mul_eq_zero.1 (neg_eq_zero.1 h2)).resolve_left
      (mul_pos hlam (w_pos hk hkm _)).ne') (hc _ hr)
  wlog hpos : 0 < v r generalizing u v
  · exact this h.neg (by simp [h0]) (by simp [h1]) (neg_ne_zero.2 hvr)
      (neg_pos.2 (lt_of_le_of_ne (not_lt.1 hpos) hvr))
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun y => (h.flux y).continuousAt
  obtain ⟨a, b, ha, hab, hb, -, -, hin, hva, hvb⟩ := CohomogeneityOne.exists_nodal_interval
    (by positivity) hvc.continuousOn (Ioo_subset_Icc_self hr) hpos
  have hva : v a = 0 := hva.elim id fun e => e ▸ h0
  have hvb : v b = 0 := hvb.elim id fun e => e ▸ h1
  by_contra! hlt
  have hm := hk.trans_le hkm
  -- the flux of the comparison function `sin y cos y`
  have hχ : ∀ y, HasDerivAt (fun y => (cos y ^ 2 - sin y ^ 2) / w m k y)
      (-(sin y * cos y / w m k y *
        (4 - (m ^ 2 - k ^ 2) * (cos y ^ 2 - sin y ^ 2) / w m k y ^ 2))) y := fun y => by
    have hw := (w_pos hk hkm y).ne'
    refine ((((hasDerivAt_cos y).pow 2).sub ((hasDerivAt_sin y).pow 2)).div
      (hasDerivAt_w hk hkm y) hw).congr_deriv ?_
    simp only [Pi.sub_apply, Pi.pow_apply]
    push_cast
    field_simp
    ring
  have hd : ∀ y, HasDerivAt
      (fun y => v y * ((cos y ^ 2 - sin y ^ 2) / w m k y) + lam * (u y * (sin y * cos y)))
      (v y * (sin y * cos y) / w m k y *
        (lam - (4 - (m ^ 2 - k ^ 2) * (cos y ^ 2 - sin y ^ 2) / w m k y ^ 2))) y := fun y => by
    have hw := (w_pos hk hkm y).ne'
    refine (((h.flux_zero y).mul (hχ y)).add
      (((h.deriv y).mul (hasDerivAt_sin_mul_cos y)).const_mul lam)).congr_deriv ?_
    field_simp
    ring
  have hs : ∀ y ∈ Icc a b, 0 ≤ sin y * cos y := fun y hy => mul_nonneg
    (sin_nonneg_of_nonneg_of_le_pi (by linarith [hy.1]) (by linarith [hy.2]))
    (cos_nonneg_of_mem_Icc ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  have hanti : StrictAntiOn
      (fun y => v y * ((cos y ^ 2 - sin y ^ 2) / w m k y) + lam * (u y * (sin y * cos y)))
      (Icc a b) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun y _ => (hd y).continuousAt.continuousWithinAt) fun y hy => ?_
    rw [interior_Icc] at hy
    rw [(hd y).deriv]
    have hw := w_pos hk hkm y
    have hsc : 0 < sin y * cos y := mul_pos
      (sin_pos_of_pos_of_lt_pi (by linarith [hy.1]) (by linarith [hy.2]))
      (cos_pos_of_mem_Ioo ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    refine mul_neg_of_pos_of_neg (div_pos (mul_pos (hin y hy) hsc) hw) ?_
    -- `(m² - k²) (cos² - sin²) / w² ≤ 1 - k² / m²`
    have hle : (m ^ 2 - k ^ 2) * (cos y ^ 2 - sin y ^ 2) / w m k y ^ 2 ≤ 1 - k ^ 2 / m ^ 2 := by
      rw [div_le_iff₀ (by positivity), one_sub_div (by positivity), div_mul_eq_mul_div,
        le_div_iff₀ (by positivity), w_sq]
      have h2 : 0 ≤ m ^ 2 - k ^ 2 := sub_nonneg.2 (pow_le_pow_left₀ hk.le hkm 2)
      have h3 : 0 ≤ (m ^ 2 - k ^ 2) * ((m ^ 2 + k ^ 2) * sin y ^ 2) := by positivity
      linarith
    linarith
  have hend := hanti (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab
  simp only [hva, hvb, zero_mul, zero_add] at hend
  -- the signs of `u` at the ends
  have hua : u a ≤ 0 := by
    have h2 := deriv_nonneg_left hab (h.flux_zero a) (fun y hy => (hin y hy).le) hva
    by_contra! hc
    linarith [mul_pos (mul_pos hlam (w_pos hk hkm a)) hc]
  have hub : 0 ≤ u b := by
    have h2 := deriv_nonpos_right hab (h.flux_zero b) (fun y hy => (hin y hy).le) hvb
    by_contra! hc
    linarith [mul_neg_of_pos_of_neg (mul_pos hlam (w_pos hk hkm b)) hc]
  have h2 := mul_nonneg hub (hs b (right_mem_Icc.2 hab.le))
  have h3 := mul_nonpos_of_nonpos_of_nonneg hua (hs a (left_mem_Icc.2 hab.le))
  nlinarith [mul_nonneg hlam.le h2, mul_nonpos_of_nonneg_of_nonpos hlam.le h3]

/-! ### The sector `j = 1`: the coordinates -/

/-- `(1 / m² - 1) w ≤ (1 - k²) / w` for `k ≤ m ≤ 1`. -/
theorem cone_potential_le (hk : 0 < k) (hkm : k ≤ m) (hm : m ≤ 1) (y : ℝ) :
    (1 / m ^ 2 - 1) * w m k y ≤ (1 - m ^ 2) / w m k y := by
  have hw := w_pos hk hkm y
  have hm0 := hk.trans_le hkm
  have h1 : 0 ≤ 1 - m ^ 2 := sub_nonneg.2 (pow_le_one₀ hm0.le hm)
  have h2 : w m k y ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hw.le (w_le hk hkm y) 2
  rw [le_div_iff₀ hw, div_sub_one (by positivity), mul_assoc, ← sq, div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left h2 h1

theorem Mode.coord_le_of_cos (hk : 0 < k) (hkm : k ≤ m) (hm : m ≤ 1) (h : Mode m k 1 lam u v)
    (h0 : u (-(π / 2)) = 0) (h1 : u (π / 2) = 0) : 1 + 1 / m ^ 2 ≤ lam := by
  have hπ := pi_pos
  obtain ⟨u', v', h', a, b, ha0, hab, hb1, ha, hb, hpos⟩ :=
    h.exists_nodal hk hkm (by linarith) h0 h1
  have hin : ∀ y ∈ Ioo a b, 0 < cos y := fun y hy =>
    cos_pos_of_mem_Ioo ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hcl : ∀ y ∈ Icc a b, 0 ≤ cos y := fun y hy =>
    cos_nonneg_of_mem_Icc ⟨by linarith [hy.1], by linarith [hy.2]⟩
  refine h'.barta_nodal hk hkm hab ha hb hpos (fun y => (hasDerivAt_cos y).congr_deriv ?_)
    (hasDerivAt_flux_cos hk hkm) (fun y hy => mul_le_mul_of_nonneg_right ?_ (hin y hy).le) hin
    (hcl a (left_mem_Icc.2 hab.le)) (hcl b (right_mem_Icc.2 hab.le))
  · have := (w_pos hk hkm y).ne'
    field_simp
  · have h2 := cone_potential_le hk hkm hm y
    rw [sub_div] at h2
    norm_num at h2 ⊢
    linarith

theorem Mode.coord_le_of_sin (hk : 0 < k) (hkm : k ≤ m) (hm : m ≤ 1) (h : Mode m k 1 lam u v)
    (h0 : u 0 = 0) (h1 : u π = 0) : 1 + 1 / m ^ 2 ≤ lam := by
  obtain ⟨u', v', h', a, b, ha0, hab, hb1, ha, hb, hpos⟩ := h.exists_nodal hk hkm pi_pos h0 h1
  have hin : ∀ y ∈ Ioo a b, 0 < sin y := fun y hy =>
    sin_pos_of_pos_of_lt_pi (by linarith [hy.1]) (by linarith [hy.2])
  have hcl : ∀ y ∈ Icc a b, 0 ≤ sin y := fun y hy =>
    sin_nonneg_of_nonneg_of_le_pi (by linarith [hy.1]) (by linarith [hy.2])
  refine h'.barta_nodal hk hkm hab ha hb hpos (fun y => (hasDerivAt_sin y).congr_deriv ?_)
    (hasDerivAt_flux_sin hk hkm) (fun y hy => mul_le_mul_of_nonneg_right ?_ (hin y hy).le) hin
    (hcl a (left_mem_Icc.2 hab.le)) (hcl b (right_mem_Icc.2 hab.le))
  · have := (w_pos hk hkm y).ne'
    field_simp
  · have h2 := cone_potential_le hk hkm hm y
    have h3 : k ^ 2 / w m k y ≤ m ^ 2 / w m k y :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hk.le hkm 2) (w_pos hk hkm y).le
    rw [sub_div] at h2
    norm_num at h2 ⊢
    linarith

/-! ### Yau's bound up to the threshold -/

/-- **Lower bound for every nonconstant mode of `T_{m,k}`, `k ≤ m ≤ 1`.** It is attained for
`m = k`. -/
theorem Mode.cone_le (hk : 0 < k) (hkm : k ≤ m) (hm : m ≤ 1) (h : Mode m k j lam u v)
    (hD : TorusDeck j u) (hlam : 0 < lam) :
    min (1 + 1 / m ^ 2) (2 + 2 * k ^ 2 / m ^ 2) ≤ lam := by
  have hm0 := hk.trans_le hkm
  have hπ := pi_pos
  rcases lt_or_ge j 2 with hj | hj
  · -- `u(y) - u(-y)`
    have hsub : ∀ y, u (y - π) = (-1) ^ j * u y := fun y => by
      have h1 := hD (y - π)
      rw [sub_add_cancel] at h1
      rw [h1, ← mul_assoc, ← mul_pow]
      norm_num
    interval_cases j
    · refine (min_le_right _ _).trans ?_
      have hper : ∀ y, u (y - π) = u y := by simpa using hsub
      by_cases hne : ∃ y, u y + -1 * u (-y) ≠ 0
      · refine (h.combine (-1) hne).jac_le hk hkm (by simp) ?_
        have h1 := hper (π / 2)
        rw [show π / 2 - π = -(π / 2) by ring] at h1
        change u (π / 2) + -1 * u (-(π / 2)) = 0
        rw [h1]; ring
      · push Not at hne
        have hev : ∀ y, u (-y) = u y := fun y => by linarith [hne y]
        have hv0 : v 0 = 0 := h.flux_eq_zero hk hkm fun y => by simpa using hev y
        have hv1 : v (π / 2) = 0 := h.flux_eq_zero hk hkm fun y => by
          rw [show 2 * (π / 2) - y = -(y - π) by ring, hev, hper]
        refine le_trans ?_ (h.dual_le hk hkm hlam hv0 hv1)
        have h1 : k ^ 2 / m ^ 2 ≤ 1 :=
          (div_le_one (by positivity)).2 (pow_le_pow_left₀ hk.le hkm 2)
        rw [mul_div_assoc]
        linarith
    · refine (min_le_left _ _).trans ?_
      have hanti : ∀ y, u (y - π) = -u y := by simpa using hsub
      by_cases hne : ∃ y, u y + -1 * u (-y) ≠ 0
      · refine (h.combine (-1) hne).coord_le_of_sin hk hkm hm (by simp) ?_
        have h1 := hanti π
        have h2 := hanti 0
        rw [sub_self] at h1
        rw [zero_sub] at h2
        change u π + -1 * u (-π) = 0
        linarith
      · push Not at hne
        have h1 := hne (π / 2)
        have h2 := hanti (π / 2)
        rw [show π / 2 - π = -(π / 2) by ring] at h2
        exact h.coord_le_of_cos hk hkm hm (by linarith) (by linarith)
  · refine (min_le_left _ _).trans (le_trans ?_ (h.sector_le hk hkm hD.periodic))
    have h1 : (4 : ℝ) ≤ (j : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ j := by exact_mod_cast hj
      nlinarith
    have h2 : m ^ 2 ≤ 1 := pow_le_one₀ hm0.le hm
    rw [one_add_div (by positivity)]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem w_swap (y : ℝ) : w k m y = w m k (π / 2 - y) := by
  simp [w, cos_pi_div_two_sub, sin_pi_div_two_sub, add_comm]

/-- `y ↦ π / 2 - y` exchanges the two circles. -/
theorem Mode.swap (h : Mode k m j lam u v) :
    Mode m k j lam (fun y => u (π / 2 - y)) (fun y => -v (π / 2 - y)) where
  deriv y := by
    have h1 := (h.deriv (π / 2 - y)).comp_const_sub (π / 2) y
    refine h1.congr_deriv ?_
    rw [w_swap, sub_sub_cancel, neg_div]
  flux y := by
    have h1 := ((h.flux (π / 2 - y)).comp_const_sub (π / 2) y).neg
    refine h1.congr_deriv ?_
    rw [w_swap, sub_sub_cancel, neg_neg]
  ne_zero := by
    obtain ⟨y, hy⟩ := h.ne_zero
    exact ⟨π / 2 - y, by simpa using hy⟩

theorem TorusDeck.swap (h : TorusDeck j u) : TorusDeck j fun y => u (π / 2 - y) := fun y => by
  have h1 := h (π / 2 - (y + π))
  rw [show π / 2 - (y + π) + π = π / 2 - y by ring] at h1
  change u (π / 2 - (y + π)) = (-1) ^ j * u (π / 2 - y)
  rw [h1, ← mul_assoc, ← mul_pow]
  norm_num

/-- **Yau's bound for `T_{α,β}`**: if both cone angles are at most `2π`, every nonconstant mode has
`2 ≤ lam`. -/
theorem Mode.two_le {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hα1 : α ≤ 1) (hβ1 : β ≤ 1)
    (h : Mode α β j lam u v) (hD : TorusDeck j u) (hlam : 0 < lam) : 2 ≤ lam := by
  wlog hle : β ≤ α generalizing α β u v
  · exact this hβ hα hβ1 hα1 h.swap hD.swap (le_of_not_ge hle)
  refine le_trans (le_min ?_ ?_) (h.cone_le hβ hle hα1 hD hlam)
  · have : 1 ≤ 1 / α ^ 2 := (one_le_div (by positivity)).2 (pow_le_one₀ hα.le hα1)
    linarith
  · have : 0 ≤ 2 * β ^ 2 / α ^ 2 := by positivity
    linarith

/-- If a cone angle is larger than `2π`, the function `e^{ix} cos y` has quotient `< 2`. -/
theorem rayleigh_cos_lt_two (hk : 0 < k) (hkm : k ≤ m) (hm : 1 < m) :
    rayleigh m k 1 cos (fun y => -sin y) < 2 := by
  have hw := w_pos hk hkm
  have hcw : Continuous (w m k) := continuous_w
  have hw0 : ∀ y, w m k y ≠ 0 := fun y => (hw y).ne'
  have hB : 0 < ∫ y in 0..2 * π, w m k y * cos y ^ 2 := by
    refine intervalIntegral.integral_pos (by positivity) (by fun_prop)
      (fun y _ => mul_nonneg (hw y).le (sq_nonneg _))
      ⟨0, ⟨le_rfl, by positivity⟩, by simpa using hw 0⟩
  have hC : 0 < ∫ y in 0..2 * π, cos y ^ 2 / w m k y := by
    refine intervalIntegral.integral_pos (by positivity)
      (Continuous.continuousOn (by fun_prop (disch := assumption)))
      (fun y _ => div_nonneg (sq_nonneg _) (hw y).le)
      ⟨0, ⟨le_rfl, by positivity⟩, by simpa using hw 0⟩
  rw [rayleigh, div_lt_iff₀ hB, rayleigh_cos_num hk hkm]
  have h1 : 0 < m ^ 2 - ((1 : ℕ) : ℝ) ^ 2 := by
    push_cast
    nlinarith
  linarith [mul_pos h1 hC]

/-- `e^{ix} cos y` is a function on `T_{α,β}`; its mean is zero because `j = 1`. -/
theorem torusDeck_cos : TorusDeck 1 cos := fun y => by simp [cos_add_pi]

end YauFirstEigenvalue.LawsonTau
