module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Data.Int.GCD
public import YauFirstEigenvalue.Inequalities.LawsonTau

/-!
# The immersion `τ_{m,k}`: metric, identifications, self-intersection

This file checks that the weight `w` and the condition `Deck` of `LawsonTau` belong to the map
`τ_{m,k} (x, y) = (cos mx cos y, sin mx cos y, cos kx sin y, sin kx sin y)` into `S³ ⊂ ℝ⁴`.

* `tau_metric`: the induced metric is `w² dx² + dy²`.
* `tau_eq_iff`: for `gcd(m, k) = 1`, two points with `sin y cos y ≠ 0` have the same image exactly
  if they differ by a power of `(x, y) ↦ (x + π, σ y)`. So `τ_{m,k}` is generically one-to-one on
  the torus or Klein bottle: it is not a multiple cover.
* `deck_iff`: `Deck m k j u` says that `e^{ijx} u(y)` is invariant under this identification.
* `tau_double_point`, `tauEmbedded_iff`: for `m ≥ 2` two different points of the surface have the
  same image. So the Clifford torus `τ_{1,1}` is the only embedded `τ_{m,k}`.
* `mode_cos`, `mode_sin`: the coordinates are modes with eigenvalue `2`, that is `-Δ τ = 2 τ`
  (Takahashi's equation for minimal surfaces in `S³`).
-/

@[expose] public section

open Real

namespace YauFirstEigenvalue.LawsonTau

/-- `τ_{m,k} (x, y)`. -/
noncomputable def tau (m k : ℕ) (x y : ℝ) : Fin 4 → ℝ :=
  ![cos (m * x) * cos y, sin (m * x) * cos y, cos (k * x) * sin y, sin (k * x) * sin y]

/-- `∂ₓ τ_{m,k}`. -/
noncomputable def tauX (m k : ℕ) (x y : ℝ) : Fin 4 → ℝ :=
  ![-(m * sin (m * x)) * cos y, m * cos (m * x) * cos y, -(k * sin (k * x)) * sin y,
    k * cos (k * x) * sin y]

/-- `∂_y τ_{m,k}`. -/
noncomputable def tauY (m k : ℕ) (x y : ℝ) : Fin 4 → ℝ :=
  ![-(cos (m * x) * sin y), -(sin (m * x) * sin y), cos (k * x) * cos y, sin (k * x) * cos y]

variable {m k j : ℕ} {x y x' y' : ℝ}

theorem hasDerivAt_tau_x (m k : ℕ) (x y : ℝ) :
    HasDerivAt (fun x => tau m k x y) (tauX m k x y) x := by
  have hc : ∀ n : ℕ, HasDerivAt (fun x : ℝ => cos (n * x)) (-(n * sin (n * x))) x := fun n => by
    simpa [mul_comm] using ((hasDerivAt_id x).const_mul (n : ℝ)).cos
  have hs : ∀ n : ℕ, HasDerivAt (fun x : ℝ => sin (n * x)) (n * cos (n * x)) x := fun n => by
    simpa [mul_comm] using ((hasDerivAt_id x).const_mul (n : ℝ)).sin
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · exact (hc m).mul_const _
  · exact (hs m).mul_const _
  · exact (hc k).mul_const _
  · exact (hs k).mul_const _

theorem hasDerivAt_tau_y (m k : ℕ) (x y : ℝ) :
    HasDerivAt (fun y => tau m k x y) (tauY m k x y) y := by
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · exact ((hasDerivAt_cos y).const_mul _).congr_deriv (by simp [tauY])
  · exact ((hasDerivAt_cos y).const_mul _).congr_deriv (by simp [tauY])
  · exact (hasDerivAt_sin y).const_mul _
  · exact (hasDerivAt_sin y).const_mul _

/-- `τ_{m,k}` maps into the unit sphere. -/
theorem tau_mem_sphere (m k : ℕ) (x y : ℝ) : ∑ i, tau m k x y i ^ 2 = 1 := by
  simp only [Fin.sum_univ_four, tau, Matrix.cons_val]
  linear_combination cos y ^ 2 * sin_sq_add_cos_sq (m * x) + sin y ^ 2 * sin_sq_add_cos_sq (k * x)
    + sin_sq_add_cos_sq y

/-- **The induced metric is `w² dx² + dy²`.** -/
theorem tau_metric (m k : ℕ) (x y : ℝ) : ∑ i, tauX m k x y i ^ 2 = w m k y ^ 2 ∧
    ∑ i, tauX m k x y i * tauY m k x y i = 0 ∧ ∑ i, tauY m k x y i ^ 2 = 1 := by
  simp only [Fin.sum_univ_four, tauX, tauY, Matrix.cons_val, w_sq]
  refine ⟨?_, by ring, ?_⟩
  · linear_combination (m : ℝ) ^ 2 * cos y ^ 2 * sin_sq_add_cos_sq (m * x)
      + (k : ℝ) ^ 2 * sin y ^ 2 * sin_sq_add_cos_sq (k * x)
  · linear_combination sin y ^ 2 * sin_sq_add_cos_sq (m * x)
      + cos y ^ 2 * sin_sq_add_cos_sq (k * x) + sin_sq_add_cos_sq y

/-! ### Identifications -/

/-- `(x, y)` and `(x + a π, y')` have the same image if `cos y' = (-1)^(m a) cos y` and
`sin y' = (-1)^(k a) sin y`. -/
theorem tau_add_int_mul_pi (a : ℤ) (hc : cos y' = (-1) ^ (m * a) * cos y)
    (hs : sin y' = (-1) ^ (k * a) * sin y) : tau m k (x + a * π) y' = tau m k x y := by
  have e : ∀ n : ℕ, (n : ℝ) * (x + a * π) = n * x + ((n * a : ℤ) : ℝ) * π := fun n => by
    push_cast; ring
  have sq : ∀ n : ℤ, ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := fun n => by
    rw [← mul_zpow]; norm_num
  have h1 := sq (m * a)
  have h2 := sq (k * a)
  simp only [tau, e, cos_add_int_mul_pi, sin_add_int_mul_pi, hc, hs]
  congr 1
  · linear_combination cos (m * x) * cos y * h1
  congr 1
  · linear_combination sin (m * x) * cos y * h1
  congr 1
  · linear_combination cos (k * x) * sin y * h2
  congr 1
  linear_combination sin (k * x) * sin y * h2

/-- **The fibres of `τ_{m,k}`** over points with `sin y cos y ≠ 0`, for `gcd(m, k) = 1`. -/
theorem tau_eq_iff (hmk : m.Coprime k) (hc : cos y ≠ 0) (hs : sin y ≠ 0) :
    tau m k x' y' = tau m k x y ↔ ∃ a : ℤ, x' = x + a * π ∧
      cos y' = (-1) ^ (m * a) * cos y ∧ sin y' = (-1) ^ (k * a) * sin y := by
  refine ⟨fun h => ?_, fun ⟨a, hx, h1, h2⟩ => hx ▸ tau_add_int_mul_pi a h1 h2⟩
  have e0 : cos (m * x') * cos y' = cos (m * x) * cos y := congrFun h 0
  have e1 : sin (m * x') * cos y' = sin (m * x) * cos y := congrFun h 1
  have e2 : cos (k * x') * sin y' = cos (k * x) * sin y := congrFun h 2
  have e3 : sin (k * x') * sin y' = sin (k * x) * sin y := congrFun h 3
  have hc' : cos y' ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at e0 e1
    have := sin_sq_add_cos_sq (m * x)
    rw [(mul_eq_zero.1 e0.symm).resolve_right hc, (mul_eq_zero.1 e1.symm).resolve_right hc] at this
    norm_num at this
  have hs' : sin y' ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at e2 e3
    have := sin_sq_add_cos_sq (k * x)
    rw [(mul_eq_zero.1 e2.symm).resolve_right hs, (mul_eq_zero.1 e3.symm).resolve_right hs] at this
    norm_num at this
  -- `m (x' - x)` and `k (x' - x)` are multiples of `π`
  have hm : sin (m * x' - m * x) = 0 := by
    have : sin (m * x' - m * x) * (cos y' * cos y) = 0 := by
      rw [sin_sub]
      linear_combination cos (m * x) * cos y * e1 - sin (m * x) * cos y * e0
    exact (mul_eq_zero.1 this).resolve_right (mul_ne_zero hc' hc)
  have hk : sin (k * x' - k * x) = 0 := by
    have : sin (k * x' - k * x) * (sin y' * sin y) = 0 := by
      rw [sin_sub]
      linear_combination cos (k * x) * sin y * e3 - sin (k * x) * sin y * e2
    exact (mul_eq_zero.1 this).resolve_right (mul_ne_zero hs' hs)
  obtain ⟨p, hp⟩ := sin_eq_zero_iff.1 hm
  obtain ⟨q, hq⟩ := sin_eq_zero_iff.1 hk
  -- so is `x' - x`, by Bézout
  have hb : (m : ℝ) * (m.gcdA k : ℝ) + k * (m.gcdB k : ℝ) = 1 := by
    have := Nat.gcd_eq_gcd_ab m k
    rw [hmk.gcd_eq_one] at this
    exact_mod_cast this.symm
  have hx : x' = x + ((m.gcdA k * p + m.gcdB k * q : ℤ) : ℝ) * π := by
    push_cast
    linear_combination (x - x') * hb - (m.gcdA k : ℝ) * hp - (m.gcdB k : ℝ) * hq
  set a : ℤ := m.gcdA k * p + m.gcdB k * q
  have e : ∀ n : ℕ, (n : ℝ) * (x + a * π) = n * x + ((n * a : ℤ) : ℝ) * π := fun n => by
    push_cast; ring
  have sq : ∀ n : ℤ, ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := fun n => by
    rw [← mul_zpow]; norm_num
  rw [hx, e, cos_add_int_mul_pi] at e0
  rw [hx, e, sin_add_int_mul_pi] at e1
  rw [hx, e, cos_add_int_mul_pi] at e2
  rw [hx, e, sin_add_int_mul_pi] at e3
  refine ⟨a, hx, ?_, ?_⟩
  · linear_combination (-1) ^ (m * a) * (cos (m * x) * e0 + sin (m * x) * e1)
      + (-1) ^ (m * a) * cos y * sin_sq_add_cos_sq (m * x)
      - (-1) ^ (m * a) * (-1) ^ (m * a) * cos y' * sin_sq_add_cos_sq (m * x)
      - cos y' * sq (m * a)
  · linear_combination (-1) ^ (k * a) * (cos (k * x) * e2 + sin (k * x) * e3)
      + (-1) ^ (k * a) * sin y * sin_sq_add_cos_sq (k * x)
      - (-1) ^ (k * a) * (-1) ^ (k * a) * sin y' * sin_sq_add_cos_sq (k * x)
      - sin y' * sq (k * a)

/-- The generator of the identifications: `σ y = -y` (`m` even), `π - y` (`k` even), `y + π`
(both odd). -/
noncomputable def sigma (m k : ℕ) (y : ℝ) : ℝ :=
  if Even m then -y else if Even k then π - y else y + π

theorem tau_sigma (hmk : m.Coprime k) (x y : ℝ) : tau m k (x + π) (sigma m k y) = tau m k x y := by
  have h := tau_add_int_mul_pi (m := m) (k := k) (x := x) (y := y) (y' := sigma m k y) 1
  simp only [mul_one, Int.cast_one, one_mul, zpow_natCast] at h
  unfold sigma at h ⊢
  split_ifs at h ⊢ with hm hk
  · have hk : Odd k := by
      by_contra hk
      have := Nat.dvd_gcd hm.two_dvd (Nat.not_odd_iff_even.1 hk).two_dvd
      rw [hmk.gcd_eq_one] at this
      omega
    exact h (by simp [hm.neg_one_pow]) (by simp [hk.neg_one_pow])
  · exact h (by simp [(Nat.not_even_iff_odd.1 hm).neg_one_pow, cos_pi_sub])
      (by simp [hk.neg_one_pow, sin_pi_sub])
  · exact h (by simp [(Nat.not_even_iff_odd.1 hm).neg_one_pow, cos_add_pi])
      (by simp [(Nat.not_even_iff_odd.1 hk).neg_one_pow, sin_add_pi])

/-- **`Deck` is invariance of `e^{ijx} u(y)`** under `(x, y) ↦ (x, y + 2π)` and
`(x, y) ↦ (x + π, σ y)`. -/
theorem deck_iff {u : ℝ → ℝ} : Deck m k j u ↔ (∀ y, u (y + 2 * π) = u y) ∧
    ∀ x y, cos (j * (x + π)) * u (sigma m k y) = cos (j * x) * u y ∧
      sin (j * (x + π)) * u (sigma m k y) = sin (j * x) * u y := by
  have e : ∀ x : ℝ, (j : ℝ) * (x + π) = j * x + j * π := fun x => by ring
  have sq : ((-1 : ℝ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
  have key : (∀ x y, cos (j * (x + π)) * u (sigma m k y) = cos (j * x) * u y ∧
      sin (j * (x + π)) * u (sigma m k y) = sin (j * x) * u y) ↔
      ∀ y, u (sigma m k y) = (-1) ^ j * u y := by
    simp only [e, cos_add_nat_mul_pi, sin_add_nat_mul_pi]
    refine ⟨fun h y => ?_, fun h x y => ?_⟩
    · have h1 := (h 0 y).1
      simp only [mul_zero, cos_zero, mul_one, one_mul] at h1
      linear_combination (-1) ^ j * h1 - u (sigma m k y) * sq
    · rw [h]
      exact ⟨by linear_combination cos (j * x) * u y * sq,
        by linear_combination sin (j * x) * u y * sq⟩
  rw [key, Deck]
  refine and_congr_right fun _ => ?_
  unfold sigma
  split_ifs <;> rfl

/-- **`τ_{m,k}` is not embedded for `m ≥ 2`**: `(0, 0)` and `(π / m, π)` have the same image, but
all identifications change `x` by a multiple of `π`. -/
theorem tau_double_point (hm : 2 ≤ m) :
    tau m k (π / m) π = tau m k 0 0 ∧ ∀ a : ℤ, π / m ≠ 0 + a * π := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  refine ⟨?_, fun a h => ?_⟩
  · simp [tau, mul_div_cancel₀ _ hm0]
  · have h1 : (a : ℝ) * m = 1 := by
      field_simp at h
      nlinarith [pi_pos]
    have h2 : a * (m : ℤ) = 1 := by exact_mod_cast h1
    have := Int.eq_one_or_neg_one_of_mul_eq_one' h2
    omega

/-! ### The coordinates have eigenvalue `2` -/

/-- `τ_{m,k}` is embedded: points of the parameter plane with the same image are identified by the
group generated by `(x, y) ↦ (x + π, σ y)` and `(x, y) ↦ (x, y + 2π)`. -/
def TauEmbedded (m k : ℕ) : Prop :=
  ∀ x y x' y', tau m k x' y' = tau m k x y → ∃ a : ℤ, x' = x + a * π ∧
    cos y' = (-1) ^ (m * a) * cos y ∧ sin y' = (-1) ^ (k * a) * sin y

/-- The Clifford torus `τ_{1,1}` is embedded. -/
theorem tauEmbedded_one_one : TauEmbedded 1 1 := fun x y x' y' h => by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp only [tau, Nat.cast_one, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h0 h1 h2 h3
  have hs : sin (x' - x) = 0 := by
    have e1 : sin (x' - x) * cos y' = 0 := by
      rw [sin_sub]; linear_combination cos x * h1 - sin x * h0
    have e2 : sin (x' - x) * sin y' = 0 := by
      rw [sin_sub]; linear_combination cos x * h3 - sin x * h2
    linear_combination cos y' * e1 + sin y' * e2 - sin (x' - x) * sin_sq_add_cos_sq y'
  obtain ⟨a, ha⟩ := sin_eq_zero_iff.1 hs
  have hc : cos (x' - x) = (-1) ^ a := by rw [← ha, cos_int_mul_pi]
  rw [cos_sub] at hc
  refine ⟨a, by linear_combination -ha, ?_, ?_⟩
  · rw [Nat.cast_one, one_mul]
    linear_combination cos x' * h0 + sin x' * h1 + cos y * hc - cos y' * sin_sq_add_cos_sq x'
  · rw [Nat.cast_one, one_mul]
    linear_combination cos x' * h2 + sin x' * h3 + sin y * hc - sin y' * sin_sq_add_cos_sq x'

/-- **Among Lawson's surfaces `τ_{m,k}`, `m ≥ k`, only the Clifford torus is embedded.** -/
theorem tauEmbedded_iff (hk : 0 < k) (hkm : k ≤ m) : TauEmbedded m k ↔ m = 1 ∧ k = 1 := by
  refine ⟨fun h => ?_, fun ⟨hm, hk⟩ => hm ▸ hk ▸ tauEmbedded_one_one⟩
  have hm : ¬2 ≤ m := fun hm => by
    obtain ⟨h1, h2⟩ := tau_double_point (k := k) hm
    obtain ⟨a, ha, -⟩ := h _ _ _ _ h1
    exact h2 a ha
  omega

/-- `e^{imx} cos y` has eigenvalue `2`. -/
theorem mode_cos {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m) :
    Mode m k m 2 cos fun y => -(w m k y * sin y) where
  deriv y := by
    have := (w_pos (Nat.cast_pos.2 hk) (Nat.cast_le.2 hkm : (k : ℝ) ≤ m) y).ne'
    exact (hasDerivAt_cos y).congr_deriv (by field_simp)
  flux := hasDerivAt_flux_cos (Nat.cast_pos.2 hk) (Nat.cast_le.2 hkm)
  ne_zero := ⟨0, by simp⟩

/-- `e^{ikx} sin y` has eigenvalue `2`. -/
theorem mode_sin {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m) :
    Mode m k k 2 sin fun y => w m k y * cos y where
  deriv y := by
    have := (w_pos (Nat.cast_pos.2 hk) (Nat.cast_le.2 hkm : (k : ℝ) ≤ m) y).ne'
    exact (hasDerivAt_sin y).congr_deriv (by field_simp)
  flux := hasDerivAt_flux_sin (Nat.cast_pos.2 hk) (Nat.cast_le.2 hkm)
  ne_zero := ⟨π / 2, by simp⟩

end YauFirstEigenvalue.LawsonTau
