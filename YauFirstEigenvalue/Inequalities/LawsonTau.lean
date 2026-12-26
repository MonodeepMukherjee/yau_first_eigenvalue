module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import YauFirstEigenvalue.Inequalities.CohomogeneityOne

/-!
# The first eigenvalue of Lawson's ruled minimal surfaces `τ_{m,k}`

`τ_{m,k} (x, y) = (e^{imx} cos y, e^{ikx} sin y)`, `gcd(m, k) = 1`, `m ≥ k ≥ 1`, is a minimal torus
(`m k` odd) or Klein bottle in `S³` with metric `w² dx² + dy²`, `w² = m² cos² y + k² sin² y`. It is
embedded only for `m = k = 1`, the Clifford torus.

Separation of variables turns `-Δ φ = λ φ` into modes `φ = e^{ijx} u(y)` with
`(w u')' = (j² / w - λ w) u`, where `u` obeys one parity rule, the deck condition. A `Mode` is a
solution of this equation, `Deck` the parity rule. Results for `k < m`:

* `hasDerivAt_coshAngle`, `hasDerivAt_sinAngle`: `f = arsinh (ρ cos y)` and `g = arcsin (κ sin y)`
  satisfy `-Δ f = tanh f` and `-Δ g = tan g` exactly.
* `Mode.barta`, `Mode.barta_circle`: Barta's comparison on a nodal interval and on the circle.
* `Mode.sector_le`: `j² / m² ≤ λ`.
* `Mode.lower_bound`: every mode with `λ > 0` has `λ ≥ min (4 / m²) (tanh F / F)`,
  `F = arsinh ρ = arcosh (m / k)`.
* `rayleigh_cos_lt_one`: the test function `e^{ijx} cos y`, `j = m mod 2`, lives on the surface and
  has Rayleigh quotient `< 1`.

`LawsonTauSharp` has a lower bound that is sharp as `m → ∞`. `LawsonTauSpectrum` proves separation
of variables and turns these bounds into statements about `λ₁`: `λ₁ = 2` for the Clifford torus and
`λ₁ < 1 = n / 2` for all other `τ_{m,k}`. The surfaces with `m > 1` are immersed and not embedded,
so they do not contradict Yau's conjecture.
-/

@[expose] public section

open Real Set Filter Topology

namespace YauFirstEigenvalue.LawsonTau

variable {m k lam : ℝ} {j : ℕ} {u v : ℝ → ℝ}

/-- The length `|∂ₓ τ_{m,k}|`. -/
noncomputable def w (m k y : ℝ) : ℝ := √(m ^ 2 * cos y ^ 2 + k ^ 2 * sin y ^ 2)

theorem w_sq (m k y : ℝ) : w m k y ^ 2 = m ^ 2 * cos y ^ 2 + k ^ 2 * sin y ^ 2 :=
  sq_sqrt (by positivity)

theorem le_w (hk : 0 < k) (hkm : k ≤ m) (y : ℝ) : k ≤ w m k y := by
  refine le_sqrt_of_sq_le ?_
  nlinarith [sin_sq_add_cos_sq y, mul_nonneg (sq_nonneg (cos y))
    (sub_nonneg.2 (pow_le_pow_left₀ hk.le hkm 2))]

theorem w_pos (hk : 0 < k) (hkm : k ≤ m) (y : ℝ) : 0 < w m k y := hk.trans_le (le_w hk hkm y)

theorem w_le (hk : 0 < k) (hkm : k ≤ m) (y : ℝ) : w m k y ≤ m := by
  refine sqrt_le_iff.2 ⟨hk.le.trans hkm, ?_⟩
  nlinarith [sin_sq_add_cos_sq y, mul_nonneg (sq_nonneg (sin y))
    (sub_nonneg.2 (pow_le_pow_left₀ hk.le hkm 2))]

theorem w_neg (y : ℝ) : w m k (-y) = w m k y := by simp [w]

theorem w_add_pi (y : ℝ) : w m k (y + π) = w m k y := by simp [w, cos_add_pi, sin_add_pi]

theorem continuous_w : Continuous (w m k) := by unfold w; fun_prop

theorem sector_potential_le (hk : 0 < k) (hkm : k ≤ m) (j : ℕ) (y : ℝ) :
    (j : ℝ) ^ 2 / m ^ 2 * w m k y ≤ (j : ℝ) ^ 2 / w m k y := by
  have hw := w_pos hk hkm y
  have hm := hk.trans_le hkm
  rw [le_div_iff₀ hw, mul_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (by nlinarith [w_le hk hkm y]) (by positivity)

/-- The flux `w φ'` of a `2π`-periodic function is `2π`-periodic. -/
theorem flux_periodic (hk : 0 < k) (hkm : k ≤ m) {φ ψ : ℝ → ℝ}
    (hφ : ∀ y, HasDerivAt φ (ψ y / w m k y) y) (hper : ∀ y, φ (y + 2 * π) = φ y) (y : ℝ) :
    ψ (y + 2 * π) = ψ y := by
  have h1 := (hφ (y + 2 * π)).comp_add_const y (2 * π)
  simp only [hper] at h1
  have h2 := h1.unique (hφ y)
  have h3 : w m k (y + 2 * π) = w m k y := by simp [w]
  rw [h3] at h2
  exact (div_left_inj₀ (w_pos hk hkm y).ne').1 h2

/-! ### Two exact semilinear equations on the surface -/

/-- `ρ = √(m² - k²) / k`. -/
noncomputable def rho (m k : ℝ) : ℝ := √(m ^ 2 - k ^ 2) / k

/-- `κ = √(m² - k²) / m`. -/
noncomputable def kap (m k : ℝ) : ℝ := √(m ^ 2 - k ^ 2) / m

/-- `f = arsinh (ρ cos y)`; equivalently `w = k cosh f`. -/
noncomputable def coshAngle (m k y : ℝ) : ℝ := arsinh (rho m k * cos y)

/-- `g = arcsin (κ sin y)`; equivalently `w = m cos g`. -/
noncomputable def sinAngle (m k y : ℝ) : ℝ := arcsin (kap m k * sin y)

theorem sq_diff_pos (hk : 0 < k) (hkm : k < m) : 0 < m ^ 2 - k ^ 2 :=
  sub_pos.2 (pow_lt_pow_left₀ hkm hk.le two_ne_zero)

theorem rho_pos (hk : 0 < k) (hkm : k < m) : 0 < rho m k :=
  div_pos (sqrt_pos.2 (sq_diff_pos hk hkm)) hk

theorem kap_pos (hk : 0 < k) (hkm : k < m) : 0 < kap m k :=
  div_pos (sqrt_pos.2 (sq_diff_pos hk hkm)) (hk.trans hkm)

theorem sq_sqrt_diff (hk : 0 < k) (hkm : k < m) : √(m ^ 2 - k ^ 2) ^ 2 = m ^ 2 - k ^ 2 :=
  sq_sqrt (sq_diff_pos hk hkm).le

/-- `w = k cosh f`. -/
theorem w_eq_cosh (hk : 0 < k) (hkm : k < m) (y : ℝ) : w m k y = k * cosh (coshAngle m k y) := by
  rw [coshAngle, cosh_arsinh, w, sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  have h := sq_sqrt_diff hk hkm
  rw [mul_mul_mul_comm, mul_self_sqrt (by positivity), rho]
  field_simp
  rw [h]
  nlinarith [sin_sq_add_cos_sq y]

/-- `w = m cos g`. -/
theorem w_eq_cos (hk : 0 < k) (hkm : k < m) (y : ℝ) : w m k y = m * cos (sinAngle m k y) := by
  have hm := hk.trans hkm
  have h := sq_sqrt_diff hk hkm
  have e : 1 - (kap m k * sin y) ^ 2 = (m ^ 2 * cos y ^ 2 + k ^ 2 * sin y ^ 2) / m ^ 2 := by
    rw [kap]
    field_simp
    rw [h]
    nlinarith [sin_sq_add_cos_sq y]
  rw [sinAngle, cos_arcsin, e, sqrt_div (by positivity), sqrt_sq hm.le, w]
  field_simp

/-- `w f' = -k ρ sin y`. -/
theorem hasDerivAt_coshAngle (hk : 0 < k) (hkm : k < m) (y : ℝ) :
    HasDerivAt (coshAngle m k) (-(k * rho m k * sin y) / w m k y) y := by
  have h := ((hasDerivAt_cos y).const_mul (rho m k)).arsinh
  refine h.congr_deriv ?_
  rw [w_eq_cosh hk hkm, coshAngle, cosh_arsinh, smul_eq_mul]
  field_simp

/-- **`-Δ f = tanh f`**, that is `(w f')' = -w tanh f`. -/
theorem hasDerivAt_flux_coshAngle (hk : 0 < k) (hkm : k < m) (y : ℝ) :
    HasDerivAt (fun y => -(k * rho m k * sin y)) (-(w m k y * tanh (coshAngle m k y))) y := by
  refine ((hasDerivAt_sin y).const_mul (k * rho m k)).neg.congr_deriv ?_
  rw [tanh_eq_sinh_div_cosh, w_eq_cosh hk hkm]
  have : cosh (coshAngle m k y) ≠ 0 := (cosh_pos _).ne'
  field_simp
  rw [coshAngle, sinh_arsinh]

theorem abs_kap_sin_lt (hk : 0 < k) (hkm : k < m) (y : ℝ) : |kap m k * sin y| < 1 := by
  have hm := hk.trans hkm
  have h1 : kap m k < 1 := by
    rw [kap, div_lt_one hm, sqrt_lt' hm]
    nlinarith
  rw [abs_mul, abs_of_pos (kap_pos hk hkm)]
  nlinarith [abs_sin_le_one y, abs_nonneg (sin y), kap_pos hk hkm]

/-- `w g' = m κ cos y`. -/
theorem hasDerivAt_sinAngle (hk : 0 < k) (hkm : k < m) (y : ℝ) :
    HasDerivAt (sinAngle m k) (m * kap m k * cos y / w m k y) y := by
  have hm := hk.trans hkm
  have hb := abs_lt.1 (abs_kap_sin_lt hk hkm y)
  have h := (hasDerivAt_arcsin hb.1.ne' hb.2.ne).comp y ((hasDerivAt_sin y).const_mul (kap m k))
  refine h.congr_deriv ?_
  rw [w_eq_cos hk hkm, sinAngle, cos_arcsin]
  field_simp

/-- **`-Δ g = tan g`**, that is `(w g')' = -w tan g`. -/
theorem hasDerivAt_flux_sinAngle (hk : 0 < k) (hkm : k < m) (y : ℝ) :
    HasDerivAt (fun y => m * kap m k * cos y) (-(w m k y * tan (sinAngle m k y))) y := by
  have hb := abs_lt.1 (abs_kap_sin_lt hk hkm y)
  refine ((hasDerivAt_cos y).const_mul (m * kap m k)).congr_deriv ?_
  have hw := w_pos hk hkm.le y
  rw [w_eq_cos hk hkm] at hw ⊢
  have hc : cos (sinAngle m k y) ≠ 0 := fun h => by simp [h] at hw
  rw [tan_eq_sin_div_cos]
  field_simp
  rw [sinAngle, sin_arcsin hb.1.le hb.2.le]
  ring

/-! ### Modes -/

/-- `φ = e^{ijx} u(y)` solves `-Δ φ = lam φ` on `τ_{m,k}`; `v = w u'` is the flux. -/
structure Mode (m k : ℝ) (j : ℕ) (lam : ℝ) (u v : ℝ → ℝ) : Prop where
  deriv : ∀ y, HasDerivAt u (v y / w m k y) y
  flux : ∀ y, HasDerivAt v (((j : ℝ) ^ 2 / w m k y - lam * w m k y) * u y) y
  ne_zero : ∃ y, u y ≠ 0

namespace Mode

theorem cont (h : Mode m k j lam u v) : Continuous u :=
  continuous_iff_continuousAt.2 fun y => (h.deriv y).continuousAt

theorem neg (h : Mode m k j lam u v) : Mode m k j lam (fun y => -u y) (fun y => -v y) where
  deriv y := (h.deriv y).neg.congr_deriv (by ring)
  flux y := (h.flux y).neg.congr_deriv (by ring)
  ne_zero := h.ne_zero.imp fun _ => neg_ne_zero.2

/-- Translation by `π`. -/
theorem shift (h : Mode m k j lam u v) :
    Mode m k j lam (fun y => u (y + π)) (fun y => v (y + π)) where
  deriv y := by simpa only [w_add_pi] using (h.deriv (y + π)).comp_add_const y π
  flux y := by simpa only [w_add_pi] using (h.flux (y + π)).comp_add_const y π
  ne_zero := by
    obtain ⟨y, hy⟩ := h.ne_zero
    exact ⟨y - π, by simpa using hy⟩

/-- `a u(y) + b u(-y)` is a mode if it is not zero. -/
theorem combine (h : Mode m k j lam u v) (b : ℝ) (hne : ∃ y, u y + b * u (-y) ≠ 0) :
    Mode m k j lam (fun y => u y + b * u (-y)) (fun y => v y - b * v (-y)) where
  deriv y := by
    have h1 : HasDerivAt (fun y => u (-y)) (-(v (-y) / w m k (-y))) y := by
      have h2 := (h.deriv (-y)).comp y (hasDerivAt_neg y)
      rw [mul_neg_one] at h2
      exact h2
    refine ((h.deriv y).add (h1.const_mul b)).congr_deriv ?_
    rw [w_neg]
    ring
  flux y := by
    have h1 : HasDerivAt (fun y => v (-y))
        (-(((j : ℝ) ^ 2 / w m k (-y) - lam * w m k (-y)) * u (-y))) y := by
      have h2 := (h.flux (-y)).comp y (hasDerivAt_neg y)
      rw [mul_neg_one] at h2
      exact h2
    refine ((h.flux y).sub (h1.const_mul b)).congr_deriv ?_
    rw [w_neg]
    ring
  ne_zero := hne

/-- A mode has no double zero (uniqueness for the linear differential equation). -/
theorem no_double_zero (hk : 0 < k) (hkm : k ≤ m) (h : Mode m k j lam u v) {p : ℝ}
    (hu : u p = 0) (hv : v p = 0) : False := by
  set q : ℝ → ℝ := fun y => (j : ℝ) ^ 2 / w m k y - lam * w m k y
  set C : ℝ := 1 / k + ((j : ℝ) ^ 2 / k + |lam| * m)
  have hm := hk.trans_le hkm
  have hC : 0 ≤ C := by positivity
  have hq : ∀ y, |q y| ≤ (j : ℝ) ^ 2 / k + |lam| * m := fun y => by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (div_nonneg (by positivity) (w_pos hk hkm y).le)]
      exact div_le_div_of_nonneg_left (by positivity) hk (le_w hk hkm y)
    · rw [abs_mul, abs_of_pos (w_pos hk hkm y)]
      exact mul_le_mul_of_nonneg_left (w_le hk hkm y) (abs_nonneg _)
  have hL : ∀ t : ℝ, LipschitzOnWith ⟨C, hC⟩
      (fun p : ℝ × ℝ => (p.2 / w m k t, q t * p.1)) univ := fun t => by
    refine (LipschitzWith.of_dist_le_mul fun a b => ?_).lipschitzOnWith
    have hw := w_pos hk hkm t
    have h1 : |a.1 - b.1| ≤ dist a b := by
      rw [← Real.dist_eq]; exact le_max_left _ _
    have h2 : |a.2 - b.2| ≤ dist a b := by
      rw [← Real.dist_eq]; exact le_max_right _ _
    have hd : 0 ≤ dist a b := dist_nonneg
    have hB : 0 ≤ (j : ℝ) ^ 2 / k + |lam| * m := by positivity
    have hk1 : 0 ≤ 1 / k := by positivity
    change max (dist _ _) (dist _ _) ≤ C * dist a b
    refine max_le ?_ ?_
    · rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hw, div_eq_mul_one_div, mul_comm]
      calc 1 / w m k t * |a.2 - b.2| ≤ 1 / k * dist a b :=
            mul_le_mul (one_div_le_one_div_of_le hk (le_w hk hkm t)) h2 (abs_nonneg _) hk1
        _ ≤ C * dist a b := by nlinarith
    · rw [Real.dist_eq, ← mul_sub, abs_mul]
      calc |q t| * |a.1 - b.1| ≤ ((j : ℝ) ^ 2 / k + |lam| * m) * dist a b :=
            mul_le_mul (hq t) h1 (abs_nonneg _) hB
        _ ≤ C * dist a b := by nlinarith
  have h0 := ODE_solution_unique_univ (f := fun y => (u y, v y)) (g := fun _ => ((0 : ℝ), (0 : ℝ)))
    (t₀ := p) hL (fun t => ⟨(h.deriv t).prodMk (h.flux t), mem_univ _⟩)
    (fun t => ⟨(hasDerivAt_const t ((0 : ℝ), (0 : ℝ))).congr_deriv
      (Prod.ext (by simp) (by simp)), mem_univ _⟩)
    (by simp [hu, hv])
  obtain ⟨y, hy⟩ := h.ne_zero
  exact hy (congrArg Prod.fst (congrFun h0 y))

/-- **Barta's comparison on the whole circle.** If `φ > 0` is periodic with flux `ψ` and
`-(w φ')' + j² φ / w ≥ c w φ`, then `c ≤ lam` for every periodic mode of the sector `j`. Otherwise
`u (v φ - u ψ) / φ` would be periodic and strictly increasing. -/
theorem barta_circle (hk : 0 < k) (hkm : k ≤ m) (h : Mode m k j lam u v)
    (hper : ∀ y, u (y + 2 * π) = u y) {c : ℝ} {φ ψ ψ' : ℝ → ℝ}
    (hφ : ∀ y, HasDerivAt φ (ψ y / w m k y) y) (hψ : ∀ y, HasDerivAt ψ (ψ' y) y)
    (hφper : ∀ y, φ (y + 2 * π) = φ y) (hpos : ∀ y, 0 < φ y)
    (hsup : ∀ y, ψ' y ≤ ((j : ℝ) ^ 2 / w m k y - c * w m k y) * φ y) : c ≤ lam := by
  by_contra! hlt
  have hmono : StrictMono fun y => u y * (v y * φ y - u y * ψ y) / φ y := by
    refine strictMono_of_deriv_pos fun y => ?_
    have hw := w_pos hk hkm y
    have hw0 := hw.ne'
    have hφ0 := (hpos y).ne'
    have hd : HasDerivAt (fun y => u y * (v y * φ y - u y * ψ y) / φ y)
        ((v y * φ y - u y * ψ y) ^ 2 / (w m k y * φ y ^ 2)
          + u y ^ 2 * ((((j : ℝ) ^ 2 / w m k y - lam * w m k y) * φ y - ψ' y) / φ y)) y := by
      refine (((h.deriv y).mul (((h.flux y).mul (hφ y)).sub
        ((h.deriv y).mul (hψ y)))).div (hφ y) hφ0).congr_deriv ?_
      simp only [Pi.mul_apply, Pi.sub_apply]
      field_simp
      ring
    rw [hd.deriv]
    have hφy := hpos y
    by_cases hu : u y = 0
    · have hv : v y ≠ 0 := fun hv => h.no_double_zero hk hkm hu hv
      have : 0 < (v y * φ y) ^ 2 / (w m k y * φ y ^ 2) := by positivity
      simpa [hu] using this
    · refine add_pos_of_nonneg_of_pos (by positivity)
        (mul_pos (by positivity) (div_pos ?_ hφy))
      have h1 := mul_pos (mul_pos (sub_pos.2 hlt) hw) hφy
      linarith [hsup y]
  have h1 := hmono (show (0 : ℝ) < 0 + 2 * π by positivity)
  simp only [hper, hφper, flux_periodic hk hkm h.deriv hper, flux_periodic hk hkm hφ hφper,
    lt_irrefl] at h1

/-- **Sector bound**: a mode `e^{ijx} u` has `j² / m² ≤ lam`. -/
theorem sector_le (hk : 0 < k) (hkm : k ≤ m) (h : Mode m k j lam u v)
    (hper : ∀ y, u (y + 2 * π) = u y) : (j : ℝ) ^ 2 / m ^ 2 ≤ lam :=
  h.barta_circle hk hkm hper (φ := fun _ => 1) (ψ := fun _ => 0) (ψ' := fun _ => 0)
    (fun y => by simpa using hasDerivAt_const y (1 : ℝ)) (fun y => hasDerivAt_const y 0)
    (fun _ => rfl) (fun _ => one_pos)
    fun y => by simpa using sector_potential_le hk hkm j y

end Mode

/-! ### Barta's comparison -/

theorem deriv_nonpos_right {a b d : ℝ} (hab : a < b) (hd : HasDerivAt u d b)
    (hpos : ∀ y ∈ Ioo a b, 0 ≤ u y) (hb : u b = 0) : d ≤ 0 := by
  by_contra! hlt
  have h1 := (hasDerivAt_iff_tendsto_slope.1 hd).eventually (lt_mem_nhds hlt)
  have h2 : ∀ᶠ y in 𝓝[<] b, 0 < slope u b y :=
    h1.filter_mono (nhdsWithin_mono _ fun y hy => ne_of_lt hy)
  obtain ⟨y, hy, hyI⟩ := (h2.and (Ioo_mem_nhdsLT hab)).exists
  rw [slope_def_field, hb, sub_zero] at hy
  exact absurd hy (not_lt.2 (div_nonpos_of_nonneg_of_nonpos (hpos y hyI)
    (by linarith [hyI.2])))

theorem deriv_nonneg_left {a b d : ℝ} (hab : a < b) (hd : HasDerivAt u d a)
    (hpos : ∀ y ∈ Ioo a b, 0 ≤ u y) (ha : u a = 0) : 0 ≤ d := by
  have h1 : HasDerivAt (fun y => u (-y)) (-d) (-a) := by
    have h0 : HasDerivAt u d (-(-a)) := by simpa using hd
    have h2 := h0.comp (-a) (hasDerivAt_neg (-a))
    rw [mul_neg_one] at h2
    exact h2
  have h2 := deriv_nonpos_right (neg_lt_neg hab) h1
    (fun y hy => hpos (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩) (by simpa using ha)
  linarith

/-- **Barta's comparison.** `u > 0` on the nodal interval `(a, b)`. If `φ ≥ 0`, positive inside,
satisfies `-(w φ')' + j² φ / w ≥ c w φ` there (flux `ψ = w φ'`), then `c ≤ lam`. -/
theorem Mode.barta_nodal (hk : 0 < k) (hkm : k ≤ m) (h : Mode m k j lam u v) {a b c : ℝ}
    (hab : a < b) (hua : u a = 0) (hub : u b = 0) (hu : ∀ y ∈ Ioo a b, 0 < u y) {φ ψ ψ' : ℝ → ℝ}
    (hφ : ∀ y, HasDerivAt φ (ψ y / w m k y) y) (hψ : ∀ y, HasDerivAt ψ (ψ' y) y)
    (hsup : ∀ y ∈ Ioo a b, ψ' y ≤ ((j : ℝ) ^ 2 / w m k y - c * w m k y) * φ y)
    (hpos : ∀ y ∈ Ioo a b, 0 < φ y) (hφa : 0 ≤ φ a) (hφb : 0 ≤ φ b) : c ≤ lam := by
  by_contra! hlt
  have hd : ∀ y, HasDerivAt (fun y => v y * φ y - u y * ψ y)
      (((j : ℝ) ^ 2 / w m k y - lam * w m k y) * u y * φ y - u y * ψ' y) y := fun y =>
    (((h.flux y).mul (hφ y)).sub ((h.deriv y).mul (hψ y))).congr_deriv (by ring)
  have hmono : StrictMonoOn (fun y => v y * φ y - u y * ψ y) (Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a b)
      (fun y _ => (hd y).continuousAt.continuousWithinAt) fun y hy => ?_
    rw [interior_Icc] at hy
    rw [(hd y).deriv]
    have h1 := mul_le_mul_of_nonneg_left (hsup y hy) (hu y hy).le
    have h2 : 0 < (c - lam) * w m k y * (u y * φ y) := mul_pos
      (mul_pos (sub_pos.2 hlt) (w_pos hk hkm y)) (mul_pos (hu y hy) (hpos y hy))
    linarith
  have h1 := hmono (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab
  simp only [hua, hub, zero_mul, sub_zero] at h1
  have hva : 0 ≤ v a := by
    have := deriv_nonneg_left hab (h.deriv a) (fun y hy => (hu y hy).le) hua
    simpa [div_mul_cancel₀ _ (w_pos hk hkm a).ne'] using mul_nonneg this (w_pos hk hkm a).le
  have hvb : v b ≤ 0 := by
    have := deriv_nonpos_right hab (h.deriv b) (fun y hy => (hu y hy).le) hub
    simpa [div_mul_cancel₀ _ (w_pos hk hkm b).ne'] using
      mul_nonpos_of_nonpos_of_nonneg this (w_pos hk hkm b).le
  linarith [mul_nonneg hva hφa, mul_nonpos_of_nonpos_of_nonneg hvb hφb]

/-- The same with `-Δ φ ≥ c φ`: then `c + j² / m² ≤ lam`. -/
theorem Mode.barta (hk : 0 < k) (hkm : k ≤ m) (h : Mode m k j lam u v) {a b c : ℝ} (hab : a < b)
    (hua : u a = 0) (hub : u b = 0) (hu : ∀ y ∈ Ioo a b, 0 < u y) {φ ψ ψ' : ℝ → ℝ}
    (hφ : ∀ y, HasDerivAt φ (ψ y / w m k y) y) (hψ : ∀ y, HasDerivAt ψ (ψ' y) y)
    (hsup : ∀ y ∈ Ioo a b, ψ' y ≤ -(c * w m k y * φ y)) (hpos : ∀ y ∈ Ioo a b, 0 < φ y)
    (hφa : 0 ≤ φ a) (hφb : 0 ≤ φ b) : c + (j : ℝ) ^ 2 / m ^ 2 ≤ lam :=
  h.barta_nodal hk hkm hab hua hub hu hφ hψ (fun y hy => by
    linarith [hsup y hy, mul_le_mul_of_nonneg_right (sector_potential_le hk hkm j y)
      (hpos y hy).le]) hpos hφa hφb

/-- Two zeros enclose a nodal interval of `u` or of `-u`. -/
theorem Mode.exists_nodal (hk : 0 < k) (hkm : k ≤ m) (h : Mode m k j lam u v) {p q : ℝ}
    (hpq : p < q) (hp : u p = 0) (hq : u q = 0) :
    ∃ u' v' : ℝ → ℝ, Mode m k j lam u' v' ∧ ∃ a b, p ≤ a ∧ a < b ∧ b ≤ q ∧ u' a = 0 ∧ u' b = 0 ∧
      ∀ y ∈ Ioo a b, 0 < u' y := by
  -- `u` is not identically zero between `p` and `q`
  obtain ⟨r, hr, hur⟩ : ∃ r ∈ Ioo p q, u r ≠ 0 := by
    by_contra! hc
    have hr : (p + q) / 2 ∈ Ioo p q := ⟨by linarith, by linarith⟩
    have h0 : u =ᶠ[𝓝 ((p + q) / 2)] fun _ => 0 :=
      eventually_of_mem (isOpen_Ioo.mem_nhds hr) hc
    have h1 := (h.deriv _).unique ((hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq h0)
    exact h.no_double_zero hk hkm (hc _ hr)
      ((div_eq_zero_iff.1 h1).resolve_right (w_pos hk hkm _).ne')
  wlog hpos : 0 < u r generalizing u v
  · exact this h.neg (by simp [hp]) (by simp [hq]) (neg_ne_zero.2 hur)
      (neg_pos.2 (lt_of_le_of_ne (not_lt.1 hpos) hur))
  obtain ⟨a, ha, hapos, ha0⟩ :=
    CohomogeneityOne.exists_left_end hr.1.le h.cont.continuousOn hpos
  obtain ⟨b, hb, hbpos, hb0⟩ := CohomogeneityOne.exists_left_end (U := fun y => u (-y))
    (neg_le_neg hr.2.le) (h.cont.comp continuous_neg).continuousOn (by simpa using hpos)
  have hua : u a = 0 := ha0.elim id fun e => e ▸ hp
  have hub : u (-b) = 0 := hb0.elim id fun e => by rw [e, neg_neg]; exact hq
  have har : a ≠ r := fun e => hur (e ▸ hua)
  refine ⟨u, v, h, a, -b, ha.1, ?_, by linarith [hb.1], hua, hub, fun y hy => ?_⟩
  · linarith [lt_of_le_of_ne ha.2 har, hb.2]
  · rcases le_total y r with hyr | hyr
    · exact hapos y ⟨hy.1, hyr⟩
    · simpa using hbpos (-y) ⟨by linarith [hy.2], by linarith⟩

/-! ### The two half circles -/

theorem sinh_lt_mul_cosh {x : ℝ} (hx : 0 < x) : sinh x < x * cosh x := by
  have hd : StrictMonoOn (fun x => x * cosh x - sinh x) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun x hx => ?_
    rw [interior_Ici] at hx
    have h1 := (((hasDerivAt_id x).mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x)).deriv
    have e : (fun x => x * cosh x - sinh x) = id * cosh - sinh := rfl
    rw [e, h1]
    have := mul_pos (show (0 : ℝ) < x from hx) (sinh_pos_iff.2 hx)
    simpa using this
  have := hd (mem_Ici.2 le_rfl) (mem_Ici.2 hx.le) hx
  simp only [zero_mul, sinh_zero, sub_self] at this
  linarith

/-- `x ↦ tanh x / x` is decreasing: `(tanh F / F) x ≤ tanh x` for `0 < x ≤ F`. -/
theorem tanh_div_mul_le {x F : ℝ} (hx : 0 < x) (hxF : x ≤ F) : tanh F / F * x ≤ tanh x := by
  have hanti : AntitoneOn (fun x => tanh x / x) (Ioi 0) := by
    have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun x => tanh x / x)
        (((cosh x * cosh x - sinh x * sinh x) / cosh x ^ 2 * x - tanh x * 1) / x ^ 2) x :=
      fun x hx => by
        have h1 := ((hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne').div
          (hasDerivAt_id x) (ne_of_gt hx)
        have e : (fun x => tanh x / x) = (sinh / cosh) / id := by
          ext t; simp [tanh_eq_sinh_div_cosh]
        rw [e, tanh_eq_sinh_div_cosh]
        exact h1
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx => ?_
    have hx0 : 0 < x := interior_subset hx
    rw [(hd x hx0).deriv]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg x)
    have hc := cosh_pos x
    have h1 : cosh x * cosh x - sinh x * sinh x = 1 := by nlinarith [cosh_sq_sub_sinh_sq x]
    rw [h1, tanh_eq_sinh_div_cosh, mul_one, sub_nonpos, div_mul_eq_mul_div, one_mul,
      div_le_div_iff₀ (by positivity) hc]
    have h2 := self_le_sinh_iff.2 hx0.le
    have h3 := one_le_cosh x
    nlinarith [mul_le_mul_of_nonneg_right h2 hc.le,
      mul_nonneg (mul_nonneg (hx0.le.trans h2) hc.le) (sub_nonneg.2 h3)]
  have h := hanti hx (hx.trans_le hxF) hxF
  exact (le_div_iff₀ hx).1 h

/-- `F = arsinh ρ = arcosh (m / k)`, the maximum of `f`. -/
noncomputable def angleMax (m k : ℝ) : ℝ := arsinh (rho m k)

theorem angleMax_pos (hk : 0 < k) (hkm : k < m) : 0 < angleMax m k :=
  arsinh_pos_iff.2 (rho_pos hk hkm)

/-- `cosh F = m / k`. -/
theorem cosh_angleMax (hk : 0 < k) (hkm : k < m) : cosh (angleMax m k) = m / k := by
  have h := w_eq_cosh hk hkm 0
  have hw : w m k 0 = m := by simp [w, sqrt_sq (hk.trans hkm).le]
  rw [hw, coshAngle, cos_zero, mul_one] at h
  rw [angleMax, eq_div_iff hk.ne', mul_comm]
  exact h.symm

/-- The comparison constant `tanh F / F`. -/
noncomputable def neckConst (m k : ℝ) : ℝ := tanh (angleMax m k) / angleMax m k

theorem neckConst_lt_one (hk : 0 < k) (hkm : k < m) : neckConst m k < 1 := by
  have h := angleMax_pos hk hkm
  rw [neckConst, div_lt_one h, tanh_eq_sinh_div_cosh, div_lt_iff₀ (cosh_pos _)]
  exact sinh_lt_mul_cosh h

/-- Two zeros in `[-π/2, π/2]`: comparison with `f`. -/
theorem Mode.neck_le_of_cos (hk : 0 < k) (hkm : k < m) (h : Mode m k j lam u v) {p q : ℝ}
    (hp : -(π / 2) ≤ p) (hpq : p < q) (hq : q ≤ π / 2) (hup : u p = 0) (huq : u q = 0) :
    neckConst m k + (j : ℝ) ^ 2 / m ^ 2 ≤ lam := by
  obtain ⟨u', v', h', a, b, hpa, hab, hbq, ha, hb, hpos⟩ := h.exists_nodal hk hkm.le hpq hup huq
  have hρ := rho_pos hk hkm
  have hin : ∀ y ∈ Ioo a b, 0 < coshAngle m k y := fun y hy =>
    arsinh_pos_iff.2 (mul_pos hρ (cos_pos_of_mem_Ioo ⟨by linarith [hy.1], by linarith [hy.2]⟩))
  have hcl : ∀ y ∈ Icc a b, 0 ≤ coshAngle m k y := fun y hy =>
    arsinh_nonneg_iff.2 (mul_nonneg hρ.le
      (cos_nonneg_of_mem_Icc ⟨by linarith [hy.1], by linarith [hy.2]⟩))
  refine h'.barta hk hkm.le hab ha hb hpos (hasDerivAt_coshAngle hk hkm)
    (hasDerivAt_flux_coshAngle hk hkm) (fun y hy => ?_) hin (hcl a (left_mem_Icc.2 hab.le))
    (hcl b (right_mem_Icc.2 hab.le))
  have hle : coshAngle m k y ≤ angleMax m k :=
    arsinh_le_arsinh.2 (by nlinarith [cos_le_one y])
  have h1 := mul_le_mul_of_nonneg_left (tanh_div_mul_le (hin y hy) hle) (w_pos hk hkm.le y).le
  rw [neckConst]
  linarith

/-- Two zeros in `[0, π]`: comparison with `g`. -/
theorem Mode.one_le_of_sin (hk : 0 < k) (hkm : k < m) (h : Mode m k j lam u v) {p q : ℝ}
    (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ π) (hup : u p = 0) (huq : u q = 0) :
    1 + (j : ℝ) ^ 2 / m ^ 2 ≤ lam := by
  obtain ⟨u', v', h', a, b, hpa, hab, hbq, ha, hb, hpos⟩ := h.exists_nodal hk hkm.le hpq hup huq
  have hκ := kap_pos hk hkm
  have hin : ∀ y ∈ Ioo a b, 0 < sinAngle m k y := fun y hy =>
    arcsin_pos.2 (mul_pos hκ (sin_pos_of_pos_of_lt_pi (by linarith [hy.1]) (by linarith [hy.2])))
  have hcl : ∀ y ∈ Icc a b, 0 ≤ sinAngle m k y := fun y hy =>
    arcsin_nonneg.2 (mul_nonneg hκ.le
      (sin_nonneg_of_nonneg_of_le_pi (by linarith [hy.1]) (by linarith [hy.2])))
  refine h'.barta hk hkm.le hab ha hb hpos (hasDerivAt_sinAngle hk hkm)
    (hasDerivAt_flux_sinAngle hk hkm) (fun y hy => ?_) hin (hcl a (left_mem_Icc.2 hab.le))
    (hcl b (right_mem_Icc.2 hab.le))
  have hlt : sinAngle m k y < π / 2 :=
    arcsin_lt_pi_div_two.2 (abs_lt.1 (abs_kap_sin_lt hk hkm y)).2
  have h1 := mul_le_mul_of_nonneg_left (le_tan (hin y hy).le hlt) (w_pos hk hkm.le y).le
  linarith

/-- The rotation invariant mode that is positive on `(-π/2, π/2)` has `lam < 1`, because
`-Δ f = tanh f ≤ f`. -/
theorem Mode.neck_lt_one (hk : 0 < k) (hkm : k < m) (h : Mode m k 0 lam u v)
    (h0 : u (-(π / 2)) = 0) (h1 : u (π / 2) = 0) (hpos : ∀ y ∈ Ioo (-(π / 2)) (π / 2), 0 < u y) :
    lam < 1 := by
  by_contra! hge
  have hπ := pi_pos
  have hd : ∀ y, HasDerivAt
      (fun y => v y * coshAngle m k y - u y * -(k * rho m k * sin y))
      (w m k y * u y * (tanh (coshAngle m k y) - lam * coshAngle m k y)) y := fun y =>
    (((h.flux y).mul (hasDerivAt_coshAngle hk hkm y)).sub
      ((h.deriv y).mul (hasDerivAt_flux_coshAngle hk hkm y))).congr_deriv (by
        simp only [Nat.cast_zero]
        ring)
  have hanti : StrictAntiOn (fun y => v y * coshAngle m k y - u y * -(k * rho m k * sin y))
      (Icc (-(π / 2)) (π / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun y _ => (hd y).continuousAt.continuousWithinAt) fun y hy => ?_
    rw [interior_Icc] at hy
    rw [(hd y).deriv]
    have hf : 0 < coshAngle m k y :=
      arsinh_pos_iff.2 (mul_pos (rho_pos hk hkm) (cos_pos_of_mem_Ioo hy))
    have ht : tanh (coshAngle m k y) < coshAngle m k y := by
      rw [tanh_eq_sinh_div_cosh, div_lt_iff₀ (cosh_pos _)]
      exact sinh_lt_mul_cosh hf
    exact mul_neg_of_pos_of_neg (mul_pos (w_pos hk hkm.le y) (hpos y hy))
      (by nlinarith)
  have h2 := hanti (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
    (show -(π / 2) < π / 2 by linarith)
  simp [h0, h1, coshAngle] at h2

/-! ### All modes on the surface -/

/-- `e^{ijx} u(y)` is a function on `τ_{m,k}`: `u` is `2π`-periodic and compatible with
`(x + π, y) ~ (x, σ y)`, where `σ y = -y` (`m` even), `π - y` (`k` even) or `y + π` (both odd). -/
def Deck (m k j : ℕ) (u : ℝ → ℝ) : Prop :=
  (∀ y, u (y + 2 * π) = u y) ∧
    if Even m then ∀ y, u (-y) = (-1) ^ j * u y
    else if Even k then ∀ y, u (π - y) = (-1) ^ j * u y
    else ∀ y, u (y + π) = (-1) ^ j * u y

/-- Between two critical points of a rotation invariant mode with `lam > 0` there is a zero. -/
theorem Mode.exists_zero (hk : 0 < k) (hkm : k ≤ m) (h : Mode m k 0 lam u v) (hlam : 0 < lam)
    {a b : ℝ} (hab : a < b) (ha : v a = 0) (hb : v b = 0) : ∃ y ∈ Ioo a b, u y = 0 := by
  obtain ⟨y, hy, h0⟩ := exists_hasDerivAt_eq_zero hab
    (fun y _ => (h.flux y).continuousAt.continuousWithinAt) (ha.trans hb.symm)
    fun y _ => h.flux y
  refine ⟨y, hy, (mul_eq_zero.1 h0).resolve_left ?_⟩
  have := mul_pos hlam (w_pos hk hkm y)
  simp [this.ne']

/-- At the centre of a reflection symmetry the flux vanishes. -/
theorem Mode.flux_eq_zero (hk : 0 < k) (hkm : k ≤ m) (h : Mode m k j lam u v) {c : ℝ}
    (hs : ∀ y, u (2 * c - y) = u y) : v c = 0 := by
  have h1 : HasDerivAt (fun y => u (2 * c - y)) (-(v c / w m k c)) c := by
    have h0 : HasDerivAt u (v c / w m k c) (2 * c - c) := by
      rw [two_mul, add_sub_cancel_right]; exact h.deriv c
    have h2 := h0.comp c ((hasDerivAt_id c).const_sub (2 * c))
    rw [mul_neg_one] at h2
    exact h2
  have h2 := (h1.congr_of_eventuallyEq (Eventually.of_forall fun y => (hs y).symm)).unique
    (h.deriv c)
  have h3 : v c / w m k c = 0 := by linarith
  exact (div_eq_zero_iff.1 h3).resolve_right (w_pos hk hkm c).ne'

/-- Sectors `j = 0, 1`: every mode with `lam > 0` has `lam ≥ tanh F / F`. -/
theorem Mode.neck_le {m k : ℕ} (hk : 0 < k) (hkm : k < m) (h : Mode m k j lam u v)
    (hD : Deck m k j u) (hlam : 0 < lam) (hj : j < 2) : neckConst m k ≤ lam := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hkm' : (k : ℝ) < m := Nat.cast_lt.2 hkm
  have hm' := hk'.trans hkm'
  have hJ : 0 ≤ (j : ℝ) ^ 2 / (m : ℝ) ^ 2 := by positivity
  have hc1 := neckConst_lt_one hk' hkm'
  have hπ := pi_pos
  -- the two comparisons, for any mode in the same sector
  have A : ∀ {u v : ℝ → ℝ}, Mode m k j lam u v → ∀ {p q : ℝ}, -(π / 2) ≤ p → p < q → q ≤ π / 2 →
      u p = 0 → u q = 0 → neckConst m k ≤ lam := fun h _ _ h1 h2 h3 h4 h5 => by
    linarith [h.neck_le_of_cos hk' hkm' h1 h2 h3 h4 h5]
  have B : ∀ {u v : ℝ → ℝ}, Mode m k j lam u v → ∀ {p q : ℝ}, 0 ≤ p → p < q → q ≤ π →
      u p = 0 → u q = 0 → neckConst m k ≤ lam := fun h _ _ h1 h2 h3 h4 h5 => by
    linarith [h.one_le_of_sin hk' hkm' h1 h2 h3 h4 h5]
  obtain ⟨hper, hD⟩ := hD
  have hper' : ∀ y, u (2 * π - y) = u (-y) := fun y => by rw [← hper (-y)]; ring_nf
  split_ifs at hD with hme hke
  · -- `m` even
    interval_cases j
    · simp only [pow_zero, one_mul] at hD
      have hv0 : v 0 = 0 := h.flux_eq_zero hk' hkm'.le fun y => by simpa using hD y
      have hvπ : v π = 0 := h.flux_eq_zero hk' hkm'.le fun y => by rw [hper', hD]
      obtain ⟨y, hy, hy0⟩ := h.exists_zero hk' hkm'.le hlam hπ hv0 hvπ
      rcases le_total y (π / 2) with hle | hle
      · exact A h (p := -y) (q := y) (by linarith) (by linarith [hy.1]) hle (by rw [hD, hy0]) hy0
      · refine A h.shift (p := y - π) (q := π - y) (by linarith) (by linarith [hy.2])
          (by linarith) (by simpa using hy0) ?_
        rw [show π - y + π = 2 * π - y by ring, hper', hD, hy0]
    · simp only [pow_one, neg_mul, one_mul] at hD
      have h0 : u 0 = 0 := by have := hD 0; rw [neg_zero] at this; linarith
      have h1 : u π = 0 := by
        have h1 := hD π
        have h2 := hper' π
        rw [show 2 * π - π = π by ring] at h2
        linarith
      exact B h le_rfl hπ le_rfl h0 h1
  · -- `k` even
    interval_cases j
    · simp only [pow_zero, one_mul] at hD
      have hv0 : v (π / 2) = 0 := h.flux_eq_zero hk' hkm'.le fun y => by
        rw [show 2 * (π / 2) - y = π - y by ring, hD]
      have hv1 : v (-(π / 2)) = 0 := h.flux_eq_zero hk' hkm'.le fun y => by
        rw [← hper, show 2 * -(π / 2) - y + 2 * π = π - y by ring, hD]
      obtain ⟨y, hy, hy0⟩ := h.exists_zero hk' hkm'.le hlam (by linarith) hv1 hv0
      rcases le_total 0 y with hle | hle
      · exact B h (p := y) (q := π - y) hle (by linarith [hy.2]) (by linarith) hy0
          (by rw [hD, hy0])
      · refine B h.shift (p := -y) (q := y + π) (by linarith) (by linarith [hy.1])
          (by linarith) ?_ ?_
        · rw [show -y + π = π - y by ring, hD, hy0]
        · rw [show y + π + π = y + 2 * π by ring, hper, hy0]
    · simp only [pow_one, neg_mul, one_mul] at hD
      have h0 : u (π / 2) = 0 := by
        have := hD (π / 2)
        rw [show π - π / 2 = π / 2 by ring] at this
        linarith
      have h1 : u (-(π / 2)) = 0 := by
        have h1 := hD (-(π / 2))
        rw [show π - -(π / 2) = -(π / 2) + 2 * π by ring, hper] at h1
        linarith
      exact A h le_rfl (by linarith) le_rfl h1 h0
  · -- both odd: split into even and odd parts
    have hodd : (∃ y, u y + -1 * u (-y) ≠ 0) → neckConst m k ≤ lam := fun hne => by
      refine B (h.combine (-1) hne) le_rfl hπ le_rfl (by simp) ?_
      have h1 := hper (-π)
      rw [show -π + 2 * π = π by ring] at h1
      change u π + -1 * u (-π) = 0
      rw [h1]; ring
    by_cases hne : ∃ y, u y + -1 * u (-y) ≠ 0
    · exact hodd hne
    · push Not at hne
      have hev : ∀ y, u (-y) = u y := fun y => by linarith [hne y]
      interval_cases j
      · simp only [pow_zero, one_mul] at hD
        have hv0 : v 0 = 0 := h.flux_eq_zero hk' hkm'.le fun y => by simpa using hev y
        have hs : ∀ y, u (π - y) = u y := fun y => by
          rw [show π - y = -y + π by ring, hD, hev]
        have hv1 : v (π / 2) = 0 := h.flux_eq_zero hk' hkm'.le fun y => by
          rw [show 2 * (π / 2) - y = π - y by ring, hs]
        obtain ⟨y, hy, hy0⟩ := h.exists_zero hk' hkm'.le hlam (by linarith) hv0 hv1
        exact B h (p := y) (q := π - y) hy.1.le (by linarith [hy.2]) (by linarith [hy.1]) hy0
          (by rw [hs, hy0])
      · simp only [pow_one, neg_mul, one_mul] at hD
        have h0 : u (π / 2) = 0 := by
          have h1 := hD (-(π / 2))
          rw [show -(π / 2) + π = π / 2 by ring, hev] at h1
          linarith
        exact A h le_rfl (by linarith) le_rfl (by rw [hev, h0]) h0

/-- **Lower bound for every mode of `τ_{m,k}`**, `m > k ≥ 1`: a nonzero eigenvalue is at least
`min (4 / m²) (tanh F / F)`, with `cosh F = m / k`. -/
theorem Mode.lower_bound {m k : ℕ} (hk : 0 < k) (hkm : k < m) (h : Mode m k j lam u v)
    (hD : Deck m k j u) (hlam : 0 < lam) : min (4 / (m : ℝ) ^ 2) (neckConst m k) ≤ lam := by
  rcases lt_or_ge j 2 with hj | hj
  · exact (min_le_right _ _).trans (h.neck_le hk hkm hD hlam hj)
  · refine (min_le_left _ _).trans (le_trans ?_
      (h.sector_le (Nat.cast_pos.2 hk) (Nat.cast_le.2 hkm.le) hD.1))
    have : (2 : ℝ) ≤ j := by exact_mod_cast hj
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)

/-! ### The upper bound `λ₁ < 1` -/

/-- Rayleigh quotient of `e^{ijx} φ(y)`, where `dφ = φ'`. -/
noncomputable def rayleigh (m k : ℝ) (j : ℕ) (φ dφ : ℝ → ℝ) : ℝ :=
  (∫ y in 0..2 * π, w m k y * dφ y ^ 2 + (j : ℝ) ^ 2 * φ y ^ 2 / w m k y) /
    ∫ y in 0..2 * π, w m k y * φ y ^ 2

/-- `e^{ijx} cos y` with `j = m mod 2` is a function on the surface. -/
theorem deck_cos (m k : ℕ) : Deck m k (m % 2) cos := by
  refine ⟨cos_add_two_pi, ?_⟩
  split_ifs with hm hk
  · simp [Nat.even_iff.1 hm]
  · simp [Nat.not_even_iff.1 hm, cos_pi_sub]
  · simp [Nat.not_even_iff.1 hm, cos_add_pi]

/-- Its mean over the surface vanishes also for `j = 0`. -/
theorem integral_w_mul_cos : ∫ y in 0..2 * π, w m k y * cos y = 0 := by
  have hc : Continuous fun y => w m k y * cos y := continuous_w.mul continuous_cos
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 π)
    (hc.intervalIntegrable π (2 * π))]
  have h := intervalIntegral.integral_comp_add_right (fun y => w m k y * cos y) π (a := 0) (b := π)
  simp only [w_add_pi, cos_add_pi, mul_neg, intervalIntegral.integral_neg, zero_add] at h
  rw [show 2 * π = π + π by ring, ← h, add_neg_cancel]

theorem hasDerivAt_w (hk : 0 < k) (hkm : k ≤ m) (y : ℝ) :
    HasDerivAt (w m k) (-((m ^ 2 - k ^ 2) * cos y * sin y) / w m k y) y := by
  have h0 : m ^ 2 * cos y ^ 2 + k ^ 2 * sin y ^ 2 ≠ 0 := by
    rw [← w_sq]; exact (pow_pos (w_pos hk hkm y) 2).ne'
  have h := ((((hasDerivAt_cos y).pow 2).const_mul (m ^ 2)).add
    (((hasDerivAt_sin y).pow 2).const_mul (k ^ 2))).sqrt h0
  refine h.congr_deriv ?_
  change _ / (2 * w m k y) = _
  have := (w_pos hk hkm y).ne'
  field_simp
  simp
  ring

/-- `e^{imx} cos y` has eigenvalue `2`, for real `m`, `k`: the flux is `-w sin y`. -/
theorem hasDerivAt_flux_cos (hk : 0 < k) (hkm : k ≤ m) (y : ℝ) :
    HasDerivAt (fun y => -(w m k y * sin y)) ((m ^ 2 / w m k y - 2 * w m k y) * cos y) y := by
  have h0 := (w_pos hk hkm y).ne'
  refine ((hasDerivAt_w hk hkm y).mul (hasDerivAt_sin y)).neg.congr_deriv ?_
  have h4 : m ^ 2 / w m k y = w m k y + (m ^ 2 - k ^ 2) * sin y ^ 2 / w m k y := by
    rw [div_eq_iff h0, add_mul, div_mul_cancel₀ _ h0, ← sq, w_sq]
    linear_combination -m ^ 2 * sin_sq_add_cos_sq y
  rw [h4]
  ring

/-- `e^{ikx} sin y` has eigenvalue `2`: the flux is `w cos y`. -/
theorem hasDerivAt_flux_sin (hk : 0 < k) (hkm : k ≤ m) (y : ℝ) :
    HasDerivAt (fun y => w m k y * cos y) ((k ^ 2 / w m k y - 2 * w m k y) * sin y) y := by
  have h0 := (w_pos hk hkm y).ne'
  refine ((hasDerivAt_w hk hkm y).mul (hasDerivAt_cos y)).congr_deriv ?_
  have h4 : k ^ 2 / w m k y = w m k y - (m ^ 2 - k ^ 2) * cos y ^ 2 / w m k y := by
    rw [div_eq_iff h0, sub_mul, div_mul_cancel₀ _ h0, ← sq, w_sq]
    linear_combination -k ^ 2 * sin_sq_add_cos_sq y
  rw [h4]
  ring

/-- Numerator of the Rayleigh quotient of `e^{ijx} cos y`. -/
theorem rayleigh_cos_num (hk : 0 < k) (hkm : k ≤ m) (j : ℕ) :
    ∫ y in 0..2 * π, (w m k y * (-sin y) ^ 2 + (j : ℝ) ^ 2 * cos y ^ 2 / w m k y)
      = 2 * (∫ y in 0..2 * π, w m k y * cos y ^ 2)
        - (m ^ 2 - (j : ℝ) ^ 2) * ∫ y in 0..2 * π, cos y ^ 2 / w m k y := by
  have hw0 : ∀ y, w m k y ≠ 0 := fun y => (w_pos hk hkm y).ne'
  have hcw : Continuous (w m k) := continuous_w
  have hF : ∀ y, HasDerivAt (fun y => -(w m k y * sin y) * cos y)
      ((m ^ 2 / w m k y - 2 * w m k y) * cos y * cos y + -(w m k y * sin y) * -sin y) y := fun y =>
    (hasDerivAt_flux_cos hk hkm y).mul (hasDerivAt_cos y)
  have hI : ∀ {g : ℝ → ℝ}, Continuous g → IntervalIntegrable g MeasureTheory.volume 0 (2 * π) :=
    fun hg => hg.intervalIntegrable _ _
  have hexact := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * π)
    (fun y _ => hF y) (hI (by fun_prop (disch := assumption)))
  simp only [sin_two_pi, sin_zero, mul_zero, neg_zero, zero_mul, sub_self] at hexact
  refine sub_eq_zero.1 (Eq.trans ?_ hexact)
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hI (by fun_prop)) (hI (by fun_prop (disch := assumption))),
    ← intervalIntegral.integral_sub (hI (by fun_prop (disch := assumption)))
      (hI (by fun_prop (disch := assumption)))]
  refine intervalIntegral.integral_congr fun y _ => ?_
  ring

/-- **`λ₁ < 1` on every `τ_{m,k}` with `m > k ≥ 1`**: the mean zero function `e^{ijx} cos y`,
`j = m mod 2`, has Rayleigh quotient below `1 = n / 2`. -/
theorem rayleigh_cos_lt_one {m k : ℕ} (hk : 0 < k) (hkm : k < m) :
    rayleigh m k (m % 2) cos (fun y => -sin y) < 1 := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hkm' : (k : ℝ) ≤ m := Nat.cast_le.2 hkm.le
  have hw := w_pos hk' hkm'
  have hcw : Continuous (w (m : ℝ) k) := continuous_w
  have hw0 : ∀ y, w (m : ℝ) k y ≠ 0 := fun y => (hw y).ne'
  set J : ℝ := ((m % 2 : ℕ) : ℝ)
  -- `r²` is the mean of `w²` with weight `cos²`
  set r : ℝ := √((3 * (m : ℝ) ^ 2 + (k : ℝ) ^ 2) / 4) with hr
  have hr2 : r ^ 2 = (3 * (m : ℝ) ^ 2 + (k : ℝ) ^ 2) / 4 := sq_sqrt (by positivity)
  have hr0 : 0 < r := sqrt_pos.2 (by positivity)
  -- arithmetic: `r² < m² - j²`
  have hM : r ^ 2 < (m : ℝ) ^ 2 - J ^ 2 := by
    have h1 : (k : ℝ) + 1 ≤ m := by exact_mod_cast hkm
    have h2 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rcases Nat.mod_two_eq_zero_or_one m with h0 | h0
    · simp only [J, h0]
      rw [hr2]
      norm_num
      nlinarith
    · simp only [J, h0]
      have h3 : (3 : ℝ) ≤ m := by
        have : 3 ≤ m := by omega
        exact_mod_cast this
      rw [hr2]
      norm_num
      nlinarith
  set M : ℝ := (m : ℝ) ^ 2 - J ^ 2
  have hM0 : 0 < M := (pow_pos hr0 2).trans hM
  have hB : 0 < ∫ y in 0..2 * π, w m k y * cos y ^ 2 := by
    refine intervalIntegral.integral_pos (by positivity)
      (by fun_prop) (fun y _ => mul_nonneg (hw y).le (sq_nonneg _))
      ⟨0, ⟨le_rfl, by positivity⟩, by simpa using hw 0⟩
  -- a trigonometric integral that vanishes: `∫ cos² (w² - r²) = 0`
  have htrig : ∫ y in 0..2 * π, cos y ^ 2 * (w m k y ^ 2 - r ^ 2) = 0 := by
    have hG : ∀ y, HasDerivAt
        (fun y => ((m : ℝ) ^ 2 - (k : ℝ) ^ 2) * (cos y ^ 3 * sin y / 4))
        (cos y ^ 2 * (w m k y ^ 2 - r ^ 2)) y := fun y => by
      have h1 := (((hasDerivAt_cos y).pow 3).mul (hasDerivAt_sin y)).div_const 4
      refine (h1.const_mul ((m : ℝ) ^ 2 - (k : ℝ) ^ 2)).congr_deriv ?_
      have h3 : sin y ^ 2 = 1 - cos y ^ 2 := by linarith [sin_sq_add_cos_sq y]
      rw [w_sq, hr2, h3]
      simp only [Pi.pow_apply]
      push_cast
      ring_nf
      rw [h3]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hG y)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp
  set c : ℝ := (M / r ^ 3 + 1 / r) / 2
  have hpt : ∀ y, w (m : ℝ) k y * cos y ^ 2 + (M - r ^ 2) / r * cos y ^ 2
      - c * (cos y ^ 2 * (w m k y ^ 2 - r ^ 2)) ≤ M * (cos y ^ 2 / w m k y) := fun y => by
    have hy := hw y
    have hy0 := hw0 y
    have hr0' := hr0.ne'
    have e : M * (cos y ^ 2 / w m k y) - (w (m : ℝ) k y * cos y ^ 2 + (M - r ^ 2) / r * cos y ^ 2
          - c * (cos y ^ 2 * (w m k y ^ 2 - r ^ 2)))
        = cos y ^ 2 * (M * (w m k y - r) ^ 2 * (w m k y + 2 * r) / (2 * r ^ 3 * w m k y)
          + (w m k y - r) ^ 2 / (2 * r)) := by
      simp only [c]
      field_simp
      ring
    have h0 : 0 ≤ cos y ^ 2 * (M * (w m k y - r) ^ 2 * (w m k y + 2 * r) /
        (2 * r ^ 3 * w m k y) + (w m k y - r) ^ 2 / (2 * r)) := by positivity
    linarith
  have hδ : 0 < (M - r ^ 2) / r := div_pos (sub_pos.2 hM) hr0
  have hI : ∀ {g : ℝ → ℝ}, Continuous g → IntervalIntegrable g MeasureTheory.volume 0 (2 * π) :=
    fun hg => hg.intervalIntegrable _ _
  have c1 : Continuous fun y => w (m : ℝ) k y * cos y ^ 2 := by fun_prop
  have c2 : Continuous fun y => (M - r ^ 2) / r * cos y ^ 2 := by fun_prop
  have c3 : Continuous fun y => c * (cos y ^ 2 * (w (m : ℝ) k y ^ 2 - r ^ 2)) := by fun_prop
  have c4 : Continuous fun y => M * (cos y ^ 2 / w (m : ℝ) k y) := by
    fun_prop (disch := assumption)
  have hle := intervalIntegral.integral_mono (a := 0) (b := 2 * π) (by positivity)
    (hI ((c1.add c2).sub c3)) (hI c4) hpt
  have e1 := intervalIntegral.integral_sub (hI (c1.add c2)) (hI c3)
  have e2 := intervalIntegral.integral_add (hI c1) (hI c2)
  simp only [Pi.sub_apply, Pi.add_apply] at hle e1
  rw [e1, e2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, htrig, integral_cos_sq] at hle
  simp only [sin_two_pi, cos_two_pi, sin_zero, mul_zero, sub_zero, zero_add] at hle
  rw [rayleigh, div_lt_one hB, rayleigh_cos_num hk' hkm']
  have := mul_pos hδ (show 0 < 2 * π / 2 by positivity)
  linarith

end YauFirstEigenvalue.LawsonTau
