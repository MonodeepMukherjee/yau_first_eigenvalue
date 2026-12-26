module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Fourier.AddCircle
public import YauFirstEigenvalue.Inequalities.LawsonTauExistence
public import YauFirstEigenvalue.Inequalities.LawsonTauImmersion

/-!
# The first eigenvalue of `τ_{m,k}` and of the cone tori `T_{α,β}`

`Eigenfunction m k σ lam φ`: the `C²` function `φ(x, y)` is `2π`-periodic in `x` and `y`, invariant
under `(x, y) ↦ (x + π, σ y)`, not zero, and `-Δ φ = lam φ` for the metric `w² dx² + dy²`,
`w² = m² cos² y + k² sin² y`. With `σ = sigma m k` these are the eigenfunctions of Lawson's surface
`τ_{m,k}` (`LawsonTauImmersion`), with `σ y = y + π` those of `T_{m,k}` (`LawsonTauCone`).
`firstEigenvalue` is the infimum of the positive eigenvalues.

* `Eigenfunction.exists_mode`, `Mode.eigenfunction`: separation of variables, in both directions.
* `firstEigenvalue_tau_lt_one`: `λ₁(τ_{m,k}) < 1` for `m > k`.
* `firstEigenvalue_tau_eq_two_iff`: `λ₁(τ_{m,k}) = 2` if and only if `τ_{m,k}` is embedded.
* `le_firstEigenvalue_tau`, `firstEigenvalue_tau_le`, `sharp_le_firstEigenvalue_tau`: with
  `a = ∫₀^{π/2} 1/w`, `b = ∫₀^{π/2} w`, `c = 4 a / b` and `cosh F = m / k`,
  `min (4 / m²) (tanh F / F) ≤ λ₁ ≤ c`, and `c / (1 + 4 a²) ≤ λ₁` for `m ≥ 7`.
  `max_le_firstEigenvalue_tau` combines the lower bounds for all `m > k`, and
  `firstEigenvalue_tau_le_rayleigh` is a second upper bound, the better one for small `m`.
* `two_le_firstEigenvalue_cone_iff`: `λ₁(T_{α,β}) ≥ 2` if and only if `α ≤ 1` and `β ≤ 1`.
* `firstEigenvalue_cone_eq_two_iff`: `λ₁(T_{α,β}) = 2` if and only if `max α β = 1`.
* `Eigenfunction.two_le_of_invariant`: on the immersed tori `τ_{m,k}`, `m ≥ k` odd, eigenfunctions
  with the rotational symmetry of order `m` satisfy Yau's bound `lam ≥ 2`.
-/

@[expose] public section

open Real Set Filter Topology

namespace YauFirstEigenvalue.LawsonTau

variable {m k lam : ℝ} {j : ℕ} {u v : ℝ → ℝ} {σ : ℝ → ℝ} {φ : ℝ → ℝ → ℝ}

/-- The Laplacian of the metric `w² dx² + dy²`: `φ_xx / w² + (w φ_y)_y / w`. -/
noncomputable def laplacian (m k : ℝ) (φ : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun x => deriv (fun x => φ x y) x) x / w m k y ^ 2 +
    deriv (fun y => w m k y * deriv (fun y => φ x y) y) y / w m k y

/-- Eigenfunctions of the closed surface `ℝ² / ⟨(2π, 0), (0, 2π), (x, y) ↦ (x + π, σ y)⟩`. -/
structure Eigenfunction (m k : ℝ) (σ : ℝ → ℝ) (lam : ℝ) (φ : ℝ → ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 2 fun p : ℝ × ℝ => φ p.1 p.2
  periodic_x : ∀ x y, φ (x + 2 * π) y = φ x y
  periodic_y : ∀ x y, φ x (y + 2 * π) = φ x y
  deck : ∀ x y, φ (x + π) (σ y) = φ x y
  eqn : ∀ x y, laplacian m k φ x y = -(lam * φ x y)
  ne_zero : ∃ x y, φ x y ≠ 0

/-- The infimum of the positive eigenvalues. The spectrum of a closed surface is discrete, so this
is the least positive eigenvalue `λ₁`. -/
noncomputable def firstEigenvalue (m k : ℝ) (σ : ℝ → ℝ) : ℝ :=
  sInf {lam | 0 < lam ∧ ∃ φ, Eigenfunction m k σ lam φ}

/-! ### From modes to eigenfunctions -/

theorem contDiff_w (hk : 0 < k) (hkm : k ≤ m) : ContDiff ℝ 1 (w m k) := by
  unfold w
  refine ContDiff.sqrt (by fun_prop) fun y => ?_
  rw [← w_sq]
  exact (pow_pos (w_pos hk hkm y) 2).ne'

theorem Mode.contDiff (hk : 0 < k) (hkm : k ≤ m) (h : Mode m k j lam u v) : ContDiff ℝ 2 u := by
  have hw0 : ∀ y, w m k y ≠ 0 := fun y => (w_pos hk hkm y).ne'
  have hcw : Continuous (w m k) := continuous_w
  have hu : Continuous u := h.cont
  have hv : ContDiff ℝ 1 v := contDiff_one_iff_deriv.2 ⟨fun y => (h.flux y).differentiableAt, by
    rw [show _root_.deriv v = _ from funext fun y => (h.flux y).deriv]
    fun_prop (disch := assumption)⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun y => (h.deriv y).differentiableAt, by simp, ?_⟩
  rw [show _root_.deriv u = _ from funext fun y => (h.deriv y).deriv]
  exact hv.div (contDiff_w hk hkm) hw0

/-- `cos (j x) u(y)` is an eigenfunction. -/
theorem Mode.eigenfunction (hk : 0 < k) (hkm : k ≤ m) (h : Mode m k j lam u v)
    (hper : ∀ y, u (y + 2 * π) = u y) (hσ : ∀ y, u (σ y) = (-1) ^ j * u y) :
    Eigenfunction m k σ lam fun x y => cos (j * x) * u y where
  contDiff := by
    have h1 : ContDiff ℝ 2 fun p : ℝ × ℝ => cos (j * p.1) := by fun_prop
    exact h1.mul ((h.contDiff hk hkm).comp contDiff_snd)
  periodic_x x y := by
    rw [show (j : ℝ) * (x + 2 * π) = j * x + j * (2 * π) by ring, cos_add_nat_mul_two_pi]
  periodic_y x y := by rw [hper]
  deck x y := by
    rw [hσ, show (j : ℝ) * (x + π) = j * x + j * π by ring, cos_add_nat_mul_pi]
    have : ((-1 : ℝ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
    linear_combination cos (j * x) * u y * this
  eqn x y := by
    have hw0 : ∀ y, w m k y ≠ 0 := fun y => (w_pos hk hkm y).ne'
    have h1 : ∀ x, HasDerivAt (fun x => cos (j * x) * u y) (-(j * sin (j * x)) * u y) x := by
      intro x
      simpa [mul_comm] using ((((hasDerivAt_id x).const_mul (j : ℝ)).cos).mul_const (u y))
    have h2 : HasDerivAt (fun x => -(j * sin (j * x)) * u y) (-(j ^ 2 * cos (j * x)) * u y) x := by
      refine (((((hasDerivAt_id x).const_mul (j : ℝ)).sin).const_mul (j : ℝ)).neg.mul_const
        (u y)).congr_deriv ?_
      simp only [id_eq]
      ring
    have h3 : (fun y => w m k y * _root_.deriv (fun y => cos (j * x) * u y) y)
        = fun y => cos (j * x) * v y := by
      ext y
      rw [((h.deriv y).const_mul (cos (j * x))).deriv]
      have := hw0 y
      field_simp
    rw [laplacian, show (fun x => _root_.deriv (fun x => cos (j * x) * u y) x) = _ from
      funext fun x => (h1 x).deriv, h2.deriv, h3, ((h.flux y).const_mul (cos (j * x))).deriv]
    have := hw0 y
    field_simp
    ring
  ne_zero := by
    obtain ⟨y, hy⟩ := h.ne_zero
    exact ⟨0, y, by simpa using hy⟩

/-! ### From eigenfunctions to modes -/

/-- Differentiation under the integral sign. -/
theorem hasDerivAt_integral_param {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 1 fun p : ℝ × ℝ => f p.1 p.2)
    (a b y : ℝ) : HasDerivAt (fun y => ∫ x in a..b, f x y)
      (∫ x in a..b, deriv (fun y => f x y) y) y := by
  have hf' : ContDiff ℝ 1 (Function.uncurry fun y x => f x y) :=
    hf.comp (contDiff_snd.prodMk contDiff_fst)
  have h1 := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := MeasureTheory.volume)
    (f := fun y x => f x y) (x₀ := y) (u := univ) univ_mem (a := a) (b := b)
    hf'.contDiffOn).hasDerivAt
  refine h1.congr_deriv ?_
  have hc : Continuous fun x => fderiv ℝ (fun y => f x y) y :=
    (ContDiff.fderiv (n := 0) (f := fun x y => f x y) (g := fun _ => y) hf contDiff_const
      (by norm_num)).continuous
  rw [ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable _ _)]
  rfl

theorem contDiff_dy {n : WithTop ℕ∞} (hφ : ContDiff ℝ (n + 1) fun p : ℝ × ℝ => φ p.1 p.2) :
    ContDiff ℝ n fun p : ℝ × ℝ => deriv (fun y => φ p.1 y) p.2 :=
  ContDiff.fderiv_apply (f := fun (p : ℝ × ℝ) y => φ p.1 y) (g := Prod.snd) (k := fun _ => 1)
    (hφ.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)) contDiff_snd contDiff_const
    le_rfl

theorem contDiff_dx {n : WithTop ℕ∞} (hφ : ContDiff ℝ (n + 1) fun p : ℝ × ℝ => φ p.1 p.2) :
    ContDiff ℝ n fun p : ℝ × ℝ => deriv (fun x => φ x p.2) p.1 :=
  ContDiff.fderiv_apply (f := fun (p : ℝ × ℝ) x => φ x p.2) (g := Prod.fst) (k := fun _ => 1)
    (hφ.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))) contDiff_fst contDiff_const
    le_rfl

/-- **Separation of variables.** The coefficient `∫ φ(x, y) c(x) dx`, `c'' = -j² c`, of an
eigenfunction is a mode of the sector `j`, if it is not zero. -/
theorem Eigenfunction.mode (hk : 0 < k) (hkm : k ≤ m) (h : Eigenfunction m k σ lam φ)
    {c dc : ℝ → ℝ} (hc : ∀ x, HasDerivAt c (dc x) x)
    (hdc : ∀ x, HasDerivAt dc (-((j : ℝ) ^ 2 * c x)) x) (hcp : ∀ x, c (x + 2 * π) = c x)
    (hne : ∃ y, ∫ x in 0..2 * π, φ x y * c x ≠ 0) :
    Mode m k j lam (fun y => ∫ x in 0..2 * π, φ x y * c x)
      fun y => ∫ x in 0..2 * π, w m k y * deriv (fun y => φ x y) y * c x := by
  have hw0 : ∀ y, w m k y ≠ 0 := fun y => (w_pos hk hkm y).ne'
  have h2 : ContDiff ℝ (1 + 1) fun p : ℝ × ℝ => φ p.1 p.2 := by
    rw [show (1 : WithTop ℕ∞) + 1 = 2 by norm_num]
    exact h.contDiff
  have hcc : Continuous c := continuous_iff_continuousAt.2 fun x => (hc x).continuousAt
  have hdcc : Continuous dc := continuous_iff_continuousAt.2 fun x => (hdc x).continuousAt
  have hc1 : ContDiff ℝ 1 c := contDiff_one_iff_deriv.2 ⟨fun x => (hc x).differentiableAt, by
    rwa [show deriv c = dc from funext fun x => (hc x).deriv]⟩
  have hc1' : ContDiff ℝ 1 fun p : ℝ × ℝ => c p.1 := hc1.comp contDiff_fst
  have hw1 : ContDiff ℝ 1 fun p : ℝ × ℝ => w m k p.2 := (contDiff_w hk hkm).comp contDiff_snd
  have hφ1 : ContDiff ℝ 1 fun p : ℝ × ℝ => φ p.1 p.2 := h2.of_le (by norm_num)
  have hy1 := contDiff_dy h2
  have hx1 := contDiff_dx h2
  have hP : ContDiff ℝ 1 fun p : ℝ × ℝ => w m k p.2 * deriv (fun y => φ p.1 y) p.2 := hw1.mul hy1
  refine ⟨fun y => ?_, fun y => ?_, hne⟩
  · refine (hasDerivAt_integral_param (hφ1.mul hc1') 0 (2 * π) y).congr_deriv ?_
    rw [← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have hd : DifferentiableAt ℝ (fun y => φ x y) y :=
      (hφ1.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero y
    have := hw0 y
    rw [deriv_mul_const hd]
    field_simp
  · refine (hasDerivAt_integral_param (hP.mul hc1') 0 (2 * π) y).congr_deriv ?_
    -- in `x`: `∫ φ_xx c = -j² ∫ φ c`
    have hdx : ∀ x, HasDerivAt (fun x => φ x y) (deriv (fun x => φ x y) x) x := fun x =>
      ((hφ1.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero x).hasDerivAt
    have hx1y : ContDiff ℝ 1 fun x => deriv (fun x => φ x y) x :=
      hx1.comp (contDiff_id.prodMk contDiff_const)
    have hdxx : ∀ x, HasDerivAt (fun x => deriv (fun x => φ x y) x)
        (deriv (fun x => deriv (fun x => φ x y) x) x) x := fun x =>
      (hx1y.differentiable one_ne_zero x).hasDerivAt
    have hcφ : Continuous fun x => φ x y :=
      (hφ1.comp (contDiff_id.prodMk contDiff_const)).continuous
    have hcxx : Continuous fun x => deriv (fun x => deriv (fun x => φ x y) x) x :=
      hx1y.continuous_deriv le_rfl
    have hexact : ∫ x in 0..2 * π, (deriv (fun x => deriv (fun x => φ x y) x) x * c x
        + (j : ℝ) ^ 2 * (φ x y * c x)) = 0 := by
      have hd : ∀ x, HasDerivAt (fun x => deriv (fun x => φ x y) x * c x - φ x y * dc x)
          (deriv (fun x => deriv (fun x => φ x y) x) x * c x + (j : ℝ) ^ 2 * (φ x y * c x)) x :=
        fun x => (((hdxx x).mul (hc x)).sub ((hdx x).mul (hdc x))).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)]
      -- the boundary terms cancel by periodicity
      have p1 : c (2 * π) = c 0 := by simpa using hcp 0
      have p2 : φ (2 * π) y = φ 0 y := by simpa using h.periodic_x 0 y
      have p3 : dc (2 * π) = dc 0 := by
        have h3 := (hc (0 + 2 * π)).comp_add_const 0 (2 * π)
        rw [show (fun x => c (x + 2 * π)) = c from funext hcp, zero_add] at h3
        exact h3.unique (hc 0)
      have p4 : deriv (fun x => φ x y) (2 * π) = deriv (fun x => φ x y) 0 := by
        have h3 := (hdx (0 + 2 * π)).comp_add_const 0 (2 * π)
        rw [show (fun x => φ (x + 2 * π) y) = fun x => φ x y from
          funext fun x => h.periodic_x x y, zero_add] at h3
        exact h3.unique (hdx 0)
      rw [p1, p2, p3, p4, sub_self]
    have hi1 : Continuous fun x => deriv (fun x => deriv (fun x => φ x y) x) x * c x :=
      hcxx.mul hcc
    have hi2 : Continuous fun x => (j : ℝ) ^ 2 * (φ x y * c x) :=
      continuous_const.mul (hcφ.mul hcc)
    rw [intervalIntegral.integral_add (hi1.intervalIntegrable _ _) (hi2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul] at hexact
    -- the eigenvalue equation
    have hpt : ∀ x, deriv (fun y => w m k y * deriv (fun y => φ x y) y * c x) y
        = -(lam * w m k y) * (φ x y * c x)
          - 1 / w m k y * (deriv (fun x => deriv (fun x => φ x y) x) x * c x) := fun x => by
      have hd : DifferentiableAt ℝ (fun y => w m k y * deriv (fun y => φ x y) y) y :=
        (hP.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero y
      rw [deriv_mul_const hd]
      have h3 := h.eqn x y
      rw [laplacian] at h3
      have h4 := hw0 y
      field_simp at h3 ⊢
      linear_combination c x * h3
    have hi3 : Continuous fun x => -(lam * w m k y) * (φ x y * c x) :=
      continuous_const.mul (hcφ.mul hcc)
    have hi4 : Continuous fun x =>
        1 / w m k y * (deriv (fun x => deriv (fun x => φ x y) x) x * c x) :=
      continuous_const.mul hi1
    rw [intervalIntegral.integral_congr fun x _ => hpt x, intervalIntegral.integral_sub
      (hi3.intervalIntegrable _ _) (hi4.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linear_combination -(1 / w m k y) * hexact

/-- A continuous periodic function with vanishing Fourier coefficients is zero. -/
theorem exists_coeff_ne_zero {f : ℝ → ℝ} (hf : Continuous f) (hper : ∀ x, f (x + 2 * π) = f x)
    (hne : ∃ x, f x ≠ 0) : ∃ j : ℕ, (∫ x in 0..2 * π, f x * cos (j * x)) ≠ 0 ∨
      (∫ x in 0..2 * π, f x * sin (j * x)) ≠ 0 := by
  by_contra! h
  have : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
  have hp : Function.Periodic (fun x => (f x : ℂ)) (2 * π) := fun x => by simp [hper]
  let F : C(AddCircle (2 * π), ℂ) :=
    ⟨hp.lift, continuous_coinduced_dom.2 (Complex.continuous_ofReal.comp hf)⟩
  have hF : ∀ n : ℤ, fourierCoeff F n = 0 := fun n => by
    have hcs : (∫ x in 0..2 * π, f x * cos (n * x)) = 0 ∧
        ∫ x in 0..2 * π, f x * sin (n * x) = 0 := by
      obtain ⟨j, rfl | rfl⟩ := n.eq_nat_or_neg
      · exact_mod_cast h j
      · simpa [neg_mul, cos_neg, sin_neg] using h j
    have e : ∀ x : ℝ, fourier (-n) (x : AddCircle (2 * π)) • F (x : AddCircle (2 * π))
        = ((f x * cos (n * x) : ℝ) : ℂ) - ((f x * sin (n * x) : ℝ) : ℂ) * Complex.I := fun x => by
      rw [fourier_coe_apply]
      change _ • (f x : ℂ) = _
      have h1 : 2 * (π : ℂ) * Complex.I * ((-n : ℤ) : ℂ) * x / ((2 * π : ℝ) : ℂ)
          = ((-(n * x) : ℝ) : ℂ) * Complex.I := by
        have : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
        push_cast
        field_simp
      rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_neg, sin_neg,
        smul_eq_mul]
      push_cast
      ring
    have hi1 : Continuous fun x : ℝ => ((f x * cos (n * x) : ℝ) : ℂ) := by fun_prop
    have hi2 : Continuous fun x : ℝ => ((f x * sin (n * x) : ℝ) : ℂ) * Complex.I := by fun_prop
    rw [fourierCoeff_eq_intervalIntegral _ _ 0, zero_add,
      intervalIntegral.integral_congr fun x _ => e x,
      intervalIntegral.integral_sub (hi1.intervalIntegrable _ _) (hi2.intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal, hcs.1, hcs.2]
    simp
  obtain ⟨x, hx⟩ := hne
  have h1 := has_pointwise_sum_fourier_series_of_summable (f := F)
    (by rw [show fourierCoeff F = 0 from funext hF]; exact summable_zero) (x : AddCircle (2 * π))
  simp only [hF, zero_smul] at h1
  have h2 : (f x : ℂ) = 0 := h1.unique hasSum_zero
  exact hx (by exact_mod_cast h2)

/-- Every eigenfunction has a nonzero mode with the same eigenvalue and the same symmetry. -/
theorem Eigenfunction.exists_mode (hk : 0 < k) (hkm : k ≤ m) (h : Eigenfunction m k σ lam φ) :
    ∃ j u v, Mode m k j lam u v ∧ (∀ y, u (y + 2 * π) = u y) ∧
      ∀ y, u (σ y) = (-1) ^ j * u y := by
  obtain ⟨x₀, y₀, h0⟩ := h.ne_zero
  have hc : Continuous fun p : ℝ × ℝ => φ p.1 p.2 := h.contDiff.continuous
  have hcy : ∀ y, Continuous fun x => φ x y := fun y =>
    hc.comp (continuous_id.prodMk continuous_const)
  obtain ⟨j, hj⟩ := exists_coeff_ne_zero (hcy y₀) (fun x => h.periodic_x x y₀) ⟨x₀, h0⟩
  -- symmetry of a coefficient
  have key : ∀ {c dc : ℝ → ℝ}, (∀ x, HasDerivAt c (dc x) x) →
      (∀ x, HasDerivAt dc (-((j : ℝ) ^ 2 * c x)) x) → (∀ x, c (x + π) = (-1) ^ j * c x) →
      (∫ x in 0..2 * π, φ x y₀ * c x) ≠ 0 → ∃ j u v, Mode m k j lam u v ∧
        (∀ y, u (y + 2 * π) = u y) ∧ ∀ y, u (σ y) = (-1) ^ j * u y := by
    intro c dc hc1 hc2 hcπ hne
    have hs : ((-1 : ℝ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
    have hcp : ∀ x, c (x + 2 * π) = c x := fun x => by
      rw [two_mul, ← add_assoc, hcπ, hcπ, ← mul_assoc, hs, one_mul]
    refine ⟨j, _, _, h.mode hk hkm hc1 hc2 hcp ⟨y₀, hne⟩, fun y => ?_, fun y => ?_⟩
    · simp only [h.periodic_y]
    · have hp : Function.Periodic (fun x => φ x (σ y) * c x) (2 * π) := fun x => by
        simp only [h.periodic_x, hcp]
      have h1 := intervalIntegral.integral_comp_add_right (fun x => φ x (σ y) * c x) π
        (a := 0) (b := 2 * π)
      have h2 := hp.intervalIntegral_add_eq π 0
      rw [zero_add, add_comm (2 * π) π, h2, zero_add] at h1
      rw [← h1, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [h.deck, hcπ]
      ring
  have e : ∀ x : ℝ, (j : ℝ) * (x + π) = j * x + j * π := fun x => by ring
  rcases hj with hj | hj
  · refine key (c := fun x => cos (j * x)) (dc := fun x => -(j * sin (j * x))) (fun x => ?_)
      (fun x => ?_) (fun x => by rw [e, cos_add_nat_mul_pi]) hj
    · simpa [mul_comm] using ((hasDerivAt_id x).const_mul (j : ℝ)).cos
    · refine ((((hasDerivAt_id x).const_mul (j : ℝ)).sin).const_mul (j : ℝ)).neg.congr_deriv ?_
      simp only [id_eq]
      ring
  · refine key (c := fun x => sin (j * x)) (dc := fun x => j * cos (j * x)) (fun x => ?_)
      (fun x => ?_) (fun x => by rw [e, sin_add_nat_mul_pi]) hj
    · simpa [mul_comm] using ((hasDerivAt_id x).const_mul (j : ℝ)).sin
    · refine ((((hasDerivAt_id x).const_mul (j : ℝ)).cos).const_mul (j : ℝ)).congr_deriv ?_
      simp only [id_eq]
      ring

/-! ### The first eigenvalue -/

theorem firstEigenvalue_le (hlam : 0 < lam) (h : Eigenfunction m k σ lam φ) :
    firstEigenvalue m k σ ≤ lam :=
  csInf_le ⟨0, fun _ h => h.1.le⟩ ⟨hlam, φ, h⟩

/-- The mode of `exists_mode_sharp` lives on every surface in question: `λ₁ ≤ c = 4 a / b`. -/
theorem exists_eigenfunction_sharp (hk : 0 < k) (hkm : k ≤ m)
    (hσ : ∀ u : ℝ → ℝ, (∀ y, u (-y) = u y) → (∀ y, u (y + π) = u y) → ∀ y, u (σ y) = u y) :
    ∃ lam ≤ 4 * quarterInv m k / quarterLength m k, 0 < lam ∧
      ∃ φ, Eigenfunction m k σ lam φ := by
  obtain ⟨lam, hlam, u, v, h, h0, h1⟩ := exists_mode_sharp hk hkm
  have hper := h.periodic hk hkm h0 h1
  have hper2 : ∀ y, u (y + 2 * π) = u y := fun y => by rw [two_mul, ← add_assoc, hper, hper]
  have hm := hk.trans_le hkm
  exact ⟨lam, hlam, (by positivity : (0 : ℝ) < ((2 : ℕ) : ℝ) ^ 2 / m ^ 2).trans_le
    (h.sector_le hk hkm hper2), _, h.eigenfunction hk hkm hper2
    fun y => by rw [hσ u (h.even_of_flux hk hkm h0).1 hper, neg_one_sq, one_mul]⟩

theorem le_firstEigenvalue (hk : 0 < k) (hkm : k ≤ m)
    (hσ : ∀ u : ℝ → ℝ, (∀ y, u (-y) = u y) → (∀ y, u (y + π) = u y) → ∀ y, u (σ y) = u y)
    {c : ℝ} (hc : ∀ j lam u v, Mode m k j lam u v → (∀ y, u (y + 2 * π) = u y) →
      (∀ y, u (σ y) = (-1) ^ j * u y) → 0 < lam → c ≤ lam) : c ≤ firstEigenvalue m k σ := by
  obtain ⟨lam, -, h⟩ := exists_eigenfunction_sharp hk hkm hσ
  refine le_csInf ⟨lam, h⟩ fun mu ⟨hmu, φ, hφ⟩ => ?_
  obtain ⟨j, u, v, h1, h2, h3⟩ := hφ.exists_mode hk hkm
  exact hc j mu u v h1 h2 h3 hmu

/-! ### Lawson's surfaces `τ_{m,k}` -/

theorem deck_iff_sigma {m k : ℕ} : Deck m k j u ↔ (∀ y, u (y + 2 * π) = u y) ∧
    ∀ y, u (sigma m k y) = (-1) ^ j * u y := by
  rw [Deck]
  refine and_congr_right fun _ => ?_
  unfold sigma
  split_ifs <;> rfl

theorem sigma_invariant (m k : ℕ) (u : ℝ → ℝ) (he : ∀ y, u (-y) = u y)
    (hp : ∀ y, u (y + π) = u y) (y : ℝ) : u (sigma m k y) = u y := by
  unfold sigma
  split_ifs
  · exact he y
  · rw [show π - y = -y + π by ring, hp, he]
  · exact hp y

theorem neckConst_pos (hk : 0 < k) (hkm : k < m) : 0 < neckConst m k := by
  rw [neckConst_eq hk hkm]
  have := angleMax_pos hk hkm
  have := hk.trans hkm
  have := sqrt_pos.2 (sq_diff_pos hk hkm)
  positivity

section tau

variable {m k : ℕ}

/-- **Upper bound**: `λ₁(τ_{m,k}) ≤ 4 a / b = 4 K / (m² E)`. -/
theorem firstEigenvalue_tau_le (hk : 0 < k) (hkm : k ≤ m) :
    firstEigenvalue m k (sigma m k) ≤ 4 * quarterInv m k / quarterLength m k := by
  obtain ⟨lam, h1, h2, φ, h3⟩ := exists_eigenfunction_sharp (m := m) (k := k)
    (by exact_mod_cast hk) (by exact_mod_cast hkm) (sigma_invariant m k)
  exact (firstEigenvalue_le h2 h3).trans h1

/-- **Lower bound**, for all `m > k`. -/
theorem le_firstEigenvalue_tau (hk : 0 < k) (hkm : k < m) :
    min (4 / (m : ℝ) ^ 2) (neckConst m k) ≤ firstEigenvalue m k (sigma m k) :=
  le_firstEigenvalue (by exact_mod_cast hk) (by exact_mod_cast hkm.le) (sigma_invariant m k)
    fun _ _ _ _ h h1 h2 hlam => h.lower_bound hk hkm (deck_iff_sigma.2 ⟨h1, h2⟩) hlam

/-- **Sharp lower bound**, for `m ≥ 7`. -/
theorem sharp_le_firstEigenvalue_tau (hk : 0 < k) (hkm : k < m) (hm : 7 ≤ m) :
    4 * quarterInv m k / quarterLength m k / (1 + 4 * quarterInv m k ^ 2)
      ≤ firstEigenvalue m k (sigma m k) :=
  le_firstEigenvalue (by exact_mod_cast hk) (by exact_mod_cast hkm.le) (sigma_invariant m k)
    fun _ _ _ _ h h1 h2 hlam => h.sharp_lower_bound hk hkm hm (deck_iff_sigma.2 ⟨h1, h2⟩) hlam

/-- Both lower bounds in one, for all `m > k`: `tanh F / F` belongs to the sectors `j ≤ 1`, the
maximum to the sectors `j ≥ 2`. -/
theorem max_le_firstEigenvalue_tau (hk : 0 < k) (hkm : k < m) :
    min (max (4 / (m : ℝ) ^ 2)
      (4 * quarterInv m k / quarterLength m k / (1 + 4 * quarterInv m k ^ 2))) (neckConst m k)
      ≤ firstEigenvalue m k (sigma m k) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkm.le
  refine le_firstEigenvalue hk' hkm' (sigma_invariant m k) fun j lam u v h h1 h2 hlam => ?_
  rcases lt_or_ge j 2 with hj | hj
  · exact (min_le_right _ _).trans (h.neck_le hk hkm (deck_iff_sigma.2 ⟨h1, h2⟩) hlam hj)
  · refine (min_le_left _ _).trans (max_le ?_ (h.sharp_sector_le hk' hkm' h1 hj))
    have : (2 : ℝ) ≤ j := by exact_mod_cast hj
    exact (div_le_div_of_nonneg_right (by nlinarith) (by positivity)).trans
      (h.sector_le hk' hkm' h1)

/-- **Second upper bound**: the Rayleigh quotient of `e^{iεx} cos y`, `ε = m % 2`. -/
theorem firstEigenvalue_tau_le_rayleigh (hk : 0 < k) (hkm : k < m) :
    firstEigenvalue m k (sigma m k) ≤ rayleigh m k (m % 2) cos fun y => -sin y := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkm' : (k : ℝ) < m := by exact_mod_cast hkm
  refine le_of_forall_gt_imp_ge_of_dense fun L hL => ?_
  obtain ⟨lam, hlam, u, v, h, h0, h1⟩ := exists_mode_of_rayleigh hk' hkm'.le (m % 2) hL
  have ha := h.antiperiodic hk' hkm'.le h0 h1
  have he := (h.even_of_flux hk' hkm'.le h0).1
  have hpos : 0 < lam := by
    have h2 := h.neck_le_of_cos hk' hkm' le_rfl (by linarith [pi_pos] : -(π / 2) < π / 2) le_rfl
      (by rw [he, h1]) h1
    have h3 := neckConst_pos hk' hkm'
    have h4 : 0 ≤ ((m % 2 : ℕ) : ℝ) ^ 2 / (m : ℝ) ^ 2 := by positivity
    linarith
  refine (firstEigenvalue_le hpos (h.eigenfunction hk' hkm'.le
    (fun y => by rw [two_mul, ← add_assoc, ha, ha, neg_neg]) fun y => ?_)).trans hlam.le
  unfold sigma
  split_ifs with hm hk
  · rw [he, Nat.even_iff.1 hm, pow_zero, one_mul]
  · rw [show π - y = -y + π by ring, ha, he, Nat.not_even_iff.1 hm, pow_one, neg_one_mul]
  · rw [ha, Nat.not_even_iff.1 hm, pow_one, neg_one_mul]

/-- **`λ₁(τ_{m,k}) < 1 = n / 2` for `m > k`.** -/
theorem firstEigenvalue_tau_lt_one (hk : 0 < k) (hkm : k < m) :
    firstEigenvalue m k (sigma m k) < 1 :=
  (firstEigenvalue_tau_le_rayleigh hk hkm).trans_lt (rayleigh_cos_lt_one hk hkm)

end tau

/-! ### The tori `T_{α,β}` in the sphere with two cone circles -/

theorem torus_invariant (u : ℝ → ℝ) (_ : ∀ y, u (-y) = u y) (hp : ∀ y, u (y + π) = u y) (y : ℝ) :
    u (y + π) = u y := hp y

/-- `y ↦ π / 2 - y` exchanges `α` and `β`. -/
theorem Eigenfunction.swap (h : Eigenfunction k m (· + π) lam φ) :
    Eigenfunction m k (· + π) lam fun x y => φ x (π / 2 - y) where
  contDiff := h.contDiff.comp (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd))
  periodic_x x y := h.periodic_x x _
  periodic_y x y := by
    rw [← h.periodic_y x (π / 2 - (y + 2 * π))]
    ring_nf
  deck x y := by
    rw [← h.periodic_y (x + π) (π / 2 - (y + π)), ← h.deck x (π / 2 - y)]
    ring_nf
  eqn x y := by
    have e1 : (fun y => w m k y * deriv (fun y => φ x (π / 2 - y)) y)
        = fun y => -(w k m (π / 2 - y) * deriv (fun y => φ x y) (π / 2 - y)) := by
      ext y
      rw [deriv_comp_const_sub (fun y => φ x y), w_swap, mul_neg]
    have h1 := h.eqn x (π / 2 - y)
    rw [laplacian] at h1 ⊢
    rw [e1, deriv.fun_neg, deriv_comp_const_sub
      (fun y => w k m y * deriv (fun y => φ x y) y), neg_neg, ← h1, w_swap (m := m) (k := k),
      sub_sub_cancel]
  ne_zero := by
    obtain ⟨x, y, hy⟩ := h.ne_zero
    exact ⟨x, π / 2 - y, by rwa [sub_sub_cancel]⟩

theorem firstEigenvalue_swap (m k : ℝ) :
    firstEigenvalue k m (· + π) = firstEigenvalue m k (· + π) := by
  unfold firstEigenvalue
  congr 1
  ext lam
  exact and_congr_right fun _ => ⟨fun ⟨_, h⟩ => ⟨_, h.swap⟩, fun ⟨_, h⟩ => ⟨_, h.swap⟩⟩

/-- **Lower bound for cone angles `≤ 2π`**, `β ≤ α ≤ 1`. -/
theorem le_firstEigenvalue_cone {α β : ℝ} (hβ : 0 < β) (hβα : β ≤ α) (hα : α ≤ 1) :
    min (1 + 1 / α ^ 2) (2 + 2 * β ^ 2 / α ^ 2) ≤ firstEigenvalue α β (· + π) :=
  le_firstEigenvalue hβ hβα torus_invariant
    fun _ _ _ _ h _ h2 hlam => h.cone_le hβ hβα hα h2 hlam

theorem two_le_firstEigenvalue_cone {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hα1 : α ≤ 1)
    (hβ1 : β ≤ 1) : 2 ≤ firstEigenvalue α β (· + π) := by
  wlog h : β ≤ α generalizing α β
  · rw [← firstEigenvalue_swap]
    exact this hβ hα hβ1 hα1 (le_of_not_ge h)
  · exact le_firstEigenvalue hβ h torus_invariant
      fun _ _ _ _ h _ h2 hlam => h.two_le hα hβ hα1 hβ1 h2 hlam

/-- **Above the threshold**: if one of the cone angles is larger than `2π`, then `λ₁ < 2`. -/
theorem firstEigenvalue_cone_lt_two {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (h1 : 1 < max α β) :
    firstEigenvalue α β (· + π) < 2 := by
  wlog h : β ≤ α generalizing α β
  · rw [← firstEigenvalue_swap]
    exact this hβ hα (by rwa [max_comm]) (le_of_not_ge h)
  rw [max_eq_left h] at h1
  obtain ⟨lam, hlam, u, v, hm, h0, h2⟩ :=
    exists_mode_of_rayleigh hβ h 1 (rayleigh_cos_lt_two hβ h h1)
  have ha := hm.antiperiodic hβ h h0 h2
  have hper : ∀ y, u (y + 2 * π) = u y := fun y => by rw [two_mul, ← add_assoc, ha, ha, neg_neg]
  exact (firstEigenvalue_le ((by positivity : (0 : ℝ) < ((1 : ℕ) : ℝ) ^ 2 / α ^ 2).trans_le
    (hm.sector_le hβ h hper))
    (hm.eigenfunction hβ h hper fun y => by rw [ha, pow_one, neg_one_mul])).trans_lt hlam

/-- **The cone-angle threshold**: `λ₁(T_{α,β}) ≥ 2` if and only if both cone angles `2πα`, `2πβ`
are at most `2π`. -/
theorem two_le_firstEigenvalue_cone_iff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    2 ≤ firstEigenvalue α β (· + π) ↔ α ≤ 1 ∧ β ≤ 1 := by
  refine ⟨fun h => ?_, fun h => two_le_firstEigenvalue_cone hα hβ h.1 h.2⟩
  rw [← max_le_iff]
  exact le_of_not_gt fun h1 => absurd h (not_le.2 (firstEigenvalue_cone_lt_two hα hβ h1))

/-- `e^{ix} cos y` is a coordinate on `S³(1, β)`. -/
theorem mode_cos_one {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) :
    Mode 1 β 1 2 cos fun y => -(w 1 β y * sin y) where
  deriv y := (hasDerivAt_cos y).congr_deriv (by
    have := (w_pos hβ hβ1 y).ne'
    field_simp)
  flux y := (hasDerivAt_flux_cos hβ hβ1 y).congr_deriv (by push_cast; ring)
  ne_zero := ⟨0, by simp⟩

/-- **Yau's equality `λ₁ = 2` on the tori `T_{α,β}`** holds if and only if the larger cone angle is
`2π`. -/
theorem firstEigenvalue_cone_eq_two_iff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    firstEigenvalue α β (· + π) = 2 ↔ max α β = 1 := by
  wlog h : β ≤ α generalizing α β
  · rw [← firstEigenvalue_swap, max_comm]
    exact this hβ hα (le_of_not_ge h)
  rw [max_eq_left h]
  constructor
  · intro h2
    refine le_antisymm ((two_le_firstEigenvalue_cone_iff hα hβ).1 h2.ge).1
      (le_of_not_gt fun h1 => ?_)
    have h3 := le_firstEigenvalue_cone hβ h h1.le
    have h4 : 1 < 1 / α ^ 2 := by
      rw [lt_div_iff₀ (by positivity), one_mul]
      exact pow_lt_one₀ hα.le h1 two_ne_zero
    have h5 : 0 < 2 * β ^ 2 / α ^ 2 := by positivity
    rw [h2, min_le_iff] at h3
    rcases h3 with h3 | h3 <;> linarith
  · rintro rfl
    refine le_antisymm (firstEigenvalue_le two_pos ((mode_cos_one hβ h).eigenfunction hβ h
      cos_add_two_pi fun y => by simp [cos_add_pi])) (two_le_firstEigenvalue_cone hα hβ le_rfl h)

/-! ### The immersed tori `τ_{m,k}`: functions with rotational symmetry -/

theorem w_eq_mul (hm : 0 < m) (y : ℝ) : w m k y = m * w 1 (k / m) y := by
  rw [w, w, ← sqrt_sq hm.le, ← sqrt_mul (sq_nonneg m), sqrt_sq hm.le]
  congr 1
  field_simp

/-- **Descent.** `x ↦ x + 2π / m` is the rotation `(z₁, z₂) ↦ (z₁, e^{2πik/m} z₂)` of order `m`.
For odd `m`, `k` an eigenfunction of `τ_{m,k}` invariant under it is an eigenfunction of
`T_{1,k/m}`. -/
theorem Eigenfunction.descend {m k : ℕ} (hm : Odd m) (hk : Odd k)
    (h : Eigenfunction m k (sigma m k) lam φ) (hinv : ∀ x y, φ (x + 2 * π / m) y = φ x y) :
    Eigenfunction 1 (k / m) (· + π) lam fun x y => φ ((m : ℝ)⁻¹ * x) y := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm.pos
  have hσ : sigma m k = (· + π) := funext fun y => by
    simp [sigma, Nat.not_even_iff_odd.2 hm, Nat.not_even_iff_odd.2 hk]
  refine ⟨h.contDiff.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd), fun x y => ?_,
    fun x y => h.periodic_y _ y, fun x y => ?_, fun x y => ?_, ?_⟩
  · rw [← hinv ((m : ℝ)⁻¹ * x) y]
    congr 1
    field_simp
  · -- `π / m = π - ((m - 1) / 2) (2π / m)`
    obtain ⟨a, ha⟩ := hm
    have hp : Function.Periodic (fun x => φ x (y + π)) (2 * π / m) := fun x => hinv x _
    rw [← h.deck _ y, hσ]
    refine (hp.nat_mul a ((m : ℝ)⁻¹ * (x + π))).symm.trans ?_
    congr 1
    have : (m : ℝ) = 2 * a + 1 := by exact_mod_cast ha
    field_simp
    rw [this]
    ring
  · have h1 := h.eqn ((m : ℝ)⁻¹ * x) y
    rw [laplacian] at h1 ⊢
    have e1 : (fun x => deriv (fun x => φ ((m : ℝ)⁻¹ * x) y) x)
        = fun x => (m : ℝ)⁻¹ * deriv (fun x => φ x y) ((m : ℝ)⁻¹ * x) := by
      ext x
      rw [deriv_comp_mul_left (m : ℝ)⁻¹ (fun x => φ x y), smul_eq_mul]
    have e2 : (fun y => w 1 (k / m) y * deriv (fun y => φ ((m : ℝ)⁻¹ * x) y) y)
        = fun y => (m : ℝ)⁻¹ * (w m k y * deriv (fun y => φ ((m : ℝ)⁻¹ * x) y) y) := by
      ext y
      rw [w_eq_mul hm0]
      field_simp
    rw [e1, e2, deriv_const_mul_field, deriv_const_mul_field,
      deriv_comp_mul_left (m : ℝ)⁻¹ (deriv fun x => φ x y), smul_eq_mul, ← h1, w_eq_mul hm0]
    field_simp
  · obtain ⟨x, y, hy⟩ := h.ne_zero
    exact ⟨m * x, y, by rwa [inv_mul_cancel_left₀ hm0.ne']⟩

/-- **Yau's bound for symmetric functions on the immersed tori.** For odd `m ≥ k` every eigenvalue
`lam > 0` of `τ_{m,k}` with an eigenfunction invariant under the rotation of order `m` has
`2 ≤ lam`. -/
theorem Eigenfunction.two_le_of_invariant {m k : ℕ} (hm : Odd m) (hk : Odd k) (hkm : k ≤ m)
    (h : Eigenfunction m k (sigma m k) lam φ) (hinv : ∀ x y, φ (x + 2 * π / m) y = φ x y)
    (hlam : 0 < lam) : 2 ≤ lam := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm.pos
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk.pos
  exact (two_le_firstEigenvalue_cone one_pos (div_pos hk0 hm0) le_rfl
    ((div_le_one hm0).2 (by exact_mod_cast hkm))).trans
    (firstEigenvalue_le hlam (h.descend hm hk hinv))

/-! ### Yau's equality on Lawson's family -/

/-- **On Lawson's family `τ_{m,k}`, `λ₁ = 2` if and only if the surface is embedded.** -/
theorem firstEigenvalue_tau_eq_two_iff {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m) (hmk : m.Coprime k) :
    firstEigenvalue m k (sigma m k) = 2 ↔ TauEmbedded m k := by
  rw [tauEmbedded_iff hk hkm]
  constructor
  · intro h
    have h1 : k = m := by
      by_contra hne
      have h2 := firstEigenvalue_tau_lt_one hk (lt_of_le_of_ne hkm hne)
      rw [h] at h2
      norm_num at h2
    subst h1
    rw [Nat.coprime_self] at hmk
    exact ⟨hmk, hmk⟩
  · rintro ⟨rfl, rfl⟩
    rw [show sigma 1 1 = (· + π) from funext fun y => by simp [sigma], Nat.cast_one]
    exact (firstEigenvalue_cone_eq_two_iff one_pos one_pos).2 (max_self 1)

end YauFirstEigenvalue.LawsonTau
