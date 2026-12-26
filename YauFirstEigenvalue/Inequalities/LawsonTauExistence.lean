module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Contracting
public import YauFirstEigenvalue.Inequalities.LawsonTauCone
public import YauFirstEigenvalue.Inequalities.LawsonTauSharp

/-!
# Existence of the low eigenvalues of `τ_{m,k}`

A Rayleigh quotient bounds `λ₁` from above only through the variational principle. This file avoids
it: it solves the equation of a `Mode` for every `lam` and moves `lam` until the boundary condition
holds (shooting).

* `exists_global_solution`, `exists_family`: solutions with `u(0) = 1`, `u'(0) = 0`, defined on all
  of `ℝ` and jointly continuous in `(lam, y)`. Picard iteration in the weighted sup norm.
* `Mode.even_of_flux`, `Mode.antiperiodic`, `Mode.periodic`: such a solution is even; if it has
  `u(π / 2) = 0` or `u'(π / 2) = 0`, then `u(y + π) = -u(y)` or `u(y + π) = u(y)`.
* `exists_first_zero`: for the least `lam` with a zero in `[0, π / 2]`, the zero is `π / 2`.
* `Mode.le_rayleigh`, `exists_mode_of_rayleigh`: Picone's identity. If `e^{ijx} cos y` has Rayleigh
  quotient `< L`, there is a mode with `u(π / 2) = 0` and `lam < L`.
* `exists_mode_sharp`: there is a mode of the sector `j = 2` with `lam ≤ 4 a / b`.
-/

@[expose] public section

open Real Set Filter Topology BoundedContinuousFunction

namespace YauFirstEigenvalue.LawsonTau

/-! ### Global solutions of Lipschitz equations -/

/-- The equation `X' = F(t, X)` with `F(t, ·)` uniformly Lipschitz and `F(t, 0) = 0` has a solution
on all of `ℝ` for every initial value (contraction in the norm `sup ‖X(t)‖ / cosh (2 M t)`). -/
theorem exists_global_solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : ℝ → E → E} {M : ℝ} (hM : 0 < M)
    (hF : Continuous fun p : ℝ × E => F p.1 p.2) (hL : ∀ t x y, ‖F t x - F t y‖ ≤ M * ‖x - y‖)
    (h0 : ∀ t, F t 0 = 0) (x₀ : E) :
    ∃ X : ℝ → E, X 0 = x₀ ∧ ∀ t, HasDerivAt X (F t (X t)) t := by
  set W : ℝ → ℝ := fun t => cosh (2 * M * t) with hW
  have hW0 : ∀ t, 0 < W t := fun t => cosh_pos _
  have hWc : Continuous W := by fun_prop
  have hc : ∀ f : ℝ →ᵇ E, Continuous fun s => F s (W s • f s) := fun f =>
    hF.comp (continuous_id.prodMk (hWc.smul f.continuous))
  -- the basic estimate
  have est : ∀ (g : ℝ → E) (B : ℝ), 0 ≤ B → (∀ s, ‖g s‖ ≤ M * (W s * B)) → ∀ t,
      ‖(W t)⁻¹ • ∫ s in 0..t, g s‖ ≤ B / 2 := fun g B hB hg t => by
    have hi : Continuous fun s => M * (W s * B) := by fun_prop
    have h1 : ∫ s in 0..t, M * (W s * B) = B / 2 * sinh (2 * M * t) := by
      have hd : ∀ s, HasDerivAt (fun s => B / 2 * sinh (2 * M * s)) (M * (W s * B)) s := fun s => by
        refine ((((hasDerivAt_id s).const_mul (2 * M)).sinh).const_mul (B / 2)).congr_deriv ?_
        simp only [id_eq, hW]
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
        (hi.intervalIntegrable _ _)]
      simp
    have h2 := intervalIntegral.norm_integral_le_abs_of_norm_le (a := 0) (b := t)
      (μ := MeasureTheory.volume) (MeasureTheory.ae_of_all _ hg) (hi.intervalIntegrable _ _)
    rw [h1, abs_mul, abs_of_nonneg (by positivity : 0 ≤ B / 2)] at h2
    have h3 : |sinh (2 * M * t)| ≤ W t := by
      have h4 := sinh_lt_cosh (-(2 * M * t))
      rw [sinh_neg, cosh_neg] at h4
      exact abs_le.2 ⟨by linarith, (sinh_lt_cosh _).le⟩
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (hW0 t).le, inv_mul_le_iff₀ (hW0 t), mul_comm]
    exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  have hsm : ∀ s (x : E), ‖W s • x‖ = W s * ‖x‖ := fun s x => by
    rw [norm_smul, Real.norm_of_nonneg (hW0 s).le]
  -- the integral operator
  have hbd : ∀ (f : ℝ →ᵇ E) (t : ℝ),
      ‖(W t)⁻¹ • (x₀ + ∫ s in 0..t, F s (W s • f s))‖ ≤ ‖x₀‖ + ‖f‖ / 2 := fun f t => by
    rw [smul_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ (est _ _ (norm_nonneg _) (fun s => ?_) t))
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg (hW0 t).le, inv_mul_le_iff₀ (hW0 t)]
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_cosh _)
    · have h1 := hL s (W s • f s) 0
      rw [h0, sub_zero, sub_zero, hsm] at h1
      exact h1.trans (by gcongr; exact f.norm_coe_le_norm s)
  let T : (ℝ →ᵇ E) → (ℝ →ᵇ E) := fun f => BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => (W t)⁻¹ • (x₀ + ∫ s in 0..t, F s (W s • f s)))
    ((hWc.inv₀ fun t => (hW0 t).ne').smul (continuous_const.add
      (intervalIntegral.continuous_primitive (fun a b => (hc f).intervalIntegrable a b) 0)))
    (‖x₀‖ + ‖f‖ / 2) (hbd f)
  have hT : ContractingWith (1 / 2) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f g => ?_⟩
    refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun t => ?_
    have h1 : T f t - T g t
        = (W t)⁻¹ • ∫ s in 0..t, (F s (W s • f s) - F s (W s • g s)) := by
      rw [intervalIntegral.integral_sub ((hc f).intervalIntegrable _ _)
        ((hc g).intervalIntegrable _ _)]
      simp only [T, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      rw [← smul_sub, add_sub_add_left_eq_sub]
    rw [dist_eq_norm, h1]
    refine (est _ (dist f g) dist_nonneg (fun s => ?_) t).trans (by push_cast; linarith)
    refine (hL s _ _).trans ?_
    rw [← smul_sub, hsm, ← dist_eq_norm]
    gcongr
    exact f.dist_coe_le_dist s
  have hfix : ∀ t, hT.fixedPoint T t
      = (W t)⁻¹ • (x₀ + ∫ s in 0..t, F s (W s • hT.fixedPoint T s)) := fun t =>
    (DFunLike.congr_fun hT.fixedPoint_isFixedPt t).symm
  set f := hT.fixedPoint T
  have hX : (fun t => W t • f t) = fun t => x₀ + ∫ s in 0..t, F s (W s • f s) := by
    ext t
    rw [hfix t, smul_smul, mul_inv_cancel₀ (hW0 t).ne', one_smul]
  refine ⟨fun t => W t • f t, ?_, fun t => ?_⟩
  · rw [hX]; simp
  · rw [hX]
    exact (((hc f).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add x₀).congr_deriv
      (congrArg (F t) (congrFun hX t))

variable {m k lam : ℝ} {j : ℕ} {u v : ℝ → ℝ}

/-- The solutions with `u(0) = 1`, `u'(0) = 0` for `lam ∈ [a, b]` form a jointly continuous family.
Proof: they are the values at `lam` of one solution in the Banach space `C([a, b], ℝ)²`. -/
theorem exists_family (hk : 0 < k) (hkm : k ≤ m) (j : ℕ) (a b : ℝ) :
    ∃ U V : Icc a b → ℝ → ℝ, (Continuous fun p : Icc a b × ℝ => U p.1 p.2) ∧
      (Continuous fun p : Icc a b × ℝ => V p.1 p.2) ∧
      ∀ lam : Icc a b, U lam 0 = 1 ∧ V lam 0 = 0 ∧ Mode m k j lam (U lam) (V lam) := by
  have hw := w_pos hk hkm
  have hw0 : ∀ t, w m k t ≠ 0 := fun t => (hw t).ne'
  have hwc : Continuous (w m k) := continuous_w
  have hm := hk.trans_le hkm
  let ℓ : C(Icc a b, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  let F : ℝ → C(Icc a b, ℝ) × C(Icc a b, ℝ) → C(Icc a b, ℝ) × C(Icc a b, ℝ) := fun t p =>
    ((w m k t)⁻¹ • p.2, ((j : ℝ) ^ 2 / w m k t) • p.1 - w m k t • (ℓ * p.1))
  have hF : Continuous fun p : ℝ × (C(Icc a b, ℝ) × C(Icc a b, ℝ)) => F p.1 p.2 := by
    have h1 : Continuous fun t => (w m k t)⁻¹ := hwc.inv₀ hw0
    have h2 : Continuous fun t => (j : ℝ) ^ 2 / w m k t := continuous_const.div hwc hw0
    exact ((h1.comp continuous_fst).smul continuous_snd.snd).prodMk
      (((h2.comp continuous_fst).smul continuous_snd.fst).sub
        ((hwc.comp continuous_fst).smul (continuous_const.mul continuous_snd.fst)))
  set B : ℝ := (j : ℝ) ^ 2 / k + m * ‖ℓ‖ with hB
  have hB0 : 0 ≤ B := by positivity
  have hL : ∀ t x y, ‖F t x - F t y‖ ≤ (1 / k + B) * ‖x - y‖ := fun t x y => by
    have h1 : F t x - F t y = F t (x - y) := by
      simp only [F, Prod.mk_sub_mk, Prod.fst_sub, Prod.snd_sub, smul_sub, mul_sub]
      congr 1
      abel
    rw [h1]
    set d := x - y
    have hd1 : ‖d.1‖ ≤ ‖d‖ := norm_fst_le d
    have hd2 : ‖d.2‖ ≤ ‖d‖ := norm_snd_le d
    have hk1 : 0 < 1 / k := by positivity
    refine max_le ?_ ?_
    · change ‖(w m k t)⁻¹ • d.2‖ ≤ _
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (hw t).le, ← one_div]
      calc 1 / w m k t * ‖d.2‖ ≤ 1 / k * ‖d‖ :=
            mul_le_mul (one_div_le_one_div_of_le hk (le_w hk hkm t)) hd2 (norm_nonneg _) hk1.le
        _ ≤ (1 / k + B) * ‖d‖ := by gcongr; linarith
    · change ‖((j : ℝ) ^ 2 / w m k t) • d.1 - w m k t • (ℓ * d.1)‖ ≤ _
      have h2 : ‖((j : ℝ) ^ 2 / w m k t) • d.1‖ ≤ (j : ℝ) ^ 2 / k * ‖d‖ := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by positivity) (hw t).le)]
        exact mul_le_mul (div_le_div_of_nonneg_left (by positivity) hk (le_w hk hkm t)) hd1
          (norm_nonneg _) (by positivity)
      have h3 : ‖w m k t • (ℓ * d.1)‖ ≤ m * ‖ℓ‖ * ‖d‖ := by
        rw [norm_smul, Real.norm_of_nonneg (hw t).le, mul_assoc]
        exact mul_le_mul (w_le hk hkm t) ((norm_mul_le _ _).trans (by gcongr)) (norm_nonneg _)
          hm.le
      refine (norm_sub_le _ _).trans ((add_le_add h2 h3).trans ?_)
      rw [← add_mul, ← hB]
      gcongr
      linarith
  obtain ⟨X, hX0, hX⟩ := exists_global_solution (by positivity) hF hL
    (fun t => by simp [F]) ((1 : C(Icc a b, ℝ)), (0 : C(Icc a b, ℝ)))
  have hXc : Continuous X := continuous_iff_continuousAt.2 fun t => (hX t).continuousAt
  have ev : ∀ (lam : Icc a b) {f : ℝ → C(Icc a b, ℝ)} {f' : C(Icc a b, ℝ)} {t : ℝ},
      HasDerivAt f f' t → HasDerivAt (fun t => f t lam) (f' lam) t := fun lam _ _ t h =>
    (ContinuousMap.evalCLM ℝ lam : C(Icc a b, ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t h
  refine ⟨fun lam t => (X t).1 lam, fun lam t => (X t).2 lam,
    (hXc.fst.comp continuous_snd).eval continuous_fst,
    (hXc.snd.comp continuous_snd).eval continuous_fst, fun lam => ⟨?_, ?_, ?_, ?_, 0, ?_⟩⟩
  · simp [hX0]
  · simp [hX0]
  · intro t
    refine (ev lam (hX t).fst).congr_deriv ?_
    simp [F, div_eq_inv_mul]
  · intro t
    refine (ev lam (hX t).snd).congr_deriv ?_
    simp [F, ℓ]
    ring
  · simp [hX0]

/-! ### Uniqueness and symmetry -/

/-- Two modes with the same data at one point are equal. -/
theorem Mode.eq_of_data (hk : 0 < k) (hkm : k ≤ m) (h : Mode m k j lam u v) {u' v' : ℝ → ℝ}
    (h' : Mode m k j lam u' v') {p : ℝ} (hu : u p = u' p) (hv : v p = v' p) : u = u' := by
  by_contra hne
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hne
  have hd : Mode m k j lam (fun y => u y - u' y) (fun y => v y - v' y) :=
    ⟨fun y => ((h.deriv y).sub (h'.deriv y)).congr_deriv (by ring),
      fun y => ((h.flux y).sub (h'.flux y)).congr_deriv (by ring), y, sub_ne_zero.2 hy⟩
  exact hd.no_double_zero hk hkm (sub_eq_zero.2 hu) (sub_eq_zero.2 hv)

/-- The solution with `u'(0) = 0` is even, and its flux is odd. -/
theorem Mode.even_of_flux (hk : 0 < k) (hkm : k ≤ m) (h : Mode m k j lam u v) (hv : v 0 = 0) :
    (∀ y, u (-y) = u y) ∧ ∀ y, v (-y) = -v y := by
  have hr : Mode m k j lam (fun y => u (-y)) (fun y => -v (-y)) := by
    refine ⟨fun y => ?_, fun y => ?_, ?_⟩
    · have h1 := (h.deriv (-y)).comp y (hasDerivAt_neg y)
      rw [mul_neg_one, w_neg, ← neg_div] at h1
      exact h1
    · have h1 := ((h.flux (-y)).comp y (hasDerivAt_neg y)).neg
      rw [mul_neg_one, neg_neg, w_neg] at h1
      exact h1
    · obtain ⟨y, hy⟩ := h.ne_zero
      exact ⟨-y, by simpa using hy⟩
  have he : (fun y => u (-y)) = u := hr.eq_of_data hk hkm h (p := 0) (by simp) (by simp [hv])
  refine ⟨congrFun he, fun y => ?_⟩
  have h1 := hr.deriv y
  rw [he] at h1
  have h2 := (div_left_inj₀ (w_pos hk hkm y).ne').1 (h1.unique (h.deriv y))
  linarith

/-- `u'(0) = 0` and `u(π / 2) = 0`: then `u(y + π) = -u(y)`. -/
theorem Mode.antiperiodic (hk : 0 < k) (hkm : k ≤ m) (h : Mode m k j lam u v) (hv : v 0 = 0)
    (h1 : u (π / 2) = 0) (y : ℝ) : u (y + π) = -u y := by
  obtain ⟨he, ho⟩ := h.even_of_flux hk hkm hv
  have e : -(π / 2) + π = π / 2 := by ring
  refine congrFun (h.shift.eq_of_data hk hkm h.neg (p := -(π / 2)) ?_ ?_) y
  · rw [e, he, h1, neg_zero]
  · rw [e, ho, neg_neg]

/-- `u'(0) = 0` and `u'(π / 2) = 0`: then `u(y + π) = u(y)`. -/
theorem Mode.periodic (hk : 0 < k) (hkm : k ≤ m) (h : Mode m k j lam u v) (hv : v 0 = 0)
    (h1 : v (π / 2) = 0) (y : ℝ) : u (y + π) = u y := by
  obtain ⟨he, ho⟩ := h.even_of_flux hk hkm hv
  have e : -(π / 2) + π = π / 2 := by ring
  refine congrFun (h.shift.eq_of_data hk hkm h (p := -(π / 2)) ?_ ?_) y
  · rw [e, he]
  · rw [e, ho, h1, neg_zero]

/-! ### The first zero, as `lam` grows -/

theorem pos_of_ne_zero {b : ℝ} (hu : Continuous u) (h0 : 0 < u 0) (hne : ∀ y ∈ Icc 0 b, u y ≠ 0) :
    ∀ y ∈ Icc 0 b, 0 < u y := fun y hy => by
  by_contra! hc
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hy.1 hu.continuousOn ⟨hc, h0.le⟩
  exact hne z ⟨hz.1, hz.2.trans hy.2⟩ hz0

/-- An even solution with a zero has `lam ≥ j² / m²`. -/
theorem Mode.sector_le_of_zero (hk : 0 < k) (hkm : k ≤ m) (h : Mode m k j lam u v)
    (he : ∀ y, u (-y) = u y) {y : ℝ} (hy : 0 < y) (h0 : u y = 0) :
    (j : ℝ) ^ 2 / m ^ 2 ≤ lam := by
  obtain ⟨u', v', h', a, b, -, hab, -, ha, hb, hpos⟩ :=
    h.exists_nodal hk hkm (show -y < y by linarith) (by rw [he, h0]) h0
  exact h'.barta_nodal hk hkm hab ha hb hpos (φ := fun _ => 1) (ψ := fun _ => 0)
    (ψ' := fun _ => 0) (fun y => by simpa using hasDerivAt_const y (1 : ℝ))
    (fun y => hasDerivAt_const y 0) (fun y _ => by simpa using sector_potential_le hk hkm j y)
    (fun _ _ => one_pos) zero_le_one zero_le_one

/-- If some solution of the family has a zero in `[0, π / 2]`, then for the least such `lam` the
zero is `π / 2` and the solution is nonnegative before it. -/
theorem exists_first_zero (hk : 0 < k) (hkm : k ≤ m) {a b : ℝ} {U V : Icc a b → ℝ → ℝ}
    (hU : Continuous fun p : Icc a b × ℝ => U p.1 p.2)
    (hM : ∀ lam : Icc a b, U lam 0 = 1 ∧ V lam 0 = 0 ∧ Mode m k j lam (U lam) (V lam))
    (ha : a < (j : ℝ) ^ 2 / m ^ 2) (hz : ∃ lam, ∃ y ∈ Icc 0 (π / 2), U lam y = 0) :
    ∃ lam, U lam (π / 2) = 0 ∧ ∀ y ∈ Icc 0 (π / 2), 0 ≤ U lam y := by
  set S : Set (Icc a b × Icc (0 : ℝ) (π / 2)) := {p | U p.1 p.2 = 0}
  have hS : IsCompact S := (isClosed_eq (hU.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))) continuous_const).isCompact
  have hne : S.Nonempty := let ⟨lam, y, hy, h⟩ := hz; ⟨(lam, ⟨y, hy⟩), h⟩
  obtain ⟨⟨lam, y, hy⟩, h0, hmin⟩ := hS.exists_isMinOn hne continuous_fst.continuousOn
  change U lam y = 0 at h0
  obtain ⟨h1, h2, h3⟩ := hM lam
  have hy0 : 0 < y := lt_of_le_of_ne hy.1 fun e => by
    rw [← e, h1] at h0
    exact one_ne_zero h0
  have hlam : a < lam :=
    ha.trans_le (h3.sector_le_of_zero hk hkm (h3.even_of_flux hk hkm h2).1 hy0 h0)
  have hbelow : ∀ mu : Icc a b, mu < lam → ∀ z ∈ Icc 0 (π / 2), 0 < U mu z := fun mu hmu =>
    pos_of_ne_zero (hM mu).2.2.cont (by rw [(hM mu).1]; exact one_pos) fun z hz h =>
      absurd (hmin (show (mu, ⟨z, hz⟩) ∈ S from h)) (not_le.2 hmu)
  have hnn : ∀ z ∈ Icc 0 (π / 2), 0 ≤ U lam z := fun z hz => by
    have hcl : IsClosed {mu : Icc a b | 0 ≤ U mu z} :=
      isClosed_le continuous_const (hU.comp (continuous_id.prodMk continuous_const))
    have hsub : Iio lam ⊆ {mu : Icc a b | 0 ≤ U mu z} := fun mu hmu => (hbelow mu hmu z hz).le
    have hne : (Iio lam).Nonempty := ⟨⟨a, le_rfl, hlam.le.trans lam.2.2⟩, hlam⟩
    exact hcl.closure_subset_iff.2 hsub (by rw [closure_Iio' hne]; exact self_mem_Iic)
  rcases hy.2.eq_or_lt with e | hlt
  · exact ⟨lam, e ▸ h0, hnn⟩
  · exfalso
    have hloc : IsLocalMin (U lam) y := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hy0, hlt⟩] with z hz
      rw [h0]
      exact hnn z (Ioo_subset_Icc_self hz)
    exact h3.no_double_zero hk hkm h0 ((div_eq_zero_iff.1
      (hloc.hasDerivAt_eq_zero (h3.deriv y))).resolve_right (w_pos hk hkm y).ne')

/-! ### A mode below the Rayleigh quotient of `cos y` -/

/-- **Picone's identity.** If the even solution has no zero on `[0, π / 2]`, then `lam` is at most
the Rayleigh quotient of `e^{ijx} cos y`. -/
theorem Mode.le_rayleigh (hk : 0 < k) (hkm : k ≤ m) (h : Mode m k j lam u v) (hv : v 0 = 0)
    (hpos : ∀ y ∈ Icc 0 (π / 2), 0 < u y) : lam ≤ rayleigh m k j cos (fun y => -sin y) := by
  have hw := w_pos hk hkm
  have hw0 : ∀ y, w m k y ≠ 0 := fun y => (hw y).ne'
  have hcw : Continuous (w m k) := continuous_w
  have hπ : 0 ≤ π / 2 := by positivity
  have hfc : Continuous fun y => w m k y * (-sin y) ^ 2 + (j : ℝ) ^ 2 * cos y ^ 2 / w m k y := by
    fun_prop (disch := assumption)
  have hgc : Continuous fun y => w m k y * cos y ^ 2 := by fun_prop
  have hlc : Continuous fun y => lam * (w m k y * cos y ^ 2) := continuous_const.mul hgc
  have hdc : Continuous fun y => w m k y * (-sin y) ^ 2 + (j : ℝ) ^ 2 * cos y ^ 2 / w m k y
      - lam * (w m k y * cos y ^ 2) := hfc.sub hlc
  have hd : ∀ y ∈ Icc 0 (π / 2), HasDerivAt (fun y => (∫ t in 0..y,
      (w m k t * (-sin t) ^ 2 + (j : ℝ) ^ 2 * cos t ^ 2 / w m k t - lam * (w m k t * cos t ^ 2)))
        - cos y ^ 2 * v y / u y) ((w m k y * sin y + cos y * v y / u y) ^ 2 / w m k y) y :=
    fun y hy => by
      have hu := (hpos y hy).ne'
      have hwy := hw0 y
      refine ((hdc.integral_hasStrictDerivAt 0 y).hasDerivAt.sub
        ((((hasDerivAt_cos y).pow 2).mul (h.flux y)).div (h.deriv y) hu)).congr_deriv ?_
      simp only [Pi.mul_apply, Pi.pow_apply]
      push_cast
      field_simp
      ring
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 (π / 2))
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt)
    fun y hy => by
      rw [(hd y (interior_subset hy)).deriv]
      have := hw y
      positivity
  have h1 := hmono (left_mem_Icc.2 hπ) (right_mem_Icc.2 hπ) hπ
  simp only [intervalIntegral.integral_same, hv, mul_zero, zero_div, sub_zero, cos_pi_div_two,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at h1
  rw [intervalIntegral.integral_sub (hfc.intervalIntegrable _ _) (hlc.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at h1
  have hG : 0 < ∫ y in 0..2 * π, w m k y * cos y ^ 2 := by
    refine intervalIntegral.integral_pos (by positivity) hgc.continuousOn
      (fun y _ => mul_nonneg (hw y).le (sq_nonneg _))
      ⟨0, ⟨le_rfl, by positivity⟩, by simpa using hw 0⟩
  rw [rayleigh, le_div_iff₀ hG,
    integral_circle hfc (fun y => by simp [w_neg]) (fun y => by simp [w_add_pi, sin_add_pi,
      cos_add_pi]), integral_circle hgc (fun y => by simp [w_neg])
      (fun y => by simp [w_add_pi, cos_add_pi])]
  linarith

/-- Every number above the Rayleigh quotient of `e^{ijx} cos y` has an eigenvalue of this symmetry
type below it. -/
theorem exists_mode_of_rayleigh (hk : 0 < k) (hkm : k ≤ m) (j : ℕ) {L : ℝ}
    (hL : rayleigh m k j cos (fun y => -sin y) < L) :
    ∃ lam < L, ∃ u v, Mode m k j lam u v ∧ v 0 = 0 ∧ u (π / 2) = 0 := by
  obtain ⟨b, hb1, hb2⟩ := exists_between hL
  have hJ : 0 ≤ (j : ℝ) ^ 2 / m ^ 2 := by positivity
  have hab : min (-1) b ≤ b := min_le_right _ _
  obtain ⟨U, V, hU, -, hM⟩ := exists_family hk hkm j (min (-1) b) b
  obtain ⟨lam, h0, -⟩ := exists_first_zero hk hkm hU hM (by linarith [min_le_left (-1) b]) (by
    by_contra! hc
    have h1 := hM ⟨b, right_mem_Icc.2 hab⟩
    exact absurd (h1.2.2.le_rayleigh hk hkm h1.2.1 (pos_of_ne_zero h1.2.2.cont
      (by rw [h1.1]; exact one_pos) (hc _))) (not_le.2 hb1))
  exact ⟨lam, lam.2.2.trans_lt hb2, U lam, V lam, (hM lam).2.2, (hM lam).2.1, h0⟩

/-! ### A mode below the Rayleigh quotient of `e^{2ix}` -/

/-- **Barta's inequality for the positive mode of the sector `j = 2`**, from Riccati's equation for
`v / u`: there is an eigenvalue `lam ≤ 4 a / b = 4 K / (m² E)`. -/
theorem exists_mode_sharp (hk : 0 < k) (hkm : k ≤ m) :
    ∃ lam ≤ 4 * quarterInv m k / quarterLength m k, ∃ u v,
      Mode m k 2 lam u v ∧ v 0 = 0 ∧ v (π / 2) = 0 := by
  have hw := w_pos hk hkm
  have hm := hk.trans_le hkm
  have ha0 := quarterInv_pos hk hkm
  have hb0 := quarterLength_pos hk hkm
  have hπ : 0 < π / 2 := by positivity
  set c := 4 * quarterInv m k / quarterLength m k with hcdef
  have hc : 0 < c := by positivity
  have hJ : (0 : ℝ) < ((2 : ℕ) : ℝ) ^ 2 / m ^ 2 := by positivity
  obtain ⟨U, V, hU, hV, hM⟩ := exists_family hk hkm 2 0 c
  have hone : ∀ lam, 0 < U lam 0 := fun lam => by rw [(hM lam).1]; exact one_pos
  -- for `lam = 0` the flux is positive at `π / 2`
  have h0 : 0 < V ⟨0, left_mem_Icc.2 hc.le⟩ (π / 2) := by
    obtain ⟨h1, h2, h3⟩ := hM ⟨0, left_mem_Icc.2 hc.le⟩
    have hpos := pos_of_ne_zero (b := π / 2) h3.cont (hone _) fun y hy h => by
      have hy0 : 0 < y := lt_of_le_of_ne hy.1 fun e => by
        rw [← e, h1] at h
        exact one_ne_zero h
      exact absurd (h3.sector_le_of_zero hk hkm (h3.even_of_flux hk hkm h2).1 hy0 h) (not_le.2 hJ)
    have hmono := strictMonoOn_of_deriv_pos (convex_Icc 0 (π / 2))
      (fun y _ => (h3.flux y).continuousAt.continuousWithinAt) fun y hy => by
        rw [(h3.flux y).deriv, zero_mul, sub_zero]
        have h4 := hpos y (interior_subset hy)
        have h5 := hw y
        positivity
    have h4 := hmono (left_mem_Icc.2 hπ.le) (right_mem_Icc.2 hπ.le) hπ
    rwa [h2] at h4
  -- for some `lam` it is not
  obtain ⟨l, hl⟩ : ∃ l, V l (π / 2) ≤ 0 := by
    by_cases hz : ∃ lam, ∃ y ∈ Icc 0 (π / 2), U lam y = 0
    · obtain ⟨lam, h1, hnn⟩ := exists_first_zero hk hkm hU hM hJ hz
      refine ⟨lam, ?_⟩
      have h2 := deriv_nonpos_right hπ ((hM lam).2.2.deriv _)
        (fun y hy => hnn y (Ioo_subset_Icc_self hy)) h1
      simpa [div_mul_cancel₀ _ (hw (π / 2)).ne'] using
        mul_nonpos_of_nonpos_of_nonneg h2 (hw (π / 2)).le
    · push Not at hz
      obtain ⟨h1, h2, h3⟩ := hM ⟨c, right_mem_Icc.2 hc.le⟩
      refine ⟨⟨c, right_mem_Icc.2 hc.le⟩, ?_⟩
      set u := U ⟨c, right_mem_Icc.2 hc.le⟩
      set v := V ⟨c, right_mem_Icc.2 hc.le⟩
      have hpos := pos_of_ne_zero (b := π / 2) h3.cont (hone _) (hz _)
      have hq1 : Continuous fun y => 4 * (1 / w m k y) :=
        continuous_const.mul (continuous_inv_w hk hkm)
      have hq2 : Continuous fun y => c * w m k y := continuous_const.mul continuous_w
      have hq : Continuous fun y => 4 * (1 / w m k y) - c * w m k y := hq1.sub hq2
      have hd : ∀ y ∈ Icc 0 (π / 2), HasDerivAt
          (fun y => v y / u y - ∫ t in 0..y, (4 * (1 / w m k t) - c * w m k t))
          (-(v y ^ 2 / (w m k y * u y ^ 2))) y := fun y hy => by
        have hu := (hpos y hy).ne'
        have hwy := (hw y).ne'
        refine (((h3.flux y).div (h3.deriv y) hu).sub
          (hq.integral_hasStrictDerivAt 0 y).hasDerivAt).congr_deriv ?_
        push_cast
        field_simp
        ring
      have hanti := antitoneOn_of_deriv_nonpos (convex_Icc 0 (π / 2))
        (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
        (fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt)
        fun y hy => by
          rw [(hd y (interior_subset hy)).deriv]
          have h4 := hw y
          exact neg_nonpos.2 (by positivity)
      have h4 := hanti (left_mem_Icc.2 hπ.le) (right_mem_Icc.2 hπ.le) hπ.le
      have h5 : ∫ t in 0..π / 2, (4 * (1 / w m k t) - c * w m k t) = 0 := by
        rw [intervalIntegral.integral_sub (hq1.intervalIntegrable _ _)
          (hq2.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
        change 4 * quarterInv m k - c * quarterLength m k = 0
        rw [hcdef, div_mul_cancel₀ _ hb0.ne', sub_self]
      simp only [intervalIntegral.integral_same, h2, zero_div, sub_zero, h5] at h4
      have h6 := hpos _ (right_mem_Icc.2 hπ.le)
      simpa [div_mul_cancel₀ _ h6.ne'] using mul_nonpos_of_nonpos_of_nonneg h4 h6.le
  have : PreconnectedSpace (Icc 0 c) := Subtype.preconnectedSpace isPreconnected_Icc
  obtain ⟨lam, hlam⟩ := mem_range_of_exists_le_of_exists_ge
    (hV.comp (continuous_id.prodMk continuous_const) :
      Continuous fun lam : Icc 0 c => V lam (π / 2)) ⟨l, hl⟩ ⟨_, h0.le⟩
  exact ⟨lam, lam.2.2, U lam, V lam, (hM lam).2.2, (hM lam).2.1, hlam⟩

end YauFirstEigenvalue.LawsonTau
