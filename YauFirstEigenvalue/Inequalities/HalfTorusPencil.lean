module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Force balance decides Yau's equality on pencils of half-tori

The half-torus `H_φ = {θ₂ = θ₁ + φ}` of `S³` is a flat annulus `[0, π / 2] × S¹` that joins the
great circles `C = {z₂ = 0}` and `C' = {z₁ = 0}`. Finitely many of them, with angles `φ a` and
multiplicities `w a > 0`, form a surface with two singular circles. Unions of Clifford tori through
`C` and `C'` are examples; they are the limits of the desingularizations of Choe-Soret and
Kapouleas-Wiygul.

A function in the sector `e^{ijx}` consists of functions `u a` on `[0, π / 2]` with
`-u'' + j² u = lam u`, continuous on both circles, whose derivatives satisfy Kirchhoff's law there.
The *force* is `S = ∑ w a e^{i φ a}`. It is the sum of the conormals of the sheets along `C`, and
it has to vanish in every gluing construction.

* `isLeast_pencil`: the least positive eigenvalue is `1 + ((2 / π) arccos (|S| / W))²`, `W = ∑ w`.
* `pencil_eq_two_iff`: it equals Yau's value `2` iff the force vanishes.
* `one_le_pencil`: it is never less than the Choi-Wang value `n / 2 = 1`.

The separation of variables on the union is standard and is not formalized here. Solutions are
taken on all of `ℝ`, which is no restriction for a linear equation with constant coefficients.
-/

@[expose] public section

open Real Set Finset
open Complex (I ofReal_ne_zero ofReal_mul ofReal_sum ofReal_one ofReal_zero mul_conj
  normSq_eq_norm_sq)

namespace YauFirstEigenvalue.Pencil

variable {ι : Type*} [Fintype ι]

/-- The sum of the `j`-th powers of the directions of the sheets, with multiplicities. -/
noncomputable def force (w φ : ι → ℝ) (j : ℤ) : ℂ := ∑ a, w a * Complex.exp (j * φ a * I)

/-- The first eigenvalue predicted by the force. -/
noncomputable def lamOne (w φ : ι → ℝ) : ℝ :=
  1 + (2 / π * arccos (‖force w φ 1‖ / ∑ a, w a)) ^ 2

/-- An eigenfunction `e^{ijx} u a y` on the pencil with angles `φ` and multiplicities `w`;
`v a` is the derivative of `u a`. -/
structure Mode (w φ : ι → ℝ) (j : ℤ) (lam : ℝ) (u v : ι → ℝ → ℂ) : Prop where
  deriv : ∀ a y, HasDerivAt (u a) (v a y) y
  deriv₂ : ∀ a y, HasDerivAt (v a) (((j ^ 2 - lam : ℝ) : ℂ) * u a y) y
  left : ∃ A, ∀ a, u a 0 = A
  right : ∃ B, ∀ a, u a (π / 2) = B * Complex.exp (j * φ a * I)
  kirchhoff_left : ∑ a, w a * v a 0 = 0
  kirchhoff_right : ∑ a, w a * Complex.exp (-(j * φ a * I)) * v a (π / 2) = 0

/-- `lam` is an eigenvalue of the pencil. -/
def IsEigenvalue (w φ : ι → ℝ) (lam : ℝ) : Prop :=
  ∃ j u v, Mode w φ j lam u v ∧ ∃ a y, u a y ≠ 0

/-! ### The equation `f'' = κ f` -/

/-- Solutions of `f'' = κ f` with initial values `(1, 0)` and `(0, 1)`. -/
structure Basis (κ : ℝ) (c s : ℝ → ℝ) : Prop where
  dc : ∀ y, HasDerivAt c (κ * s y) y
  ds : ∀ y, HasDerivAt s (c y) y
  c0 : c 0 = 1
  s0 : s 0 = 0

theorem basis_cos {μ : ℝ} (hμ : 0 < μ) :
    Basis (-μ ^ 2) (fun y => cos (μ * y)) (fun y => sin (μ * y) / μ) where
  dc y := by
    refine ((hasDerivAt_id y).const_mul μ).cos.congr_deriv ?_
    simp only [id]; field_simp
  ds y := by
    refine (((hasDerivAt_id y).const_mul μ).sin.div_const μ).congr_deriv ?_
    simp only [id]; field_simp
  c0 := by simp
  s0 := by simp

theorem basis_one : Basis 0 (fun _ => 1) (fun y => y) where
  dc y := by simpa using hasDerivAt_const y (1 : ℝ)
  ds y := hasDerivAt_id y
  c0 := rfl
  s0 := rfl

theorem basis_cosh {μ : ℝ} (hμ : 0 < μ) :
    Basis (μ ^ 2) (fun y => cosh (μ * y)) (fun y => sinh (μ * y) / μ) where
  dc y := by
    refine ((hasDerivAt_id y).const_mul μ).cosh.congr_deriv ?_
    simp only [id]; field_simp
  ds y := by
    refine (((hasDerivAt_id y).const_mul μ).sinh.div_const μ).congr_deriv ?_
    simp only [id]; field_simp
  c0 := by simp
  s0 := by simp

/-- A solution is determined by its initial values. -/
theorem Basis.repr {κ : ℝ} {c s : ℝ → ℝ} (h : Basis κ c s) {f g : ℝ → ℂ}
    (hf : ∀ y, HasDerivAt f (g y) y) (hg : ∀ y, HasDerivAt g ((κ : ℂ) * f y) y) (y : ℝ) :
    f y = f 0 * c y + g 0 * s y ∧ g y = κ * (f 0 * s y) + g 0 * c y := by
  have dc := fun y => (h.dc y).ofReal_comp
  have ds := fun y => (h.ds y).ofReal_comp
  have const : ∀ {F : ℝ → ℂ}, (∀ y, HasDerivAt F 0 y) → F y = F 0 := fun hF =>
    is_const_of_deriv_eq_zero (fun y => (hF y).differentiableAt) (fun y => (hF y).deriv) y 0
  have e1 := const (F := fun y => f y * c y - g y * s y) fun y =>
    (((hf y).mul (dc y)).sub ((hg y).mul (ds y))).congr_deriv (by push_cast; ring)
  have e2 := const (F := fun y => g y * c y - κ * (f y * s y)) fun y =>
    (((hg y).mul (dc y)).sub (((hf y).mul (ds y)).const_mul (κ : ℂ))).congr_deriv
      (by push_cast; ring)
  have e3 := const (F := fun y => (c y : ℂ) * c y - κ * (s y * s y)) fun y =>
    (((dc y).mul (dc y)).sub (((ds y).mul (ds y)).const_mul (κ : ℂ))).congr_deriv
      (by push_cast; ring)
  simp only [h.c0, h.s0, ofReal_one, ofReal_zero, mul_one, mul_zero, sub_zero] at e1 e2 e3
  constructor
  · linear_combination (c y : ℂ) * e1 + (s y : ℂ) * e2 - f y * e3
  · linear_combination (κ : ℂ) * (s y : ℂ) * e1 + (c y : ℂ) * e2 - g y * e3

/-- Below the first eigenvalue: `c (π / 2) > ρ` in the sector `j = ±1`, and in general
`s (π / 2) > 0`. -/
theorem exists_basis {κ : ℝ} (hκ : -4 < κ) : ∃ c s, Basis κ c s ∧ 0 < s (π / 2) ∧
    (κ < 0 → c (π / 2) ^ 2 < 1) ∧ (0 < κ → 1 < c (π / 2)) ∧
    (∀ ρ ∈ Icc (0 : ℝ) 1, -(2 / π * arccos ρ) ^ 2 < κ → ρ < c (π / 2)) := by
  have hπ := pi_pos
  rcases lt_trichotomy κ 0 with h | h | h
  · obtain ⟨μ, hμ, rfl⟩ : ∃ μ : ℝ, 0 < μ ∧ κ = -μ ^ 2 :=
      ⟨√(-κ), sqrt_pos.2 (by linarith), by rw [sq_sqrt (by linarith)]; ring⟩
    have hμ2 : μ < 2 := by nlinarith
    have hs : 0 < sin (μ * (π / 2)) := sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
    refine ⟨_, _, basis_cos hμ, div_pos hs hμ, fun _ => ?_, fun h' => absurd h' (by linarith),
      fun ρ hρ hlt => ?_⟩
    · have := sin_sq_add_cos_sq (μ * (π / 2))
      change cos (μ * (π / 2)) ^ 2 < 1
      nlinarith [pow_pos hs 2]
    · have h0 : 0 ≤ 2 / π * arccos ρ := mul_nonneg (by positivity) (arccos_nonneg ρ)
      have h1 : μ < 2 / π * arccos ρ := lt_of_pow_lt_pow_left₀ 2 h0 (by linarith)
      have h2 : μ * (π / 2) < arccos ρ := by
        have := mul_lt_mul_of_pos_right h1 (show 0 < π / 2 by positivity)
        rwa [show 2 / π * arccos ρ * (π / 2) = arccos ρ by field_simp] at this
      have h3 := cos_lt_cos_of_nonneg_of_le_pi (by positivity) (arccos_le_pi ρ) h2
      rwa [cos_arccos (by linarith [hρ.1]) hρ.2] at h3
  · subst h
    refine ⟨_, _, basis_one, by positivity, fun h => absurd h (lt_irrefl _),
      fun h => absurd h (lt_irrefl _), fun ρ hρ hlt => lt_of_le_of_ne hρ.2 ?_⟩
    rintro rfl
    simp at hlt
  · obtain ⟨μ, hμ, rfl⟩ : ∃ μ : ℝ, 0 < μ ∧ κ = μ ^ 2 := ⟨√κ, sqrt_pos.2 h, (sq_sqrt h.le).symm⟩
    have hc : 1 < cosh (μ * (π / 2)) := one_lt_cosh.2 (by positivity)
    exact ⟨_, _, basis_cosh hμ, div_pos (sinh_pos_iff.2 (by positivity)) hμ,
      fun h' => absurd h' (by linarith), fun _ => hc, fun ρ hρ _ => hρ.2.trans_lt hc⟩

/-! ### The force -/

theorem norm_force_le {w φ : ι → ℝ} (hw : ∀ a, 0 < w a) (j : ℤ) :
    ‖force w φ j‖ ≤ ∑ a, w a := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  rw [norm_mul, show (j * φ a * I : ℂ) = ((j * φ a : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (hw a).le]

theorem conj_force (w φ : ι → ℝ) (j : ℤ) :
    ∑ a, w a * Complex.exp (-(j * φ a * I)) = starRingEnd ℂ (force w φ j) := by
  rw [force, map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [map_mul, ← Complex.exp_conj]
  simp

theorem norm_force_neg_one (w φ : ι → ℝ) : ‖force w φ (-1)‖ = ‖force w φ 1‖ := by
  rw [← Complex.norm_conj (force w φ 1), ← conj_force, force]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  congr 2
  push_cast; ring

/-! ### The theorem -/

/-- If `|S_j| ≠ W |c (π / 2)|`, the only mode is zero. -/
theorem Mode.eq_zero {w φ : ι → ℝ} {j : ℤ} {lam : ℝ} {u v : ι → ℝ → ℂ}
    (h : Mode w φ j lam u v) {c s : ℝ → ℝ} (hb : Basis (j ^ 2 - lam) c s) (hs : 0 < s (π / 2))
    (hne : ‖force w φ j‖ ^ 2 ≠ (c (π / 2) * ∑ a, w a) ^ 2) (a : ι) (y : ℝ) : u a y = 0 := by
  obtain ⟨A, hA⟩ := h.left
  obtain ⟨B, hB⟩ := h.right
  set c₁ : ℂ := ((c (π / 2) : ℝ) : ℂ) with hc₁
  set s₁ : ℂ := ((s (π / 2) : ℝ) : ℂ) with hs₁d
  set κ : ℂ := ((j ^ 2 - lam : ℝ) : ℂ)
  set W : ℂ := ((∑ a, w a : ℝ) : ℂ) with hW
  set S := force w φ j with hS
  have hs₁ : s₁ ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have rep := fun a => hb.repr (h.deriv a) (h.deriv₂ a) (π / 2)
  have det : c₁ * c₁ - κ * (s₁ * s₁) = 1 := by
    have hd : ∀ y, HasDerivAt (fun y => (c y : ℂ) * c y - κ * (s y * s y)) 0 y := fun y =>
      ((((hb.dc y).ofReal_comp).mul ((hb.dc y).ofReal_comp)).sub
        ((((hb.ds y).ofReal_comp).mul ((hb.ds y).ofReal_comp)).const_mul κ)).congr_deriv
        (by simp only [κ]; push_cast; ring)
    have := is_const_of_deriv_eq_zero (fun y => (hd y).differentiableAt)
      (fun y => (hd y).deriv) (π / 2) 0
    simpa [hb.c0, hb.s0] using this
  -- the averages over the sheets
  have e1 : B * S = A * c₁ * W := by
    have : ∑ a, (w a : ℂ) * u a (π / 2) = ∑ a, (w a : ℂ) * (A * c₁ + v a 0 * s₁) :=
      sum_congr rfl fun a _ => by rw [(rep a).1, hA a]
    simp only [hB] at this
    calc B * S = ∑ a, (w a : ℂ) * (B * Complex.exp (j * φ a * I)) := by
          rw [hS, force, mul_sum]; exact sum_congr rfl fun a _ => by ring
      _ = ∑ a, (w a : ℂ) * (A * c₁ + v a 0 * s₁) := this
      _ = A * c₁ * W + (∑ a, (w a : ℂ) * v a 0) * s₁ := by
          rw [hW, ofReal_sum, mul_sum, sum_mul, ← sum_add_distrib]
          exact sum_congr rfl fun a _ => by ring
      _ = _ := by rw [h.kirchhoff_left]; ring
  have e2 : A * starRingEnd ℂ S = B * c₁ * W := by
    have back : ∀ a, A = B * Complex.exp (j * φ a * I) * c₁ - v a (π / 2) * s₁ := fun a => by
      have r1 := (rep a).1
      have r2 := (rep a).2
      rw [hA a] at r1 r2
      rw [← hB a]
      linear_combination -A * det - c₁ * r1 + s₁ * r2
    calc A * starRingEnd ℂ S = ∑ a, (w a : ℂ) * Complex.exp (-(j * φ a * I)) * A := by
          rw [← conj_force, mul_comm, sum_mul]
      _ = ∑ a, ((w a : ℂ) * (B * c₁)
            - (w a : ℂ) * Complex.exp (-(j * φ a * I)) * v a (π / 2) * s₁) :=
          sum_congr rfl fun a _ => by
            have he : Complex.exp (-(j * φ a * I)) * Complex.exp (j * φ a * I) = 1 := by
              rw [← Complex.exp_add]; simp
            nth_rewrite 1 [back a]
            linear_combination (w a : ℂ) * B * c₁ * he
      _ = B * c₁ * W := by
          rw [sum_sub_distrib, ← sum_mul, ← sum_mul, h.kirchhoff_right, hW, ofReal_sum]; ring
  have hSS : S * starRingEnd ℂ S = ((‖S‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_conj, normSq_eq_norm_sq]
  have hne' : ((‖S‖ ^ 2 : ℝ) : ℂ) - (c₁ * W) ^ 2 ≠ 0 := by
    rw [sub_ne_zero]; intro h0; apply hne; rw [hc₁, hW] at h0; exact_mod_cast h0
  have hA0 : A = 0 := by
    refine (mul_eq_zero.1 (?_ : A * (((‖S‖ ^ 2 : ℝ) : ℂ) - (c₁ * W) ^ 2) = 0)).resolve_right hne'
    rw [← hSS]; linear_combination S * e2 + c₁ * W * e1
  have hB0 : B = 0 := by
    refine (mul_eq_zero.1 (?_ : B * (((‖S‖ ^ 2 : ℝ) : ℂ) - (c₁ * W) ^ 2) = 0)).resolve_right hne'
    rw [← hSS]; linear_combination starRingEnd ℂ S * e1 + c₁ * W * e2
  have hv : v a 0 = 0 := by
    have r1 := (rep a).1
    rw [hA a, hB a, hA0, hB0] at r1
    simpa [hs₁, hs.ne'] using r1.symm
  rw [(hb.repr (h.deriv a) (h.deriv₂ a) y).1, hA a, hA0, hv]
  simp

theorem lamOne_bounds {w φ : ι → ℝ} (hw : ∀ a, 0 < w a) :
    1 ≤ lamOne w φ ∧ lamOne w φ ≤ 2 := by
  have hW : 0 ≤ ∑ a, w a := sum_nonneg fun a _ => (hw a).le
  have h0 := arccos_nonneg (‖force w φ 1‖ / ∑ a, w a)
  have h1 : arccos (‖force w φ 1‖ / ∑ a, w a) ≤ π / 2 := arccos_le_pi_div_two.2 (by positivity)
  have h2 : 2 / π * arccos (‖force w φ 1‖ / ∑ a, w a) ≤ 1 := by
    calc _ ≤ 2 / π * (π / 2) := by gcongr
      _ = 1 := by field_simp
  have h3 : 0 ≤ 2 / π * arccos (‖force w φ 1‖ / ∑ a, w a) := by positivity
  rw [lamOne]
  exact ⟨by linarith [sq_nonneg (2 / π * arccos (‖force w φ 1‖ / ∑ a, w a))],
    by nlinarith⟩

/-- Lower bound for every positive eigenvalue. -/
theorem lamOne_le [Nonempty ι] {w φ : ι → ℝ} (hw : ∀ a, 0 < w a) {lam : ℝ} (hlam : 0 < lam)
    (h : IsEigenvalue w φ lam) : lamOne w φ ≤ lam := by
  obtain ⟨j, u, v, hm, a, y, hne⟩ := h
  by_contra! hlt
  have h2 := (lamOne_bounds (φ := φ) hw).2
  have hW : 0 < ∑ a, w a := sum_pos (fun a _ => hw a) univ_nonempty
  have hj2 : (0 : ℝ) ≤ (j : ℝ) ^ 2 := sq_nonneg _
  obtain ⟨c, s, hb, hs, hc0, hc2, hc1⟩ := exists_basis (κ := (j : ℝ) ^ 2 - lam) (by linarith)
  refine hne (hm.eq_zero hb hs (fun heq => ?_) a y)
  have hF := norm_force_le (φ := φ) hw j
  have key : ∀ ρ : ℝ, 0 ≤ ρ → ‖force w φ j‖ ≤ ρ * ∑ a, w a → ρ < c (π / 2) → False :=
    fun ρ hρ h1 h2 => by
      have h3 := mul_lt_mul_of_pos_right h2 hW
      have := pow_lt_pow_left₀ (h1.trans_lt h3) (norm_nonneg _) two_ne_zero
      linarith
  rcases (by omega : j = 0 ∨ (j = 1 ∨ j = -1) ∨ (2 ≤ j ∨ j ≤ -2)) with rfl | hj | hj
  · have h1 : ‖force w φ 0‖ = ∑ a, w a := by
      have : force w φ 0 = ((∑ a, w a : ℝ) : ℂ) := by simp [force]
      rw [this, Complex.norm_real, Real.norm_of_nonneg hW.le]
    have h3 := hc0 (by simpa using hlam)
    rw [h1, mul_pow] at heq
    nlinarith [pow_pos hW 2]
  · have hSj : ‖force w φ j‖ = ‖force w φ 1‖ := by
      rcases hj with rfl | rfl
      · rfl
      · exact norm_force_neg_one w φ
    have hj1 : (j : ℝ) ^ 2 = 1 := by rcases hj with rfl | rfl <;> norm_num
    have hρ : ‖force w φ 1‖ / ∑ a, w a ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hW).2 (norm_force_le hw 1)⟩
    refine key _ hρ.1 (by rw [hSj, div_mul_cancel₀ _ hW.ne']) (hc1 _ hρ ?_)
    rw [lamOne] at hlt
    rw [hj1]
    linarith
  · have hj4 : (4 : ℝ) ≤ (j : ℝ) ^ 2 := by
      rcases hj with hj | hj
      · have : (2 : ℝ) ≤ j := by exact_mod_cast hj
        nlinarith
      · have : (j : ℝ) ≤ -2 := by exact_mod_cast hj
        nlinarith
    exact key 1 zero_le_one (by rwa [one_mul]) (hc2 (by linarith))

/-- The value is attained, in the sector `j = 1`. -/
theorem isEigenvalue_lamOne [Nonempty ι] {w φ : ι → ℝ} (hw : ∀ a, 0 < w a) :
    IsEigenvalue w φ (lamOne w φ) := by
  have hπ := pi_pos
  have hW : 0 < ∑ a, w a := sum_pos (fun a _ => hw a) univ_nonempty
  set S := force w φ 1 with hS
  set ρ := ‖S‖ / ∑ a, w a with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ 1 := (div_le_one hW).2 (norm_force_le hw 1)
  set μ := 2 / π * arccos ρ with hμ
  have hlam : ((1 : ℤ) : ℝ) ^ 2 - lamOne w φ = -μ ^ 2 := by rw [lamOne]; push_cast; ring
  have hμ0 : 0 ≤ μ := mul_nonneg (by positivity) (arccos_nonneg ρ)
  have hμ1 : μ * (π / 2) = arccos ρ := by rw [hμ]; field_simp
  obtain ⟨c, s, hb, hc, hs⟩ : ∃ c s, Basis (-μ ^ 2) c s ∧ c (π / 2) = ρ ∧ s (π / 2) ≠ 0 := by
    rcases hμ0.eq_or_lt with h | h
    · refine ⟨_, _, by simpa [← h] using basis_one, ?_, by positivity⟩
      rw [← h, zero_mul] at hμ1
      exact (hρ1.antisymm (arccos_eq_zero.1 hμ1.symm)).symm
    · refine ⟨_, _, basis_cos h, ?_, (div_pos (sin_pos_of_pos_of_lt_pi (by positivity) ?_) h).ne'⟩
      · rw [hμ1, cos_arccos (by linarith) hρ1]
      · rw [hμ1]
        exact (arccos_le_pi_div_two.2 hρ0).trans_lt (by linarith)
  have hs' : (s (π / 2) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs
  obtain ⟨A, hA0, hA1, hA2⟩ : ∃ A : ℂ, A ≠ 0 ∧ S = A * ‖S‖ ∧ A * starRingEnd ℂ S = ‖S‖ := by
    by_cases h : S = 0
    · exact ⟨1, one_ne_zero, by simp [h], by simp [h]⟩
    · have hn : (‖S‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 h)
      refine ⟨S / ‖S‖, div_ne_zero h hn, by field_simp, ?_⟩
      rw [div_mul_eq_mul_div, mul_conj, normSq_eq_norm_sq, div_eq_iff hn]
      push_cast; ring
  have hρW : (ρ : ℂ) * ((∑ a, w a : ℝ) : ℂ) = ‖S‖ := by
    rw [← ofReal_mul, hρ, div_mul_cancel₀ _ hW.ne']
  set g : ι → ℂ := fun a => (Complex.exp (((1 : ℤ) : ℂ) * φ a * I) - A * ρ) / s (π / 2) with hg
  have hSum : ∑ a, (w a : ℂ) * Complex.exp (((1 : ℤ) : ℂ) * φ a * I) = S := rfl
  have det : (ρ : ℂ) * ρ + μ ^ 2 * (s (π / 2) * s (π / 2)) = 1 := by
    have hd : ∀ y, HasDerivAt (fun y => c y * c y + μ ^ 2 * (s y * s y)) 0 y := fun y =>
      (((hb.dc y).mul (hb.dc y)).add (((hb.ds y).mul (hb.ds y)).const_mul (μ ^ 2))).congr_deriv
        (by ring)
    have := is_const_of_deriv_eq_zero (fun y => (hd y).differentiableAt)
      (fun y => (hd y).deriv) (π / 2) 0
    simp only [hb.c0, hb.s0, hc] at this
    have h' : ρ * ρ + μ ^ 2 * (s (π / 2) * s (π / 2)) = 1 := by linarith
    exact_mod_cast h'
  refine ⟨1, fun a y => A * c y + g a * s y,
    fun a y => A * ((-μ ^ 2 * s y : ℝ) : ℂ) + g a * c y, ⟨fun a y => ?_, fun a y => ?_,
      ⟨A, fun a => by simp [hb.c0, hb.s0]⟩, ⟨1, fun a => ?_⟩, ?_, ?_⟩,
    Classical.arbitrary ι, 0, by simpa [hb.c0, hb.s0] using hA0⟩
  · exact ((hb.dc y).ofReal_comp.const_mul A).add ((hb.ds y).ofReal_comp.const_mul (g a))
  · rw [hlam]
    exact ((((hb.ds y).const_mul (-μ ^ 2)).ofReal_comp.const_mul A).add
      ((hb.dc y).ofReal_comp.const_mul (g a))).congr_deriv (by push_cast; ring)
  · simp only [hc, hg]; field_simp; ring
  · have : ∑ a, (w a : ℂ) * (A * ((-μ ^ 2 * s 0 : ℝ) : ℂ) + g a * c 0)
        = (∑ a, (w a : ℂ) * Complex.exp (((1 : ℤ) : ℂ) * φ a * I)
            - A * ρ * ((∑ a, w a : ℝ) : ℂ)) / s (π / 2) := by
      rw [ofReal_sum, mul_sum, ← sum_sub_distrib, Finset.sum_div]
      refine sum_congr rfl fun a _ => ?_
      simp only [hb.c0, hb.s0, hg]; push_cast; ring
    rw [this, hSum, mul_assoc, hρW, ← hA1, sub_self, zero_div]
  · have : ∑ a, (w a : ℂ) * Complex.exp (-(((1 : ℤ) : ℂ) * φ a * I)) *
          (A * ((-μ ^ 2 * s (π / 2) : ℝ) : ℂ) + g a * c (π / 2))
        = (ρ * ((∑ a, w a : ℝ) : ℂ) - A * ∑ a, w a * Complex.exp (-(((1 : ℤ) : ℂ) * φ a * I)))
            / s (π / 2) := by
      rw [ofReal_sum, mul_sum, mul_sum, ← sum_sub_distrib, Finset.sum_div]
      refine sum_congr rfl fun a _ => ?_
      have he : Complex.exp (-(((1 : ℤ) : ℂ) * φ a * I)) *
          Complex.exp (((1 : ℤ) : ℂ) * φ a * I) = 1 := by
        rw [← Complex.exp_add]; simp
      simp only [hc, hg]
      generalize Complex.exp (-(((1 : ℤ) : ℂ) * φ a * I)) = p at he ⊢
      generalize Complex.exp (((1 : ℤ) : ℂ) * φ a * I) = q at he ⊢
      rw [eq_div_iff hs']
      field_simp
      push_cast
      linear_combination (w a : ℂ) * ρ * he - (w a : ℂ) * p * A * det
    rw [this, conj_force, ← hS, hA2, hρW, sub_self, zero_div]

/-- **First eigenvalue of a pencil of half-tori.** -/
theorem isLeast_pencil [Nonempty ι] {w φ : ι → ℝ} (hw : ∀ a, 0 < w a) :
    IsLeast {lam | 0 < lam ∧ IsEigenvalue w φ lam} (lamOne w φ) :=
  ⟨⟨by linarith [(lamOne_bounds (φ := φ) hw).1], isEigenvalue_lamOne hw⟩,
    fun _ h => lamOne_le hw h.1 h.2⟩

/-- **Yau's value `2` is attained iff the forces along the circles balance.** -/
theorem pencil_eq_two_iff [Nonempty ι] {w φ : ι → ℝ} (hw : ∀ a, 0 < w a) :
    lamOne w φ = 2 ↔ ∑ a, w a * Complex.exp (φ a * I) = 0 := by
  have hW : 0 < ∑ a, w a := sum_pos (fun a _ => hw a) univ_nonempty
  have hS : ∑ a, w a * Complex.exp (φ a * I) = force w φ 1 := by simp [force]
  rw [hS]
  constructor
  · intro h
    have h0 : 0 ≤ 2 / π * arccos (‖force w φ 1‖ / ∑ a, w a) :=
      mul_nonneg (by positivity) (arccos_nonneg _)
    have h1 : 2 / π * arccos (‖force w φ 1‖ / ∑ a, w a) = 1 := by
      rw [lamOne] at h; nlinarith
    have h2 : arccos (‖force w φ 1‖ / ∑ a, w a) = π / 2 := by
      field_simp at h1; linarith
    simpa [hW.ne'] using arccos_eq_pi_div_two.1 h2
  · intro h
    rw [lamOne, h]
    simp
    norm_num

/-- No pencil has a first eigenvalue below the Choi-Wang value `n / 2 = 1`, or above `2`. -/
theorem one_le_pencil {w φ : ι → ℝ} (hw : ∀ a, 0 < w a) : 1 ≤ lamOne w φ ∧ lamOne w φ ≤ 2 :=
  lamOne_bounds hw

/-- The `k` Clifford tori through both circles at equal angles, `k ≥ 1`: the forces balance. -/
theorem lamOne_clifford (k : ℕ) (hk : 0 < k) :
    lamOne (fun _ : Fin (2 * k) => 1) (fun a => π * a / k) = 2 := by
  have : Nonempty (Fin (2 * k)) := ⟨⟨0, by lia⟩⟩
  refine (pencil_eq_two_iff fun _ => one_pos).2 ?_
  have hz := Complex.isPrimitiveRoot_exp (2 * k) (by lia)
  have := hz.geom_sum_eq_zero (by lia)
  rw [← Fin.sum_univ_eq_sum_range
    (fun i => Complex.exp (2 * π * I / ((2 * k : ℕ) : ℂ)) ^ i)] at this
  rw [← this]
  refine sum_congr rfl fun a _ => ?_
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [← Complex.exp_nat_mul, ofReal_one, one_mul]
  congr 1
  push_cast
  field_simp

end YauFirstEigenvalue.Pencil
