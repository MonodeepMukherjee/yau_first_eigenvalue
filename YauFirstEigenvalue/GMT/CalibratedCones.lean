/-
Copyright (c) 2026 Monodeep Mukherjee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import YauFirstEigenvalue.Inequalities.FraserSchoenCone
public import YauFirstEigenvalue.Inequalities.JacobiIndexCount
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

/-!
# Calibrated cones: Harvey–Lawson comass and Lawlor–Simons radial stability

**Associative calibration.** For a cross product `×` on a real inner product space
(`⟨u × v, u⟩ = ⟨u × v, v⟩ = 0`, `|u × v|² = |u|²|v|² - ⟨u, v⟩²`; e.g. `Im 𝕆 = ℝ⁷`) set
`φ₃(u, v, w) = ⟨u × v, w⟩`. On orthonormal `u, v` and unit `w`, `|φ₃| ≤ 1`
(`assoc_comass_le_one`), with equality iff `w = ±(u × v)` (`assoc_comass_eq_one_iff`): the
calibrated 3-planes are the associative ones, the tangent planes of cones over
pseudoholomorphic curves `Σ² ⊂ S⁶`.

**Radial stability.** For a cone `C(Σ)` over `Σⁿ ⊂ Sⁿ⁺¹` and a separated variation `f(r) φ(ω)`
with `∫_Σ |∇φ|² - |A|²φ² = μ ∫_Σ φ²` (`μ` the Jacobi eigenvalue of `-Δ_Σ - |A|²`), the second
variation is `R(f) + μ W(f)` with `R = ∫ rⁿ f'²`, `W = ∫ rⁿ⁻² f²`. Proved:

* `hardy`: truncated Hardy, `∫ₐ¹ rⁿ f'² ≥ ((n-1)/2)² ∫ₐ¹ rⁿ⁻² f²` for `0 < a ≤ 1`, `f(1) = 0`
  (FTC on `rⁿ⁻¹ f²`; the boundary term at `a` has the good sign).
* `radialQ_nonneg`: `μ ≥ -(n-1)²/4 ⇒` the radial form is nonnegative (sufficiency).
* `jacobi_lower_of_stable`: stability `⇒ μ ≥ -(n-1)²/4`, i.e. `μ + n ≥ n - (n-1)²/4`.
  **Hypothesis:** optimality of the Hardy constant (`HardySharp`); it is not proved here.
* `simons_unstable`: Simons' bound `μ ≤ -n` (non-totally-geodesic `Σ`) contradicts stability
  iff `n ≤ 5` (`n_lt_hardy_iff`), i.e. cones in `ℝⁿ⁺²` with `n + 2 ≤ 7`. At `n = 6` (Simons
  cone in `ℝ⁸`) the gap closes, so the threshold is `n ≤ 5` in this indexing, not `n ≤ 6`.
* `morseIndex_eq_zero_of_nonneg`: a nonnegative form has Morse index `0` (`JacobiIndexCount`).

Currents, the calibration argument for mass-minimality, and regularity are **not** formalized.
-/

@[expose] public section

namespace YauFirstEigenvalue.GMT.Calibrated

open MeasureTheory intervalIntegral

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-! ### Associative 3-form -/

/-- A (two-fold vector) cross product on a real inner product space. -/
structure CrossProduct (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- The cross product. -/
  cross : E → E → E
  inner_left : ∀ u v, ⟪cross u v, u⟫ = 0
  inner_right : ∀ u v, ⟪cross u v, v⟫ = 0
  norm_sq : ∀ u v, ‖cross u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The associative 3-form `φ₃(u, v, w) = ⟨u × v, w⟩`. -/
def phi3 (X : CrossProduct E) (u v w : E) : ℝ := ⟪X.cross u v, w⟫

/-- `u × v` is a unit vector for orthonormal `u, v`. -/
theorem norm_cross_eq_one (X : CrossProduct E) {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫ = 0) : ‖X.cross u v‖ = 1 := by
  have h := X.norm_sq u v
  rw [hu, hv, huv] at h
  norm_num at h
  rcases h with h | h
  · exact h
  · linarith [norm_nonneg (X.cross u v)]

/-- `φ₃` vanishes when `w` lies in the plane of `u, v`. -/
theorem phi3_self (X : CrossProduct E) (u v : E) : phi3 X u v u = 0 ∧ phi3 X u v v = 0 :=
  ⟨X.inner_left u v, X.inner_right u v⟩

/-- **Comass bound.** `|φ₃(u, v, w)| ≤ 1` for orthonormal `u, v` and unit `w`. -/
theorem assoc_comass_le_one (X : CrossProduct E) {u v w : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫ = 0) (hw : ‖w‖ = 1) : |phi3 X u v w| ≤ 1 := by
  have := abs_real_inner_le_norm (X.cross u v) w
  rwa [norm_cross_eq_one X hu hv huv, hw, one_mul] at this

/-- **Equality case.** `|φ₃(u, v, w)| = 1` iff `w = ±(u × v)`: the calibrated planes are
associative. -/
theorem assoc_comass_eq_one_iff (X : CrossProduct E) {u v w : E} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) (hw : ‖w‖ = 1) :
    |phi3 X u v w| = 1 ↔ w = X.cross u v ∨ w = -X.cross u v := by
  set a := X.cross u v
  have ha : ‖a‖ = 1 := norm_cross_eq_one X hu hv huv
  have haa : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  unfold phi3
  constructor
  · intro h
    rcases abs_eq (zero_le_one) |>.mp h with h | h
    · left
      have : ‖w - a‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hw, ha, real_inner_comm, h]; norm_num
      exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this))
    · right
      have : ‖w + a‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, hw, ha, real_inner_comm, h]; norm_num
      exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this))
  · rintro (h | h) <;> subst h
    · rw [haa, abs_one]
    · rw [inner_neg_right, haa, abs_neg, abs_one]

/-- A calibrated plane `w = ±(u × v)` is orthogonal to `u` and `v`. -/
theorem calibrated_orthogonal (X : CrossProduct E) (u v : E) (s : ℝ) :
    ⟪s • X.cross u v, u⟫ = 0 ∧ ⟪s • X.cross u v, v⟫ = 0 := by
  simp [real_inner_smul_left, X.inner_left, X.inner_right]

/-! ### Hardy inequality and radial stability -/

/-- Hardy constant `((n-1)/2)²`. -/
noncomputable def hardyConst (n : ℕ) : ℝ := (((n : ℝ) - 1) / 2) ^ 2

/-- Radial kinetic term `R(f) = ∫ₐ¹ rⁿ f'²`. -/
noncomputable def kinR (n : ℕ) (f' : ℝ → ℝ) (a : ℝ) : ℝ := ∫ r in a..1, r ^ n * f' r ^ 2

/-- Weighted mass `W(f) = ∫ₐ¹ rⁿ⁻² f²`. -/
noncomputable def massW (n : ℕ) (f : ℝ → ℝ) (a : ℝ) : ℝ := ∫ r in a..1, r ^ (n - 2) * f r ^ 2

/-- Second variation of `C(Σ)` on the mode `f(r) φ(ω)`, `φ` a Jacobi eigenfunction with
eigenvalue `μ` of `-Δ_Σ - |A|²`. -/
noncomputable def radialQ (n : ℕ) (μ : ℝ) (f f' : ℝ → ℝ) (a : ℝ) : ℝ :=
  kinR n f' a + μ * massW n f a

/-- Admissible radial profiles: `C¹`, supported in `[a, 1)` of the truncated cone. -/
def Admissible (f f' : ℝ → ℝ) (a : ℝ) : Prop :=
  (∀ r, HasDerivAt f (f' r) r) ∧ Continuous f' ∧ 0 < a ∧ a ≤ 1 ∧ f 1 = 0

/-- **Truncated Hardy inequality.** `∫ₐ¹ rⁿ f'² ≥ ((n-1)/2)² ∫ₐ¹ rⁿ⁻² f²`. -/
theorem hardy (n : ℕ) (hn : 2 ≤ n) {f f' : ℝ → ℝ} {a : ℝ} (h : Admissible f f' a) :
    hardyConst n * massW n f a ≤ kinR n f' a := by
  obtain ⟨hf, hc, ha, ha1, h1⟩ := h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun r => (hf r).continuousAt
  simp only [hardyConst, kinR, massW, Nat.add_sub_cancel]
  set c : ℝ := ((((m + 2 : ℕ) : ℝ)) - 1) / 2 with hcdef
  have hc0 : 0 ≤ c := by rw [hcdef]; push_cast; linarith [m.cast_nonneg (α := ℝ)]
  -- `g = rᵐ⁺¹ f²`, `g' = (m+1) rᵐ f² + 2 rᵐ⁺¹ f f'`
  set g : ℝ → ℝ := fun r => r ^ (m + 1) * f r ^ 2
  set g' : ℝ → ℝ := fun r => ((m : ℝ) + 1) * r ^ m * f r ^ 2 + r ^ (m + 1) * (2 * f r * f' r)
  have hg : ∀ r, HasDerivAt g (g' r) r := fun r => by
    have := ((hasDerivAt_pow (m + 1) r).mul ((hf r).pow 2))
    convert this using 1
    simp only [g', Nat.add_sub_cancel, Pi.pow_apply]; push_cast; ring
  have hg'c : Continuous g' := by fun_prop
  have hFTC : ∫ r in a..1, g' r = g 1 - g a :=
    integral_eq_sub_of_hasDerivAt (fun r _ => hg r) (hg'c.intervalIntegrable _ _)
  set L : ℝ → ℝ := fun r => r ^ (m + 2) * f' r ^ 2 - c ^ 2 * (r ^ m * f r ^ 2)
  have hLc : Continuous L := by fun_prop
  have hpt : ∀ r ∈ Set.Icc a 1, 0 ≤ L r + c * g' r := fun r hr => by
    have hr : 0 < r := ha.trans_le hr.1
    have : L r + c * g' r = r ^ m * (r * f' r + c * f r) ^ 2 := by
      simp only [L, g', hcdef]; push_cast; ring
    rw [this]; positivity
  have hnn : 0 ≤ ∫ r in a..1, (L r + c * g' r) := integral_nonneg ha1 hpt
  rw [integral_add (hLc.intervalIntegrable _ _) ((hg'c.const_mul c).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, hFTC] at hnn
  have hLi : ∫ r in a..1, L r =
      (∫ r in a..1, r ^ (m + 2) * f' r ^ 2) - c ^ 2 * ∫ r in a..1, r ^ m * f r ^ 2 := by
    simp only [L]
    have h1 : Continuous fun r : ℝ => r ^ (m + 2) * f' r ^ 2 := by fun_prop
    have h2 : Continuous fun r : ℝ => c ^ 2 * (r ^ m * f r ^ 2) := by fun_prop
    rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
  have hga : 0 ≤ g a := by positivity
  have hg1 : g 1 = 0 := by simp [g, h1]
  rw [hLi, hg1] at hnn
  nlinarith [mul_nonneg hc0 hga]

/-- **Sufficiency.** `μ ≥ -(n-1)²/4` makes the radial second variation nonnegative. -/
theorem radialQ_nonneg (n : ℕ) (hn : 2 ≤ n) {μ : ℝ} (hμ : -hardyConst n ≤ μ) {f f' : ℝ → ℝ}
    {a : ℝ} (h : Admissible f f' a) : 0 ≤ radialQ n μ f f' a := by
  have hW : 0 ≤ massW n f a :=
    integral_nonneg h.2.2.2.1 fun r hr => by
      have : 0 ≤ r := h.2.2.1.le.trans hr.1
      positivity
  have := hardy n hn h
  unfold radialQ
  nlinarith

/-- Optimality of the Hardy constant on `[a, 1]`-supported profiles (a **hypothesis**). -/
def HardySharp (n : ℕ) : Prop :=
  ∀ δ > 0, ∃ f f' a, Admissible f f' a ∧ 0 < massW n f a ∧
    kinR n f' a < (hardyConst n + δ) * massW n f a

/-- Radial stability of the mode `μ`. -/
def RadiallyStable (n : ℕ) (μ : ℝ) : Prop :=
  ∀ f f' a, Admissible f f' a → 0 ≤ radialQ n μ f f' a

/-- **Necessity.** Stability with a sharp Hardy constant forces `μ ≥ -(n-1)²/4`. -/
theorem jacobi_lower_of_stable (n : ℕ) {μ : ℝ} (hsharp : HardySharp n)
    (hst : RadiallyStable n μ) : -hardyConst n ≤ μ := by
  refine le_of_forall_pos_lt_add fun δ hδ => ?_
  obtain ⟨f, f', a, hA, hW, hR⟩ := hsharp δ hδ
  have hQ := hst f f' a hA
  unfold radialQ at hQ
  have : 0 < (hardyConst n + δ + μ) * massW n f a := by nlinarith
  have := (pos_iff_pos_of_mul_pos this).2 hW
  linarith

/-- **Stability ⇔ Jacobi bound** (given sharpness), in the shifted form `μ + n ≥ n - (n-1)²/4`. -/
theorem stable_iff (n : ℕ) (hn : 2 ≤ n) (μ : ℝ) (hsharp : HardySharp n) :
    RadiallyStable n μ ↔ (n : ℝ) - hardyConst n ≤ μ + n :=
  ⟨fun h => by linarith [jacobi_lower_of_stable n hsharp h],
    fun h f f' a hA => radialQ_nonneg n hn (by linarith) hA⟩

/-- Constant modes: if `|A|² ≡ κ > (n-1)²/4`, the constant mode (`μ = -κ`) is unstable. -/
theorem constant_mode_unstable (n : ℕ) {κ : ℝ} (hsharp : HardySharp n)
    (hκ : hardyConst n < κ) : ¬ RadiallyStable n (-κ) := fun h => by
  linarith [jacobi_lower_of_stable n hsharp h]

/-- `n < ((n-1)/2)² ⇔ n ≥ 6`; equivalently `(n-1)²/4 < n ⇔ n ≤ 5`. -/
theorem n_lt_hardy_iff (n : ℕ) (hn : 1 ≤ n) : hardyConst n < n ↔ n ≤ 5 := by
  unfold hardyConst
  constructor
  · intro h
    by_contra hc
    have : (6 : ℝ) ≤ n := by exact_mod_cast (by omega : 6 ≤ n)
    nlinarith
  · intro h
    interval_cases n <;> norm_num

/-- **Simons gap.** Simons' bound `μ ≤ -n` for non-totally-geodesic minimal `Σⁿ ⊂ Sⁿ⁺¹`
(hypothesis) is incompatible with radial stability when `n ≤ 5`: no non-flat area-minimizing
hypercones in `ℝⁿ⁺²`, `n + 2 ≤ 7`. -/
theorem simons_unstable (n : ℕ) (hn : 1 ≤ n) (hn5 : n ≤ 5) {μ : ℝ} (hsharp : HardySharp n)
    (hsimons : μ ≤ -n) : ¬ RadiallyStable n μ := fun h => by
  have := jacobi_lower_of_stable n hsharp h
  have := (n_lt_hardy_iff n hn).2 hn5
  linarith

/-- Stability is compatible with Simons' bound once `n ≥ 6` (`n = 6`: the Simons cone). -/
theorem hardy_ge_n_of_six_le (n : ℕ) (hn : 6 ≤ n) : (n : ℝ) ≤ hardyConst n := by
  by_contra h
  have := (n_lt_hardy_iff n (by omega)).1 (not_le.1 h)
  omega

/-- **Index link.** A nonnegative second variation has Morse index `0`. -/
theorem morseIndex_eq_zero_of_nonneg {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : LinearMap.BilinForm ℝ V) (hQ : ∀ x, 0 ≤ Q x x) : JacobiIndex.morseIndex Q = 0 := by
  unfold JacobiIndex.morseIndex
  refine le_antisymm (iSup₂_le fun W hW => ?_) bot_le
  have : W = ⊥ := (Submodule.eq_bot_iff W).2 fun w hw => by
    by_contra h0
    exact absurd (hQ w) (not_le.2 (hW w hw h0))
  subst this
  simp

/-- **Calibrated cone + Fraser–Schoen.** With `σ₁(C(Σ)) = steklovOf n λ₁` and the extremal
condition `σ₁ = 1`, `λ₁ = n`; sharp Hardy plus stability give the Jacobi bound. -/
theorem calibrated_cone_lambda1 (n : ℕ) (lam1 sigma1 μ : ℝ) (hpos : 0 < lam1)
    (hsep : sigma1 = FraserSchoen.steklovOf n lam1) (hext : sigma1 = 1)
    (hsharp : HardySharp n) (hst : RadiallyStable n μ) :
    lam1 = n ∧ -hardyConst n ≤ μ :=
  ⟨(FraserSchoen.fraser_schoen_yau_iff_steklov_one n lam1 sigma1 hpos hsep).2 hext,
    jacobi_lower_of_stable n hsharp hst⟩

end YauFirstEigenvalue.GMT.Calibrated
