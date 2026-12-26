module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Rat.Cast.Order
public import YauFirstEigenvalue.Inequalities.OrbitRayleigh

/-!
# From numerics to a theorem: lower bounds with the discretization error in Lean

A finite-element computation gives upper bounds for eigenvalues. A lower bound needs control of the
part of a function that the mesh does not see. This module proves such a bound for
`-(V a')' = lam V a` on `[0, L]`, from finitely many rational numbers.

* `increment_le`, `element_bound`: on a mesh interval of length `h` with `lo ≤ V ≤ hi`, the distance
  of `a` to its linear interpolant is controlled by the part of the energy that the nodal values do
  not account for, with the constant `hi h² / (4 lo)`.
* `edge_nonneg`, `discrete_bound`: a Riccati sequence certifies the discrete inequality.
* `mass_le_energy`: `∫ V (a - a(xⱼ))² ≤ (1/lam + eps) ∫ V a'²`, where `lam` is the discrete bound
  and   `eps` the discretization error.
* `Certificate`: the data, all rational; `Certificate.Valid` is decidable and is checked by the
  kernel. `Certificate.evenGap` and `isLeast_rayleigh_of_certificate` turn it into `λ₁ = n` for
  every closed profile curve whose length and orbit volume `V` lie within the stated bounds.

Producing the bounds on `V` is not part of Lean: `scripts/rayleigh_certificate.py` encloses a curve
with interval arithmetic and writes the file `ProfileCertificates`.
-/

@[expose] public section

open Set MeasureTheory

namespace YauFirstEigenvalue.RayleighCertificate

variable {V a da : ℝ → ℝ} {L : ℝ}

/-! ### One mesh interval -/

/-- `lo (a y - a x)² / (y - x) ≤ ∫ V a'²` over `[x, y]`. -/
theorem increment_le {x y lo : ℝ} (hxy : x < y) (hlo : 0 ≤ lo) (hV : ∀ s ∈ Icc x y, lo ≤ V s)
    (hc : ContinuousOn a (Icc x y)) (hd : ∀ s ∈ Ioo x y, HasDerivAt a (da s) s)
    (hE : IntervalIntegrable (fun s => V s * da s ^ 2) volume x y) :
    lo * (a y - a x) ^ 2 / (y - x) ≤ ∫ s in x..y, V s * da s ^ 2 := by
  have hyx : 0 < y - x := sub_pos.2 hxy
  set c := (a y - a x) / (y - x) with hcdef
  have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hxy.le
    (g := fun s => lo * (2 * c * a s - c ^ 2 * s)) (g' := fun s => lo * (2 * c * da s - c ^ 2 * 1))
    (φ := fun s => V s * da s ^ 2)
    (continuousOn_const.mul ((continuousOn_const.mul hc).sub (continuousOn_const.mul
      continuousOn_id)))
    (fun s hs => ((((hd s hs).const_mul (2 * c)).sub
      ((hasDerivAt_id s).const_mul (c ^ 2))).const_mul lo).hasDerivWithinAt)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hxy.le).1 hE)
    (fun s hs => by
      have h1 := hV s (Ioo_subset_Icc_self hs)
      nlinarith [mul_nonneg hlo (sq_nonneg (da s - c)),
        mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (da s))])
  have e : lo * (a y - a x) ^ 2 / (y - x)
      = lo * (2 * c * a y - c ^ 2 * y) - lo * (2 * c * a x - c ^ 2 * x) := by
    rw [hcdef]; field_simp; ring
  rw [e]
  exact h

/-- The energy sees the distance `p` of `a s` to the linear interpolant of the end values. -/
theorem interpolation_le {x y lo s : ℝ} (hlo : 0 ≤ lo) (hV : ∀ s ∈ Icc x y, lo ≤ V s)
    (hc : ContinuousOn a (Icc x y)) (hd : ∀ s ∈ Ioo x y, HasDerivAt a (da s) s)
    (hE : IntervalIntegrable (fun s => V s * da s ^ 2) volume x y) (hs : s ∈ Ioo x y) :
    4 * lo / (y - x) * (a s - ((y - s) * a x + (s - x) * a y) / (y - x)) ^ 2
      ≤ (∫ s in x..y, V s * da s ^ 2) - lo / (y - x) * (a y - a x) ^ 2 := by
  have h1 : 0 < s - x := sub_pos.2 hs.1
  have h2 : 0 < y - s := sub_pos.2 hs.2
  have h3 : 0 < y - x := by linarith
  have hxy : x ≤ y := by linarith
  have i1 : IntervalIntegrable (fun s => V s * da s ^ 2) volume x s := hE.mono_set (by
    rw [uIcc_of_le hs.1.le, uIcc_of_le hxy]; exact Icc_subset_Icc_right hs.2.le)
  have i2 : IntervalIntegrable (fun s => V s * da s ^ 2) volume s y := hE.mono_set (by
    rw [uIcc_of_le hs.2.le, uIcc_of_le hxy]; exact Icc_subset_Icc_left hs.1.le)
  have e1 := increment_le hs.1 hlo (fun t ht => hV t ⟨ht.1, ht.2.trans hs.2.le⟩)
    (hc.mono (Icc_subset_Icc_right hs.2.le)) (fun t ht => hd t ⟨ht.1, ht.2.trans hs.2⟩) i1
  have e2 := increment_le hs.2 hlo (fun t ht => hV t ⟨hs.1.le.trans ht.1, ht.2⟩)
    (hc.mono (Icc_subset_Icc_left hs.1.le)) (fun t ht => hd t ⟨hs.1.trans ht.1, ht.2⟩) i2
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  set p := a s - ((y - s) * a x + (s - x) * a y) / (y - x) with hp
  have e3 : lo * (a s - a x) ^ 2 / (s - x) + lo * (a y - a s) ^ 2 / (y - s)
      = lo / (y - x) * (a y - a x) ^ 2 + lo * p ^ 2 * ((y - x) / ((s - x) * (y - s))) := by
    rw [hp]; field_simp; ring
  have e4 : 4 / (y - x) ≤ (y - x) / ((s - x) * (y - s)) := by
    rw [div_le_div_iff₀ h3 (mul_pos h1 h2)]
    nlinarith [sq_nonneg ((s - x) - (y - s))]
  have e5 := mul_le_mul_of_nonneg_left e4 (mul_nonneg hlo (sq_nonneg p))
  have e6 : 4 * lo / (y - x) * p ^ 2 = lo * p ^ 2 * (4 / (y - x)) := by ring
  rw [e6]
  linarith

/-- **Error bound on one mesh interval.** `q` bounds `hi (y - x) / 2`, `κ` is at most
`lo / (y - x)`, and `eps` bounds `hi (y - x)² / (4 lo)`. -/
theorem element_bound {x y lo hi q κ eps t c : ℝ} (hxy : x < y) (hlo : 0 < lo)
    (hV : ∀ s ∈ Icc x y, lo ≤ V s ∧ V s ≤ hi) (hVc : ContinuousOn V (Icc x y))
    (hc : ContinuousOn a (Icc x y)) (hd : ∀ s ∈ Ioo x y, HasDerivAt a (da s) s)
    (hE : IntervalIntegrable (fun s => V s * da s ^ 2) volume x y) (hq : hi * (y - x) / 2 ≤ q)
    (hκ : κ ≤ lo / (y - x)) (heps : hi * (y - x) ^ 2 / (4 * lo) ≤ eps) (ht : 0 < t) :
    ∫ s in x..y, V s * (a s - c) ^ 2 ≤ (1 + t) * (q * ((a x - c) ^ 2 + (a y - c) ^ 2))
      + (1 + 1 / t) * (eps * ((∫ s in x..y, V s * da s ^ 2) - κ * (a y - a x) ^ 2)) := by
  have h3 : 0 < y - x := sub_pos.2 hxy
  have hhi : 0 < hi := hlo.trans_le ((hV x (left_mem_Icc.2 hxy.le)).1.trans
    (hV x (left_mem_Icc.2 hxy.le)).2)
  set E := ∫ s in x..y, V s * da s ^ 2
  set D := E - lo / (y - x) * (a y - a x) ^ 2 with hD
  have hD0 : 0 ≤ D := by
    have := increment_le hxy hlo.le (fun s hs => (hV s hs).1) hc hd hE
    rw [hD, div_mul_eq_mul_div]; exact sub_nonneg.2 this
  set X := (a x - c) ^ 2
  set Y := (a y - c) ^ 2
  set K := (1 + 1 / t) * ((y - x) / (4 * lo) * D) with hK
  -- pointwise bound by an affine function
  have hpt : ∀ s ∈ Ioo x y, V s * (a s - c) ^ 2
      ≤ hi * ((1 + t) * (((y - s) * X + (s - x) * Y) / (y - x)) + K) := by
    intro s hs
    obtain ⟨v1, v2⟩ := hV s (Ioo_subset_Icc_self hs)
    have h1 : 0 < s - x := sub_pos.2 hs.1
    have h2 : 0 < y - s := sub_pos.2 hs.2
    have hp := interpolation_le hlo.le (fun s hs => (hV s hs).1) hc hd hE hs
    set I := ((y - s) * a x + (s - x) * a y) / (y - x) with hI
    have b1 : (a s - I) ^ 2 ≤ (y - x) / (4 * lo) * D := by
      have : (a s - I) ^ 2 = (y - x) / (4 * lo) * (4 * lo / (y - x) * (a s - I) ^ 2) := by
        field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_left hp (by positivity)
    have b2 : (I - c) ^ 2 ≤ ((y - s) * X + (s - x) * Y) / (y - x) := by
      have : ((y - s) * X + (s - x) * Y) / (y - x) - (I - c) ^ 2
          = (y - s) * (s - x) * (a x - a y) ^ 2 / (y - x) ^ 2 := by
        rw [hI]; simp only [X, Y]; field_simp; ring
      have h0 : 0 ≤ (y - s) * (s - x) * (a x - a y) ^ 2 / (y - x) ^ 2 := by positivity
      linarith
    have b3 : (a s - c) ^ 2 ≤ (1 + t) * (I - c) ^ 2 + (1 + 1 / t) * (a s - I) ^ 2 := by
      have : (1 + t) * (I - c) ^ 2 + (1 + 1 / t) * (a s - I) ^ 2 - (a s - c) ^ 2
          = (t * (I - c) - (a s - I)) ^ 2 / t := by field_simp; ring
      have h0 : 0 ≤ (t * (I - c) - (a s - I)) ^ 2 / t := by positivity
      linarith
    have b4 : (a s - c) ^ 2 ≤ (1 + t) * (((y - s) * X + (s - x) * Y) / (y - x)) + K := by
      have c1 := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ 1 + t)
      have c2 := mul_le_mul_of_nonneg_left b1 (by positivity : 0 ≤ 1 + 1 / t)
      linarith
    exact (mul_le_mul_of_nonneg_right v2 (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left b4 hhi.le)
  -- integrate
  set G : ℝ → ℝ := fun s => hi * ((1 + t) * ((-(y - s) ^ 2 / 2 * X + (s - x) ^ 2 / 2 * Y) / (y - x))
    + K * s) with hG
  have hGd : ∀ s, HasDerivAt G
      (hi * ((1 + t) * (((y - s) * X + (s - x) * Y) / (y - x)) + K)) s := by
    intro s
    have d1 := (((hasDerivAt_id s).const_sub y).pow 2).neg.div_const 2 |>.mul_const X
    have d2 := (((hasDerivAt_id s).sub_const x).pow 2).div_const 2 |>.mul_const Y
    refine ((((d1.add d2).div_const (y - x)).const_mul (1 + t)).add
      ((hasDerivAt_id s).const_mul K)).const_mul hi |>.congr_deriv ?_
    simp
  have hint := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (g := G) hxy.le
    (fun s _ => (hGd s).continuousAt.continuousWithinAt) (fun s _ => (hGd s).hasDerivWithinAt)
    ((hVc.mul ((hc.sub continuousOn_const).pow 2)).integrableOn_Icc) hpt
  refine hint.trans ?_
  have e1 : G y - G x = (1 + t) * (hi * (y - x) / 2 * (X + Y))
      + (1 + 1 / t) * (hi * (y - x) ^ 2 / (4 * lo) * D) := by
    simp only [hG, hK]; field_simp; ring
  rw [e1]
  have hX : 0 ≤ X + Y := by positivity
  have f1 := mul_le_mul_of_nonneg_right hq hX
  have f2 : hi * (y - x) ^ 2 / (4 * lo) * D ≤ eps * (E - κ * (a y - a x) ^ 2) := by
    have : D ≤ E - κ * (a y - a x) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hκ (sq_nonneg (a y - a x))
      rw [hD]; linarith
    exact mul_le_mul heps this hD0 ((by positivity : (0 : ℝ) ≤ hi * (y - x) ^ 2 / (4 * lo)).trans
      heps)
  exact add_le_add (mul_le_mul_of_nonneg_left f1 (by positivity))
    (mul_le_mul_of_nonneg_left f2 (by positivity))

/-! ### The discrete inequality -/

/-- One edge: the `2 × 2` form is nonnegative up to a telescoping term. -/
theorem edge_nonneg {κ r α β X Y : ℝ} (hP : 0 < κ - r - β)
    (hPQ : κ ^ 2 ≤ (κ - r - β) * (κ - r + α)) :
    β * Y ^ 2 - α * X ^ 2 ≤ κ * (Y - X) ^ 2 - r * (X ^ 2 + Y ^ 2) := by
  have h1 : 0 ≤ (κ - r - β) *
      (κ * (Y - X) ^ 2 - r * (X ^ 2 + Y ^ 2) - (β * Y ^ 2 - α * X ^ 2)) := by
    have : (κ - r - β) * (κ * (Y - X) ^ 2 - r * (X ^ 2 + Y ^ 2) - (β * Y ^ 2 - α * X ^ 2))
        = ((κ - r - β) * Y - κ * X) ^ 2 + ((κ - r - β) * (κ - r + α) - κ ^ 2) * X ^ 2 := by ring
    rw [this]
    have := mul_nonneg (sub_nonneg.2 hPQ) (sq_nonneg X)
    positivity
  linarith [nonneg_of_mul_nonneg_right h1 hP]

/-- **Discrete lower bound.** `W` vanishes at the node `j`; `A` certifies the edges before `j` and
`B` the edges after it. -/
theorem discrete_bound {N j : ℕ} (hj : j ≤ N) {κ r A B W : ℕ → ℝ} (hW : W j = 0) (hA : A 0 = 0)
    (hB : B N = 0)
    (left : ∀ i < j, 0 < κ i - r i - A (i + 1) ∧
      κ i ^ 2 ≤ (κ i - r i - A (i + 1)) * (κ i - r i + A i))
    (right : ∀ i < N, j ≤ i → 0 < κ i - r i - B (i + 1) ∧
      κ i ^ 2 ≤ (κ i - r i - B (i + 1)) * (κ i - r i + B i)) :
    ∑ i ∈ Finset.range N, r i * (W i ^ 2 + W (i + 1) ^ 2)
      ≤ ∑ i ∈ Finset.range N, κ i * (W (i + 1) - W i) ^ 2 := by
  have key : ∀ (F : ℕ → ℝ) (p q : ℕ), p ≤ q →
      (∀ i, p ≤ i → i < q → 0 < κ i - r i - F (i + 1) ∧
        κ i ^ 2 ≤ (κ i - r i - F (i + 1)) * (κ i - r i + F i)) →
      F q * W q ^ 2 - F p * W p ^ 2
        ≤ ∑ i ∈ Finset.Ico p q,
          (κ i * (W (i + 1) - W i) ^ 2 - r i * (W i ^ 2 + W (i + 1) ^ 2)) := by
    intro F p q hpq h
    rw [← Finset.sum_Ico_sub (fun i => F i * W i ^ 2) hpq]
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hi
    obtain ⟨h3, h4⟩ := h i h1 h2
    exact edge_nonneg h3 h4
  have k1 := key A 0 j (Nat.zero_le _) fun i _ hi => left i hi
  have k2 := key B j N hj fun i h1 h2 => right i h2 h1
  rw [hW, hA] at k1
  rw [hW, hB] at k2
  have := Finset.sum_Ico_consecutive
    (fun i => κ i * (W (i + 1) - W i) ^ 2 - r i * (W i ^ 2 + W (i + 1) ^ 2)) (Nat.zero_le j) hj
  rw [← Finset.range_eq_Ico, ← Finset.range_eq_Ico, Finset.sum_sub_distrib] at this
  rw [← Finset.range_eq_Ico] at k1
  simp only [Finset.sum_sub_distrib] at this k1 k2
  linarith

/-! ### The whole interval -/

/-- **Lower bound with explicit discretization error.** On the uniform mesh of `N` intervals,
`∫ V (a - a(xⱼ))² ≤ (1/lam + eps) ∫ V a'²`. -/
theorem mass_le_energy {N j : ℕ} {h : ℝ} (hh : 0 < h) (hj : j ≤ N) {lo hi κ r A B : ℕ → ℝ}
    {lam eps : ℝ} (hlam : 0 < lam) (hepspos : 0 < eps) (hlo : ∀ i < N, 0 < lo i)
    (hV : ∀ i < N, ∀ s ∈ Icc (i * h) ((i + 1 : ℕ) * h), lo i ≤ V s ∧ V s ≤ hi i)
    (hVc : ContinuousOn V (Icc 0 (N * h))) (hc : ContinuousOn a (Icc 0 (N * h)))
    (hd : ∀ s ∈ Ioo 0 (N * h), HasDerivAt a (da s) s)
    (hE : IntervalIntegrable (fun s => V s * da s ^ 2) volume 0 (N * h))
    (hr : ∀ i < N, lam * (hi i * h / 2) ≤ r i) (hκ : ∀ i < N, κ i ≤ lo i / h)
    (heps : ∀ i < N, hi i * h ^ 2 / (4 * lo i) ≤ eps) (hA : A 0 = 0) (hB : B N = 0)
    (left : ∀ i < j, 0 < κ i - r i - A (i + 1) ∧
      κ i ^ 2 ≤ (κ i - r i - A (i + 1)) * (κ i - r i + A i))
    (right : ∀ i < N, j ≤ i → 0 < κ i - r i - B (i + 1) ∧
      κ i ^ 2 ≤ (κ i - r i - B (i + 1)) * (κ i - r i + B i)) :
    ∫ s in (0 : ℝ)..(N * h), V s * (a s - a (j * h)) ^ 2
      ≤ (1 / lam + eps) * ∫ s in (0 : ℝ)..(N * h), V s * da s ^ 2 := by
  set x : ℕ → ℝ := fun i => i * h with hx
  have hx1 : ∀ i, x (i + 1) - x i = h := fun i => by simp only [hx]; push_cast; ring
  have hxlt : ∀ i, x i < x (i + 1) := fun i => by linarith [hx1 i]
  have hx0 : ∀ i, 0 ≤ x i := fun i => by simp only [hx]; positivity
  have hxN : ∀ i < N, x (i + 1) ≤ N * h := fun i hi => by
    simp only [hx]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hh.le
  have hsub : ∀ i < N, Icc (x i) (x (i + 1)) ⊆ Icc 0 (N * h) := fun i hi =>
    Icc_subset_Icc (hx0 i) (hxN i hi)
  have hNh : (0 : ℝ) ≤ N * h := by positivity
  have hEi : ∀ i < N, IntervalIntegrable (fun s => V s * da s ^ 2) volume (x i) (x (i + 1)) :=
    fun i hi => hE.mono_set (by
      rw [uIcc_of_le (hxlt i).le, uIcc_of_le hNh]; exact hsub i hi)
  have hMi : ∀ i < N, IntervalIntegrable (fun s => V s * (a s - a (j * h)) ^ 2) volume (x i)
      (x (i + 1)) := fun i hi => ContinuousOn.intervalIntegrable_of_Icc (hxlt i).le
    ((hVc.mul ((hc.sub continuousOn_const).pow 2)).mono (hsub i hi))
  have x0 : x 0 = 0 := by simp [hx]
  have s1 := intervalIntegral.sum_integral_adjacent_intervals (a := x) (n := N) hMi
  have s2 := intervalIntegral.sum_integral_adjacent_intervals (a := x) (n := N) hEi
  rw [x0] at s1 s2
  change (∑ i ∈ Finset.range N, _) = ∫ s in (0 : ℝ)..(N * h), _ at s1 s2
  rw [← s1, ← s2]
  set c := a (j * h) with hcdef
  set t := eps * lam with htdef
  have ht : 0 < t := mul_pos hepspos hlam
  have hel : ∀ i ∈ Finset.range N, ∫ s in (x i)..(x (i + 1)), V s * (a s - c) ^ 2
      ≤ (1 / lam + eps) * (r i * ((a (x i) - c) ^ 2 + (a (x (i + 1)) - c) ^ 2)
        - κ i * (a (x (i + 1)) - a (x i)) ^ 2 + ∫ s in (x i)..(x (i + 1)), V s * da s ^ 2) := by
    intro i hi
    have hi := Finset.mem_range.1 hi
    have hd' : ∀ s ∈ Ioo (x i) (x (i + 1)), HasDerivAt a (da s) s := fun s hs =>
      hd s ⟨(hx0 i).trans_lt hs.1, hs.2.trans_le (hxN i hi)⟩
    have := element_bound (c := c) (q := r i / lam) (κ := κ i) (eps := eps) (hxlt i) (hlo i hi)
      (hV i hi) (hVc.mono (hsub i hi)) (hc.mono (hsub i hi)) hd' (hEi i hi)
      (by rw [hx1, le_div_iff₀ hlam]; linarith [hr i hi]) (by rw [hx1]; exact hκ i hi)
      (by rw [hx1]; exact heps i hi) ht
    refine this.trans (le_of_eq ?_)
    rw [htdef]
    field_simp
    ring
  refine (Finset.sum_le_sum hel).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hdis := discrete_bound hj (W := fun i => a (x i) - c) (κ := κ) (r := r) (A := A) (B := B)
    (by simp [hx, hcdef]) hA hB left right
  simp only [sub_sub_sub_cancel_right] at hdis
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-! ### Rational certificates -/

/-- Rational data for the bound: a mesh of `N` intervals of length at most `h`, bounds `lo ≤ V ≤ hi`
on each, a node `j`, a discrete bound `lam`, the discretization error `eps`, and the Riccati
sequences `A` and `B`. Lists are read with `getD`, with default value `0`. -/
structure Certificate where
  /-- number of mesh intervals -/
  N : ℕ
  /-- the node at which test functions are normalized -/
  j : ℕ
  /-- upper bound for the mesh width -/
  h : ℚ
  /-- the discrete bound -/
  lam : ℚ
  /-- the discretization error -/
  eps : ℚ
  /-- lower bounds for `V` -/
  lo : List ℚ
  /-- upper bounds for `V` -/
  hi : List ℚ
  /-- Riccati sequence before `j` -/
  A : List ℚ
  /-- Riccati sequence after `j` -/
  B : List ℚ

namespace Certificate

variable (K : Certificate)

/-- The conditions on one mesh interval, with the Riccati sequence `F`. -/
def EdgeOK (F : List ℚ) (i : ℕ) : Prop :=
  let κ := K.lo.getD i 0 / K.h
  let r := K.lam * (K.hi.getD i 0 * K.h / 2)
  0 < κ - r - F.getD (i + 1) 0 ∧ κ ^ 2 ≤ (κ - r - F.getD (i + 1) 0) * (κ - r + F.getD i 0)

instance (F : List ℚ) (i : ℕ) : Decidable (K.EdgeOK F i) := by unfold EdgeOK; infer_instance

/-- The certificate proves the bound `n`. This is a finite check on rational numbers. -/
def Valid (n : ℕ) : Prop :=
  0 < K.N ∧ K.j ≤ K.N ∧ 0 < K.h ∧ 0 < K.lam ∧ 0 < K.eps ∧ n * (1 / K.lam + K.eps) ≤ 1 ∧
    K.A.getD 0 0 = 0 ∧ K.B.getD K.N 0 = 0 ∧
    (∀ i < K.N, 0 < K.lo.getD i 0 ∧ 0 < K.hi.getD i 0 ∧
      K.hi.getD i 0 * K.h ^ 2 ≤ K.eps * (4 * K.lo.getD i 0)) ∧
    (∀ i < K.j, K.EdgeOK K.A i) ∧ ∀ i < K.N, K.j ≤ i → K.EdgeOK K.B i

instance (n : ℕ) : Decidable (K.Valid n) := by unfold Valid; infer_instance

/-- `V` on `[0, L]` lies within the bounds of the certificate. -/
def Encloses (V : ℝ → ℝ) (L : ℝ) : Prop :=
  L ≤ K.N * K.h ∧ ∀ i < K.N, ∀ s ∈ Icc (i * (L / K.N)) ((i + 1 : ℕ) * (L / K.N)),
    (K.lo.getD i 0 : ℝ) ≤ V s ∧ V s ≤ (K.hi.getD i 0 : ℝ)

variable {K}

/-- **Soundness.** A valid certificate that encloses `V` proves the spectral gap
`n ∫ V a² ≤ ∫ V a'²` for every `a` of mean zero. -/
theorem gap {n : ℕ} (hK : K.Valid n) (hL : 0 < L) (hV : K.Encloses V L)
    (hVc : ContinuousOn V (Icc 0 L)) (hc : ContinuousOn a (Icc 0 L))
    (hd : ∀ s ∈ Ioo 0 L, HasDerivAt a (da s) s)
    (hE : IntervalIntegrable (fun s => V s * da s ^ 2) volume 0 L)
    (hmean : ∫ s in 0..L, V s * a s = 0) :
    n * ∫ s in 0..L, V s * a s ^ 2 ≤ ∫ s in 0..L, V s * da s ^ 2 := by
  obtain ⟨hN, hj, hh, hlam, heps, hn, hA, hB, hloc, hleft, hright⟩ := hK
  obtain ⟨hLN, hV⟩ := hV
  have hNr : (0 : ℝ) < K.N := by exact_mod_cast hN
  have hhr : (0 : ℝ) < K.h := by exact_mod_cast hh
  have hlamr : (0 : ℝ) < K.lam := by exact_mod_cast hlam
  have hepsr : (0 : ℝ) < K.eps := by exact_mod_cast heps
  set w := L / K.N with hw
  have hw0 : 0 < w := div_pos hL hNr
  have hNw : K.N * w = L := by rw [hw]; field_simp
  have hwh : w ≤ K.h := by rw [hw, div_le_iff₀ hNr]; linarith
  have hlo : ∀ i < K.N, (0 : ℝ) < K.lo.getD i 0 := fun i hi => by exact_mod_cast (hloc i hi).1
  have hhi : ∀ i < K.N, (0 : ℝ) < K.hi.getD i 0 := fun i hi => by exact_mod_cast (hloc i hi).2.1
  have edge : ∀ (F : List ℚ) (i : ℕ), K.EdgeOK F i →
      0 < (K.lo.getD i 0 : ℝ) / K.h - K.lam * (K.hi.getD i 0 * K.h / 2) - F.getD (i + 1) 0 ∧
      ((K.lo.getD i 0 : ℝ) / K.h) ^ 2 ≤
        ((K.lo.getD i 0 : ℝ) / K.h - K.lam * (K.hi.getD i 0 * K.h / 2) - F.getD (i + 1) 0)
        * ((K.lo.getD i 0 : ℝ) / K.h - K.lam * (K.hi.getD i 0 * K.h / 2) + F.getD i 0) := by
    rintro F i ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hM := mass_le_energy (V := V) (a := a) (da := da) (N := K.N) (j := K.j) (h := w) hw0 hj
    (lo := fun i => K.lo.getD i 0) (hi := fun i => K.hi.getD i 0)
    (κ := fun i => (K.lo.getD i 0 : ℝ) / K.h)
    (r := fun i => (K.lam : ℝ) * (K.hi.getD i 0 * K.h / 2))
    (A := fun i => K.A.getD i 0) (B := fun i => K.B.getD i 0) (lam := K.lam) (eps := K.eps)
    hlamr hepsr hlo hV (by rwa [hNw]) (by rwa [hNw]) (by rwa [hNw]) (by rwa [hNw])
    (fun i hi => by
      have := (hhi i hi).le
      gcongr)
    (fun i hi => div_le_div_of_nonneg_left (hlo i hi).le hw0 hwh)
    (fun i hi => by
      have h1 := hlo i hi
      have h2 := (hhi i hi).le
      rw [div_le_iff₀ (by positivity)]
      have h3 : (K.hi.getD i 0 : ℝ) * (K.h : ℝ) ^ 2 ≤ K.eps * (4 * K.lo.getD i 0) := by
        exact_mod_cast (hloc i hi).2.2
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw0.le hwh 2) h2).trans h3)
    (by simpa using congrArg (fun q : ℚ => (q : ℝ)) hA)
    (by simpa using congrArg (fun q : ℚ => (q : ℝ)) hB)
    (fun i hi => edge _ i (hleft i hi)) (fun i hi h => edge _ i (hright i hi h))
  rw [hNw] at hM
  set c := a (K.j * w)
  -- subtracting a constant only increases the mass
  have i0 : IntervalIntegrable V volume 0 L := ContinuousOn.intervalIntegrable_of_Icc hL.le hVc
  have i1 : IntervalIntegrable (fun s => V s * a s) volume 0 L :=
    ContinuousOn.intervalIntegrable_of_Icc hL.le (hVc.mul hc)
  have i2 : IntervalIntegrable (fun s => V s * a s ^ 2) volume 0 L :=
    ContinuousOn.intervalIntegrable_of_Icc hL.le (hVc.mul (hc.pow 2))
  have e : ∫ s in 0..L, V s * (a s - c) ^ 2
      = (∫ s in 0..L, V s * a s ^ 2) + c ^ 2 * ∫ s in 0..L, V s := by
    have : ∀ s, V s * (a s - c) ^ 2 = V s * a s ^ 2 - 2 * c * (V s * a s) + c ^ 2 * V s :=
      fun s => by ring
    simp only [this]
    rw [intervalIntegral.integral_add (i2.sub (i1.const_mul _)) (i0.const_mul _),
      intervalIntegral.integral_sub i2 (i1.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hmean]
    ring
  have hV0 : ∀ s ∈ Icc 0 L, 0 ≤ V s := by
    intro s hs
    obtain ⟨i, hi, hsi⟩ : ∃ i < K.N, s ∈ Icc (i * w) ((i + 1 : ℕ) * w) := by
      rcases eq_or_lt_of_le hs.2 with rfl | hs2
      · refine ⟨K.N - 1, by omega, ?_, ?_⟩
        · conv_rhs => rw [← hNw]
          gcongr; omega
        · rw [show K.N - 1 + 1 = K.N by omega, hNw]
      · refine ⟨⌊s / w⌋₊, ?_, ?_, ?_⟩
        · rw [Nat.floor_lt (div_nonneg hs.1 hw0.le), div_lt_iff₀ hw0, hNw]; exact hs2
        · rw [← le_div_iff₀ hw0]; exact Nat.floor_le (div_nonneg hs.1 hw0.le)
        · rw [← div_le_iff₀ hw0]; push_cast; exact (Nat.lt_floor_add_one _).le
    exact (hlo i hi).le.trans (hV i hi s hsi).1
  have p1 : 0 ≤ ∫ s in 0..L, V s := intervalIntegral.integral_nonneg hL.le hV0
  have p2 : 0 ≤ ∫ s in 0..L, V s * da s ^ 2 :=
    intervalIntegral.integral_nonneg hL.le fun s hs => mul_nonneg (hV0 s hs) (sq_nonneg _)
  have hn' : (n : ℝ) * (1 / K.lam + K.eps) ≤ 1 := by exact_mod_cast hn
  have p3 : ∫ s in 0..L, V s * a s ^ 2 ≤ (1 / K.lam + K.eps) * ∫ s in 0..L, V s * da s ^ 2 := by
    have := mul_nonneg (sq_nonneg c) p1
    linarith
  calc (n : ℝ) * ∫ s in 0..L, V s * a s ^ 2
      ≤ n * ((1 / K.lam + K.eps) * ∫ s in 0..L, V s * da s ^ 2) := by gcongr
    _ = (n * (1 / K.lam + K.eps)) * ∫ s in 0..L, V s * da s ^ 2 := by ring
    _ ≤ 1 * ∫ s in 0..L, V s * da s ^ 2 := by gcongr
    _ = _ := one_mul _

end Certificate

/-! ### Yau's equality from a certificate -/

open CohomogeneityOne CohomogeneityOne.MinimalProfile

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {m : Fin 3 → ℕ}

theorem Certificate.evenGap {K : Certificate} (C : MinimalProfile m L) (hK : K.Valid (dim m))
    (hV : K.Encloses C.V L) : C.EvenGap := fun _ _ hd hE hmean =>
  Certificate.gap hK C.L_pos hV C.V_cont (fun s hs => (hd s hs).continuousWithinAt)
    (fun s hs => (hd s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)) hE hmean

/-- **`λ₁ = n` from a certificate**, over all test functions of mean zero: for every closed profile
curve with a mirror symmetry whose length and orbit volume lie within the bounds. -/
theorem isLeast_rayleigh_of_certificate {K : Certificate} (C : MinimalProfile m L)
    (O : OrbitForm m H) {k : Fin 3} (hC : C.IsHalfCurve k) (hK : K.Valid (dim m))
    (hV : K.Encloses C.V L) :
    IsLeast {R : ℝ | ∃ u du v dv, C.IsTest O u du ∧ C.IsTest O v dv ∧ u 0 = v 0 ∧ u L = v L ∧
      C.mean O u + C.mean O v = 0 ∧ 0 < C.mass u + C.mass v ∧
      R = (C.energy O u du + C.energy O v dv) / (C.mass u + C.mass v)} (dim m) :=
  C.isLeast_rayleigh_of_evenGap O hC (Certificate.evenGap C hK hV)

end YauFirstEigenvalue.RayleighCertificate
