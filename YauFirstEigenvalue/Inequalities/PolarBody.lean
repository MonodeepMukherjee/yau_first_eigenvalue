module

public import YauFirstEigenvalue.Inequalities.PinchedProfile
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The convex geometry of a pinched profile

`Σⁿ ⊂ Sⁿ⁺¹` is minimal and invariant under `O(p+1) × O(q+1)`, `p, q ≥ 1`, and its profile curve is
an arc that crosses the equator once. Pinching (`PinchedProfile.lean`) has two consequences.

* **Two convex shadows** (`MinimalProfile.convex_shadows`): both radii are concave functions of the
  height. So the orthogonal projections of `Σ` to `ℝ^(p+1) × ℝ` and to `ℝ^(q+1) × ℝ` are convex
  hypersurfaces of revolution, and `Σ` is where the two convex cylinders over them meet `Sⁿ⁺¹`.
* **The polar body** (`MinimalProfile.exists_polar_body`): there is an explicit convex body whose
  area measure on `Σ` is `T_Σ dΣ` up to a constant. On a hypersurface `Σ` along which the normal
  derivative of the support function jumps by `w`, the area measure is the stress
  `w ∫₀¹ cof (t H₊ + (1 - t) H₋) dt`, where `H₊, H₋ ≥ 0` are the two Hessians on `TΣ`
  (`creaseStress`). The theorem gives the generating curves of the body, computes `H₊, H₋` and
  shows that the stress is `p! q! / n!` times the identity. Pinching is what makes `H₊, H₋ ≥ 0`.
  For this body the Alexandrov–Fenchel inequality reads `λ₁(Σ) ≥ n`.

Not formalized: area measures and the Alexandrov–Fenchel inequality. `λ₁(Σ) = n` itself is
`MinimalProfile.isLeast_dim_of_arc`, which is proved without them.
-/

@[expose] public section

open Set Filter Topology

namespace YauFirstEigenvalue.CohomogeneityOne

/-! ### Plane curves with monotone slope -/

/-- Cauchy's mean value theorem for a curve `(z, x)` with `z' ≠ 0`. -/
theorem exists_slope_eq {x z dx dz : ℝ → ℝ} {L r s : ℝ} (hr : r ∈ Icc 0 L) (hs : s ∈ Icc 0 L)
    (hrs : r < s) (hxc : ContinuousOn x (Icc 0 L)) (hzc : ContinuousOn z (Icc 0 L))
    (hx : ∀ s ∈ Ioo 0 L, HasDerivAt x (dx s) s) (hz : ∀ s ∈ Ioo 0 L, HasDerivAt z (dz s) s)
    (hne : ∀ s ∈ Ioo 0 L, dz s ≠ 0) (hzrs : z r ≠ z s) :
    ∃ c ∈ Ioo r s, (x s - x r) / (z s - z r) = dx c / dz c := by
  have hsub : Icc r s ⊆ Icc 0 L := Icc_subset_Icc hr.1 hs.2
  have hsub' : Ioo r s ⊆ Ioo 0 L := Ioo_subset_Ioo hr.1 hs.2
  obtain ⟨c, hc, h⟩ := exists_ratio_hasDerivAt_eq_ratio_slope x dx hrs (hxc.mono hsub)
    (fun t ht => hx t (hsub' ht)) z dz (hzc.mono hsub) (fun t ht => hz t (hsub' ht))
  refine ⟨c, hc, ?_⟩
  rw [div_eq_div_iff (sub_ne_zero.2 hzrs.symm) (hne c (hsub' hc))]
  linear_combination -h

/-- If `δ z' < 0` and `δ x'/z'` increases along a curve `(z, x)`, `δ = ±1`, then `x` is a concave
function of `z`. -/
theorem exists_concaveOn {x z dx dz : ℝ → ℝ} {L δ : ℝ} (hδ : δ ^ 2 = 1)
    (hxc : ContinuousOn x (Icc 0 L)) (hzc : ContinuousOn z (Icc 0 L))
    (hx : ∀ s ∈ Ioo 0 L, HasDerivAt x (dx s) s) (hz : ∀ s ∈ Ioo 0 L, HasDerivAt z (dz s) s)
    (hneg : ∀ s ∈ Ioo 0 L, δ * dz s < 0)
    (hmono : MonotoneOn (fun s => δ * (dx s / dz s)) (Ioo 0 L)) :
    ∃ f : ℝ → ℝ, ConcaveOn ℝ (z '' Icc 0 L) f ∧ ∀ s ∈ Icc 0 L, x s = f (z s) := by
  have hne : ∀ s ∈ Ioo 0 L, dz s ≠ 0 := fun s hs h => by simpa [h] using hneg s hs
  have hanti : StrictAntiOn (fun s => δ * z s) (Icc 0 L) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 L) (continuousOn_const.mul hzc) fun s hs => ?_
    rw [interior_Icc] at hs
    rw [((hz s hs).const_mul δ).deriv]
    exact hneg s hs
  have hinj : InjOn z (Icc 0 L) := fun r hr s hs h => hanti.injOn hr hs (by simp only [h])
  have hf : ∀ s ∈ Icc 0 L, x (Function.invFunOn z (Icc 0 L) (z s)) = x s := fun s hs => by
    rw [hinj.leftInvOn_invFunOn hs]
  have hconv : Convex ℝ (z '' Icc 0 L) := (isPreconnected_Icc.image z hzc).ordConnected.convex
  refine ⟨fun y => x (Function.invFunOn z (Icc 0 L) y), ?_, fun s hs => (hf s hs).symm⟩
  refine concaveOn_of_slope_anti_adjacent hconv fun {u v w} hu hw huv hvw => ?_
  have hv : v ∈ z '' Icc 0 L :=
    (isPreconnected_Icc.image z hzc).ordConnected.out hu hw ⟨huv.le, hvw.le⟩
  obtain ⟨r, hr, rfl⟩ := hu
  obtain ⟨s, hs, rfl⟩ := hv
  obtain ⟨t, ht, rfl⟩ := hw
  simp only [hf r hr, hf s hs, hf t ht]
  rcases mul_self_eq_one_iff.1 (by rwa [← sq] : δ * δ = 1) with rfl | rfl
  · simp only [one_mul] at hanti hmono
    have hts : t < s := (hanti.lt_iff_gt hs ht).1 hvw
    have hsr : s < r := (hanti.lt_iff_gt hr hs).1 huv
    obtain ⟨c, hc, e1⟩ := exists_slope_eq ht hs hts hxc hzc hx hz hne hvw.ne'
    obtain ⟨d, hd, e2⟩ := exists_slope_eq hs hr hsr hxc hzc hx hz hne huv.ne'
    rw [← neg_sub (x s), ← neg_sub (z s), neg_div_neg_eq, e1, ← neg_sub (x r), ← neg_sub (z r),
      neg_div_neg_eq, e2]
    exact hmono ⟨ht.1.trans_lt hc.1, hc.2.trans_le hs.2⟩ ⟨hs.1.trans_lt hd.1, hd.2.trans_le hr.2⟩
      (hc.2.trans hd.1).le
  · have hst : s < t := (hanti.lt_iff_gt ht hs).1 (by simpa using hvw)
    have hrs : r < s := (hanti.lt_iff_gt hs hr).1 (by simpa using huv)
    obtain ⟨c, hc, e1⟩ := exists_slope_eq hs ht hst hxc hzc hx hz hne hvw.ne
    obtain ⟨d, hd, e2⟩ := exists_slope_eq hr hs hrs hxc hzc hx hz hne huv.ne
    rw [e1, e2]
    have h := hmono ⟨hr.1.trans_lt hd.1, hd.2.trans_le hs.2⟩
      ⟨hs.1.trans_lt hc.1, hc.2.trans_le ht.2⟩ (hd.2.trans hc.1).le
    simp only [neg_mul, one_mul, neg_le_neg_iff] at h
    exact h

/-! ### The stress on a crease -/

/-- Euler's Beta integral for integers. -/
theorem integral_pow_mul_one_sub_pow (i j : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ i * (1 - t) ^ j = i.factorial * j.factorial / (i + j + 1).factorial := by
  induction j generalizing i with
  | zero =>
    simp only [pow_zero, mul_one, integral_pow, Nat.factorial_zero, Nat.cast_one, add_zero,
      Nat.factorial_succ]
    have := Nat.factorial_ne_zero i
    push_cast
    field_simp
    simp
  | succ j ih =>
    have hi : (i : ℝ) + 1 ≠ 0 := by positivity
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
      (u := fun t : ℝ => (1 - t) ^ (j + 1)) (u' := fun t => -((j + 1) * (1 - t) ^ j))
      (v := fun t : ℝ => t ^ (i + 1) / (i + 1)) (v' := fun t => t ^ i)
      (fun t _ => (((hasDerivAt_id t).const_sub 1).fun_pow (j + 1)).congr_deriv (by
        simp))
      (fun t _ => ((hasDerivAt_pow (i + 1) t).div_const _).congr_deriv (by
        push_cast
        field_simp))
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have e1 : ∫ t in (0 : ℝ)..1, t ^ i * (1 - t) ^ (j + 1)
        = ∫ t in (0 : ℝ)..1, (1 - t) ^ (j + 1) * t ^ i := by simp only [mul_comm]
    have e2 : ∫ t in (0 : ℝ)..1, -((j + 1) * (1 - t) ^ j) * (t ^ (i + 1) / (i + 1))
        = -((j + 1) / (i + 1)) * ∫ t in (0 : ℝ)..1, t ^ (i + 1) * (1 - t) ^ j := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      field_simp
    rw [e1, h, e2, ih (i + 1), show i + 1 + j + 1 = i + (j + 1) + 1 by ring, Nat.factorial_succ i,
      Nat.factorial_succ j]
    push_cast
    field_simp
    simp

/-- Diagonal entries of `w ∫₀¹ cof (t H₊ + (1 - t) H₋) dt` for diagonal `H₊, H₋`: the density of the
area measure of a convex body along a crease on which the normal derivative of the support function
jumps by `w`. -/
noncomputable def creaseStress {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ℝ) (Hp Hm : ι → ℝ)
    (i : ι) : ℝ :=
  w * ∫ t in (0 : ℝ)..1, ∏ j ∈ Finset.univ.erase i, (t * Hp j + (1 - t) * Hm j)

/-- Principal directions: the profile curve, `p` directions of the first sphere, `q` of the
second. -/
abbrev Direction (p q : ℕ) := Unit ⊕ (Fin p ⊕ Fin q)

/-- Principal curvatures `κ = q b - p a`, `a`, `-b`. -/
def principal (p q : ℕ) (a b : ℝ) : Direction p q → ℝ :=
  Sum.elim (fun _ => q * b - p * a) (Sum.elim (fun _ => a) fun _ => -b)

/-- Hessian of the support function on the side of the first axis. -/
noncomputable def upperHessian (p q : ℕ) (w a b : ℝ) : Direction p q → ℝ :=
  Sum.elim (fun _ => w * p * (a - (q * b - p * a)) / (p + q + 1))
    (Sum.elim (fun _ => 0) fun _ => w * b)

/-- Hessian of the support function on the side of the second axis. -/
noncomputable def lowerHessian (p q : ℕ) (w a b : ℝ) : Direction p q → ℝ :=
  Sum.elim (fun _ => w * q * (b + (q * b - p * a)) / (p + q + 1))
    (Sum.elim (fun _ => w * a) fun _ => 0)

variable {p q : ℕ} {w a b : ℝ}

/-- The two Hessians differ by `w` times the second fundamental form. -/
theorem lowerHessian_sub_upperHessian (i : Direction p q) :
    lowerHessian p q w a b i - upperHessian p q w a b i = w * principal p q a b i := by
  have hn : (p : ℝ) + q + 1 ≠ 0 := by positivity
  rcases i with _ | i | i <;> simp only [lowerHessian, upperHessian, principal, Sum.elim_inl,
    Sum.elim_inr]
  · field_simp
    ring
  · ring
  · ring

theorem upperHessian_nonneg (hw : 0 ≤ w) (hb : 0 ≤ b) (h : q * b - p * a ≤ a)
    (i : Direction p q) : 0 ≤ upperHessian p q w a b i := by
  have h' := sub_nonneg.2 h
  rcases i with _ | i | i <;> simp only [upperHessian, Sum.elim_inl, Sum.elim_inr] <;> positivity

theorem lowerHessian_nonneg (hw : 0 ≤ w) (ha : 0 ≤ a) (h : p * a - q * b ≤ b)
    (i : Direction p q) : 0 ≤ lowerHessian p q w a b i := by
  have h' : 0 ≤ b + (q * b - p * a) := by linarith
  rcases i with _ | i | i <;> simp only [lowerHessian, Sum.elim_inl, Sum.elim_inr] <;> positivity

/-- A convex combination of the two Hessians. -/
theorem combination_apply (t : ℝ) (j : Direction p q) :
    t * upperHessian p q w a b j + (1 - t) * lowerHessian p q w a b j =
      Sum.elim (fun _ => t * (w * p * (a - (q * b - p * a)) / (p + q + 1)) +
        (1 - t) * (w * q * (b + (q * b - p * a)) / (p + q + 1)))
        (Sum.elim (fun _ => (1 - t) * (w * a)) fun _ => t * (w * b)) j := by
  rcases j with _ | j | j <;> simp [lowerHessian, upperHessian]

theorem prod_erase_profile (x y z : ℝ) (u : Unit) :
    ∏ j ∈ Finset.univ.erase (Sum.inl u : Direction p q),
      Sum.elim (fun _ => x) (Sum.elim (fun _ => y) fun _ => z) j = y ^ p * z ^ q := by
  rw [← Finset.filter_ne', Finset.prod_filter, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp

theorem prod_erase_first (x y z : ℝ) (k : Fin p) :
    ∏ j ∈ Finset.univ.erase (Sum.inr (Sum.inl k) : Direction p q),
      Sum.elim (fun _ => x) (Sum.elim (fun _ => y) fun _ => z) j = x * (y ^ (p - 1) * z ^ q) := by
  rw [← Finset.filter_ne', Finset.prod_filter, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp [Finset.prod_ite, Finset.filter_ne']

theorem prod_erase_second (x y z : ℝ) (k : Fin q) :
    ∏ j ∈ Finset.univ.erase (Sum.inr (Sum.inr k) : Direction p q),
      Sum.elim (fun _ => x) (Sum.elim (fun _ => y) fun _ => z) j = x * (y ^ p * z ^ (q - 1)) := by
  rw [← Finset.filter_ne', Finset.prod_filter, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp [Finset.prod_ite, Finset.filter_ne']

/-- **The stress is a multiple of the identity.** With `wⁿ aᵖ b^q = 1`, `n = p + q + 1`, the crease
with Hessians `upperHessian`, `lowerHessian` has stress `p! q! / n!` in every direction. -/
theorem creaseStress_eq (hw : w ^ (p + q + 1) * a ^ p * b ^ q = 1) (i : Direction p q) :
    creaseStress w (upperHessian p q w a b) (lowerHessian p q w a b) i =
      p.factorial * q.factorial / (p + q + 1).factorial := by
  have hn : (p : ℝ) + q + 1 ≠ 0 := by positivity
  simp only [creaseStress, combination_apply]
  rcases i with u | k | k
  · have e : ∀ t : ℝ, ((1 - t) * (w * a)) ^ p * (t * (w * b)) ^ q
        = (w * a) ^ p * (w * b) ^ q * (t ^ q * (1 - t) ^ p) := fun t => by
      rw [mul_pow (1 - t), mul_pow t]
      ring
    simp only [prod_erase_profile, e, intervalIntegral.integral_const_mul,
      integral_pow_mul_one_sub_pow]
    rw [show q + p + 1 = p + q + 1 by ring]
    linear_combination ((p.factorial * q.factorial : ℝ) / (p + q + 1).factorial) * hw
  · obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := k.2; omega⟩
    set α := w * ((m + 1 : ℕ) : ℝ) * (a - (q * b - (m + 1 : ℕ) * a)) / ((m + 1 : ℕ) + q + 1)
    set β := w * q * (b + (q * b - (m + 1 : ℕ) * a)) / ((m + 1 : ℕ) + q + 1)
    have e : ∀ t : ℝ, (t * α + (1 - t) * β) * (((1 - t) * (w * a)) ^ (m + 1 - 1) *
        (t * (w * b)) ^ q) = (w * a) ^ m * (w * b) ^ q * α * (t ^ (q + 1) * (1 - t) ^ m) +
          (w * a) ^ m * (w * b) ^ q * β * (t ^ q * (1 - t) ^ (m + 1)) := fun t => by
      rw [Nat.add_sub_cancel, mul_pow (1 - t), mul_pow t]
      ring
    simp only [prod_erase_first, e]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_pow_mul_one_sub_pow,
      integral_pow_mul_one_sub_pow, show q + 1 + m + 1 = m + 1 + q + 1 by ring,
      show q + (m + 1) + 1 = m + 1 + q + 1 by ring, Nat.factorial_succ q, Nat.factorial_succ m]
    have key : (q + 1) * α + (m + 1) * β = w * (m + 1) * a := by
      simp only [α, β]
      push_cast at hn ⊢
      field_simp
      ring
    push_cast
    linear_combination ((m + 1) * m.factorial * q.factorial : ℝ) / (m + 1 + q + 1).factorial * hw
      + w * (w * a) ^ m * (w * b) ^ q * m.factorial * q.factorial /
        (m + 1 + q + 1).factorial * key
  · obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by have := k.2; omega⟩
    set α := w * p * (a - ((m + 1 : ℕ) * b - p * a)) / (p + (m + 1 : ℕ) + 1)
    set β := w * ((m + 1 : ℕ) : ℝ) * (b + ((m + 1 : ℕ) * b - p * a)) / (p + (m + 1 : ℕ) + 1)
    have e : ∀ t : ℝ, (t * α + (1 - t) * β) * (((1 - t) * (w * a)) ^ p *
        (t * (w * b)) ^ (m + 1 - 1)) = (w * a) ^ p * (w * b) ^ m * α * (t ^ (m + 1) * (1 - t) ^ p) +
          (w * a) ^ p * (w * b) ^ m * β * (t ^ m * (1 - t) ^ (p + 1)) := fun t => by
      rw [Nat.add_sub_cancel, mul_pow (1 - t), mul_pow t]
      ring
    simp only [prod_erase_second, e]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_pow_mul_one_sub_pow,
      integral_pow_mul_one_sub_pow, show m + 1 + p + 1 = p + (m + 1) + 1 by ring,
      show m + (p + 1) + 1 = p + (m + 1) + 1 by ring, Nat.factorial_succ p, Nat.factorial_succ m]
    have key : (m + 1) * α + (p + 1) * β = w * (m + 1) * b := by
      simp only [α, β]
      push_cast at hn ⊢
      field_simp
      ring
    push_cast
    linear_combination ((m + 1) * m.factorial * p.factorial : ℝ) / (p + (m + 1) + 1).factorial * hw
      + w * (w * a) ^ p * (w * b) ^ m * m.factorial * p.factorial /
        (p + (m + 1) + 1).factorial * key

namespace MinimalProfile

variable {L δ : ℝ} (C : MinimalProfile ![p, q, 0] L)

/-- The weight vanishes at a regular end. -/
theorem V_regularEnd (hp : p ≠ 0) (hq : q ≠ 0) {e : ℝ} (h : C.RegularEnd e) : C.V e = 0 := by
  rcases h.2 with ⟨h0, -, -⟩ | ⟨h1, -, -⟩
  · exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp [h0, hp])
  · exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simp [h1, hq])

/-- The curve descends all the way: `(V z')' = -n V z` and `V` vanishes at both ends. -/
theorem tangent_neg (hp : p ≠ 0) (hq : q ≠ 0) (h0 : C.RegularEnd 0) (hL : C.RegularEnd L) {c : ℝ}
    (hc : c ∈ Ioo 0 L) (hup : ∀ s ∈ Ioo 0 c, 0 < δ * C.γ 2 s)
    (hdown : ∀ s ∈ Ioo c L, 0 < -δ * C.γ 2 s) : ∀ s ∈ Ioo 0 L, δ * C.T 2 s < 0 := by
  have S := C.coord_solves 2
  set W : ℝ → ℝ := fun s => δ * (C.V s * C.T 2 s) with hW
  have hWc : ContinuousOn W (Icc 0 L) := continuousOn_const.mul (C.V_cont.mul (C.T_cont 2))
  have hdim : (0 : ℝ) < dim ![p, q, 0] := by
    have : 0 < dim ![p, q, 0] := by simp [dim]
    exact_mod_cast this
  have hWd : ∀ s ∈ Ioo 0 L, HasDerivAt W (-(dim ![p, q, 0] * C.V s * (δ * C.γ 2 s))) s :=
    fun s hs => ((S.eqn s hs).const_mul δ).congr_deriv (by simp; ring)
  have hW0 : W 0 = 0 := by simp [hW, C.V_regularEnd hp hq h0]
  have hWL : W L = 0 := by simp [hW, C.V_regularEnd hp hq hL]
  have hneg : ∀ s ∈ Ioo 0 L, W s < 0 := by
    intro s hs
    rcases le_or_gt s c with h | h
    · have hanti : StrictAntiOn W (Icc 0 c) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc 0 c)
          (hWc.mono (Icc_subset_Icc_right hc.2.le)) fun x hx => ?_
        rw [interior_Icc] at hx
        have hx' : x ∈ Ioo 0 L := ⟨hx.1, hx.2.trans hc.2⟩
        rw [(hWd x hx').deriv, neg_lt_zero]
        exact mul_pos (mul_pos hdim (C.V_pos x hx')) (hup x hx)
      simpa [hW0] using hanti (left_mem_Icc.2 hc.1.le) ⟨hs.1.le, h⟩ hs.1
    · have hmono : StrictMonoOn W (Icc c L) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc c L)
          (hWc.mono (Icc_subset_Icc_left hc.1.le)) fun x hx => ?_
        rw [interior_Icc] at hx
        have hx' : x ∈ Ioo 0 L := ⟨hc.1.trans hx.1, hx.2⟩
        rw [(hWd x hx').deriv, ← mul_neg, ← neg_mul]
        exact mul_pos (mul_pos hdim (C.V_pos x hx')) (hdown x hx)
      simpa [hWL] using hmono ⟨h.le, hs.2.le⟩ (right_mem_Icc.2 hc.2.le) hs.2
  intro s hs
  have h1 := hneg s hs
  have h2 := C.V_pos s hs
  by_contra! h
  have h3 : W s = C.V s * (δ * C.T 2 s) := by simp only [hW]; ring
  rw [h3] at h1
  exact absurd h1 (not_lt.2 (mul_nonneg h2.le h))

/-- Slope of the first shadow. -/
theorem slope_deriv_first (hq : q ≠ 0) {s : ℝ} (hs : s ∈ Ioo 0 L)
    (hT : C.T 2 s ≠ 0) : HasDerivAt (fun s => δ * (C.T 0 s / C.T 2 s))
      (C.γ 1 s * (C.orbitB δ s - (p * C.orbitA δ s - q * C.orbitB δ s)) / C.T 2 s ^ 2) s := by
  obtain ⟨_, h2, h3⟩ := C.rows hs
  have e1 := (C.pos 1 (by simpa using hq) s hs).ne'
  refine (((C.T_deriv' 0 hs).div (C.T_deriv' 2 hs) hT).const_mul δ).congr_deriv ?_
  have hk := C.sum_normal (δ := δ) s
  set k := ∑ j, ((![p, q, 0] j : ℕ) : ℝ) * C.normal j s / C.γ j s
  have hb : C.γ 1 s * C.orbitB δ s = δ * C.normal 1 s := by
    rw [orbitB]
    field_simp
  rw [← mul_div_assoc]
  congr 1
  simp only [normal, Matrix.cons_val] at hb ⊢
  linear_combination -hb + C.γ 1 s * hk + δ * k * C.γ 1 s * h2 - δ * k * C.T 1 s * h3

/-- Slope of the second shadow. -/
theorem slope_deriv_second (hp : p ≠ 0) {s : ℝ} (hs : s ∈ Ioo 0 L)
    (hT : C.T 2 s ≠ 0) : HasDerivAt (fun s => δ * (C.T 1 s / C.T 2 s))
      (C.γ 0 s * (C.orbitA δ s - (q * C.orbitB δ s - p * C.orbitA δ s)) / C.T 2 s ^ 2) s := by
  obtain ⟨_, h2, h3⟩ := C.rows hs
  have e0 := (C.pos 0 (by simpa using hp) s hs).ne'
  refine (((C.T_deriv' 1 hs).div (C.T_deriv' 2 hs) hT).const_mul δ).congr_deriv ?_
  have hk := C.sum_normal (δ := δ) s
  set k := ∑ j, ((![p, q, 0] j : ℕ) : ℝ) * C.normal j s / C.γ j s
  have ha : C.γ 0 s * C.orbitA δ s = -(δ * C.normal 0 s) := by
    rw [orbitA]
    field_simp
  rw [← mul_div_assoc]
  congr 1
  simp only [normal, Matrix.cons_val] at ha ⊢
  linear_combination -ha - C.γ 0 s * hk - δ * k * C.γ 0 s * h2 + δ * k * C.T 0 s * h3

/-- **Two convex shadows.** Along an embedded arc the radii of both factors are concave functions of
the height. So the projections of `Σ = {(x, y, z) : |x| = f z, |y| = g z}` to `(x, z)` and to
`(y, z)` are the boundaries of convex bodies of revolution. -/
theorem convex_shadows (hp : p ≠ 0) (hq : q ≠ 0) (h0 : C.RegularEnd 0) (hL : C.RegularEnd L)
    (hz : ChangesSignOnce L (C.γ 2)) :
    ∃ f g : ℝ → ℝ, ConcaveOn ℝ (C.γ 2 '' Icc 0 L) f ∧ ConcaveOn ℝ (C.γ 2 '' Icc 0 L) g ∧
      ∀ s ∈ Icc 0 L, C.γ 0 s = f (C.γ 2 s) ∧ C.γ 1 s = g (C.γ 2 s) := by
  obtain ⟨δ, c, hδ, hc, hup, hdown⟩ := C.exists_orientation hz
  have hpin := C.pinched_of_orientation hp hq h0 hL hδ hc hup hdown
  have hT := C.tangent_neg hp hq h0 hL hc hup hdown
  have hT' : ∀ s ∈ Ioo 0 L, C.T 2 s ≠ 0 := fun s hs h => by simpa [h] using hT s hs
  have hmono : ∀ {F F' : ℝ → ℝ}, (∀ s ∈ Ioo 0 L, HasDerivAt F (F' s) s) →
      (∀ s ∈ Ioo 0 L, 0 ≤ F' s) → MonotoneOn F (Ioo 0 L) := fun hF hF' =>
    monotoneOn_of_deriv_nonneg (convex_Ioo 0 L)
      (fun s hs => (hF s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hF s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [(hF s (interior_subset hs)).deriv]
        exact hF' s (interior_subset hs))
  obtain ⟨f, hf, hf'⟩ := exists_concaveOn hδ (C.γ_cont 0) (C.γ_cont 2) (C.γ_deriv 0) (C.γ_deriv 2)
    hT (hmono (fun s hs => C.slope_deriv_first hq hs (hT' s hs)) fun s hs =>
      div_nonneg (mul_nonneg (C.pos 1 (by simpa using hq) s hs).le
        (sub_nonneg.2 (hpin s hs).2.2.2)) (sq_nonneg _))
  obtain ⟨g, hg, hg'⟩ := exists_concaveOn hδ (C.γ_cont 1) (C.γ_cont 2) (C.γ_deriv 1) (C.γ_deriv 2)
    hT (hmono (fun s hs => C.slope_deriv_second hp hs (hT' s hs)) fun s hs =>
      div_nonneg (mul_nonneg (C.pos 0 (by simpa using hp) s hs).le
        (sub_nonneg.2 (hpin s hs).2.2.1)) (sq_nonneg _))
  exact ⟨f, g, hf, hg, fun s hs => ⟨hf' s hs, hg' s hs⟩⟩

/-- The jump `w = (aᵖ b^q)^(-1/n)` that normalizes the stress. -/
noncomputable def jump (δ s : ℝ) : ℝ :=
  Real.exp (-(p * Real.log (C.orbitA δ s) + q * Real.log (C.orbitB δ s)) / (p + q + 1))

theorem jump_pow {s : ℝ} (ha : 0 < C.orbitA δ s) (hb : 0 < C.orbitB δ s) :
    C.jump δ s ^ (p + q + 1) * C.orbitA δ s ^ p * C.orbitB δ s ^ q = 1 := by
  have hn : (p : ℝ) + q + 1 ≠ 0 := by positivity
  have e1 : C.orbitA δ s ^ p = Real.exp (p * Real.log (C.orbitA δ s)) := by
    rw [Real.exp_nat_mul, Real.exp_log ha]
  have e2 : C.orbitB δ s ^ q = Real.exp (q * Real.log (C.orbitB δ s)) := by
    rw [Real.exp_nat_mul, Real.exp_log hb]
  rw [jump, ← Real.exp_nat_mul, e1, e2, ← Real.exp_add, ← Real.exp_add, Real.exp_eq_one_iff]
  push_cast
  field_simp
  ring

theorem jump_deriv (hp : p ≠ 0) (hq : q ≠ 0) (hδ : δ ^ 2 = 1) {s : ℝ} (hs : s ∈ Ioo 0 L)
    (ha : 0 < C.orbitA δ s) (hb : 0 < C.orbitB δ s) : HasDerivAt (C.jump δ)
      (C.jump δ s * (p * (C.T 0 s / C.γ 0 s) *
          (C.orbitA δ s - (q * C.orbitB δ s - p * C.orbitA δ s)) / C.orbitA δ s +
        q * (C.T 1 s / C.γ 1 s) *
          (C.orbitB δ s - (p * C.orbitA δ s - q * C.orbitB δ s)) / C.orbitB δ s) /
        (p + q + 1)) s := by
  have H := C.curvatureSystem hp hq hδ
  have h := ((((H.a_deriv s hs).log ha.ne').const_mul (p : ℝ)).add
    (((H.b_deriv s hs).log hb.ne').const_mul (q : ℝ))).neg.div_const ((p : ℝ) + q + 1)
  refine h.exp.congr_deriv ?_
  have hn : (p : ℝ) + q + 1 ≠ 0 := by positivity
  have ha' := ha.ne'
  have hb' := hb.ne'
  simp only [jump, Pi.neg_apply, Pi.add_apply]
  field_simp
  ring

/-- **The polar body.** Along an embedded arc there are curves `P = (0, P₁, P₂)` and
`Q = (Q₁, 0, Q₂)`, in the coordinates of `γ`, with `P - Q = w ν`, `w > 0`, that move in the
directions `±(0, γ₂, -γ₁)` and `±(γ₂, 0, -γ₀)` without turning back (`μ, η ≥ 0`). So
`⟨P, γ⟩ = ⟨Q, γ⟩` is on `Σ` the support function of the convex hull of the hypersurfaces of
revolution swept out by `P` and `Q`, and `P` and `Q` are its gradients on the two sides.

Its Hessian on `TΣ` on the side of `P` is `⟨P', T⟩` along the curve, `0` along the first sphere and
`P₁/γ₁` along the second; similarly for `Q`. Both are nonnegative, and the stress they give is
`p! q! / n!` times the identity: the area measure of the body on `Σ` is a multiple of `T_Σ dΣ`. -/
theorem exists_polar_body (hp : p ≠ 0) (hq : q ≠ 0) (h0 : C.RegularEnd 0) (hL : C.RegularEnd L)
    (hz : ChangesSignOnce L (C.γ 2)) :
    ∃ (δ : ℝ) (w P₁ P₂ Q₁ Q₂ μ η : ℝ → ℝ), δ ^ 2 = 1 ∧ ∀ s ∈ Ioo 0 L,
      (0 < w s ∧ 0 ≤ μ s ∧ 0 ≤ η s) ∧
      (-Q₁ s = w s * (δ * C.normal 0 s) ∧ P₁ s = w s * (δ * C.normal 1 s) ∧
        P₂ s - Q₂ s = w s * (δ * C.normal 2 s)) ∧
      (HasDerivAt P₁ (δ * μ s * C.γ 2 s) s ∧ HasDerivAt P₂ (-(δ * μ s * C.γ 1 s)) s) ∧
      (HasDerivAt Q₁ (δ * η s * C.γ 2 s) s ∧ HasDerivAt Q₂ (-(δ * η s * C.γ 0 s)) s) ∧
      ∃ Hp Hm : Direction p q → ℝ,
        Hp = Sum.elim (fun _ => δ * μ s * (C.γ 2 s * C.T 1 s - C.γ 1 s * C.T 2 s))
          (Sum.elim (fun _ => 0) fun _ => P₁ s / C.γ 1 s) ∧
        Hm = Sum.elim (fun _ => δ * η s * (C.γ 2 s * C.T 0 s - C.γ 0 s * C.T 2 s))
          (Sum.elim (fun _ => Q₁ s / C.γ 0 s) fun _ => 0) ∧
        (∀ i, 0 ≤ Hp i) ∧ (∀ i, 0 ≤ Hm i) ∧
        ∀ i, creaseStress (w s) Hp Hm i = p.factorial * q.factorial / (p + q + 1).factorial := by
  obtain ⟨δ, c, hδ, hc, hup, hdown⟩ := C.exists_orientation hz
  have hpin := C.pinched_of_orientation hp hq h0 hL hδ hc hup hdown
  have H := C.curvatureSystem hp hq hδ
  have hγ0 : ∀ s ∈ Ioo 0 L, 0 < C.γ 0 s := C.pos 0 (by simpa using hp)
  have hγ1 : ∀ s ∈ Ioo 0 L, 0 < C.γ 1 s := C.pos 1 (by simpa using hq)
  have hn : (p : ℝ) + q + 1 ≠ 0 := by positivity
  have hwpos : ∀ s, 0 < C.jump δ s := fun s => Real.exp_pos _
  set a := C.orbitA δ with ha
  set b := C.orbitB δ with hb
  set w := C.jump δ with hw
  have hna : ∀ s ∈ Ioo 0 L, δ * C.normal 0 s = -(C.γ 0 s * a s) := fun s hs => by
    have := (hγ0 s hs).ne'
    rw [ha, orbitA]
    field_simp
  have hnb : ∀ s ∈ Ioo 0 L, δ * C.normal 1 s = C.γ 1 s * b s := fun s hs => by
    have := (hγ1 s hs).ne'
    rw [hb, orbitB]
    field_simp
  -- the two speeds
  set μ : ℝ → ℝ := fun s => w s * p * (a s - (q * b s - p * a s)) / ((p + q + 1) * C.γ 0 s * a s)
    with hμ
  set η : ℝ → ℝ := fun s => w s * q * (b s - (p * a s - q * b s)) / ((p + q + 1) * C.γ 1 s * b s)
    with hη
  have hac : ContinuousOn a (Ioo 0 L) := fun s hs =>
    (H.a_deriv s hs).continuousAt.continuousWithinAt
  have hbc : ContinuousOn b (Ioo 0 L) := fun s hs =>
    (H.b_deriv s hs).continuousAt.continuousWithinAt
  have hwc : ContinuousOn w (Ioo 0 L) := fun s hs =>
    (C.jump_deriv hp hq hδ hs (hpin s hs).1 (hpin s hs).2.1).continuousAt.continuousWithinAt
  have hγc : ∀ i, ContinuousOn (C.γ i) (Ioo 0 L) := fun i => (C.γ_cont i).mono Ioo_subset_Icc_self
  have hμc : ContinuousOn (fun s => -(δ * μ s * C.γ 1 s)) (Ioo 0 L) := by
    refine ((continuousOn_const.mul (ContinuousOn.div ?_ ?_ fun s hs => ?_)).mul (hγc 1)).neg
    · exact (hwc.mul continuousOn_const).mul
        (hac.sub ((continuousOn_const.mul hbc).sub (continuousOn_const.mul hac)))
    · exact (continuousOn_const.mul (hγc 0)).mul hac
    · exact mul_ne_zero (mul_ne_zero hn (hγ0 s hs).ne') (hpin s hs).1.ne'
  set P₂ : ℝ → ℝ := fun x => ∫ t in c..x, -(δ * μ t * C.γ 1 t) with hP₂
  have hP₂d : ∀ s ∈ Ioo 0 L, HasDerivAt P₂ (-(δ * μ s * C.γ 1 s)) s := fun s hs => by
    refine intervalIntegral.integral_hasDerivAt_right (hμc.mono ?_).intervalIntegrable
      (hμc.stronglyMeasurableAtFilter isOpen_Ioo s hs) (hμc.continuousAt (Ioo_mem_nhds hs.1 hs.2))
    exact ordConnected_Ioo.uIcc_subset hc hs
  refine ⟨δ, w, fun s => w s * (δ * C.normal 1 s), P₂, fun s => -(w s * (δ * C.normal 0 s)),
    fun s => P₂ s - w s * (δ * C.normal 2 s), μ, η, hδ, fun s hs => ?_⟩
  obtain ⟨has, hbs, h1, h2⟩ := hpin s hs
  have g0 := hγ0 s hs
  have g1 := hγ1 s hs
  have hwd := C.jump_deriv hp hq hδ hs has hbs
  have hk := C.sum_normal (δ := δ) s
  have hh := C.height (δ := δ) hp hq hs
  have hN := fun i => C.normal_deriv i hs
  set k := ∑ j, ((![p, q, 0] j : ℕ) : ℝ) * C.normal j s / C.γ j s
  have hna' := hna s hs
  have hnb' := hnb s hs
  rw [← ha, ← hb] at hh hk hwd
  rw [← hw] at hwd
  -- everything in terms of `a`, `b` and the logarithmic derivatives of the radii
  set u := C.T 0 s / C.γ 0 s with hu
  set v := C.T 1 s / C.γ 1 s with hv
  have hT0 : C.T 0 s = C.γ 0 s * u := by rw [hu]; field_simp
  have hT1 : C.T 1 s = C.γ 1 s * v := by rw [hv]; field_simp
  have hab : a s * b s = 1 + u * v := H.frame s hs
  clear_value u v
  refine ⟨⟨hwpos s, ?_, ?_⟩, ⟨neg_neg _, rfl, sub_sub_cancel _ _⟩, ⟨?_, hP₂d s hs⟩, ⟨?_, ?_⟩,
    upperHessian p q (w s) (a s) (b s), lowerHessian p q (w s) (a s) (b s), ?_, ?_,
    upperHessian_nonneg (hwpos s).le hbs.le h1, lowerHessian_nonneg (hwpos s).le has.le h2,
    creaseStress_eq (C.jump_pow has hbs)⟩
  · exact div_nonneg (mul_nonneg (mul_nonneg (hwpos s).le (Nat.cast_nonneg p)) (sub_nonneg.2 h1))
      (by positivity)
  · exact div_nonneg (mul_nonneg (mul_nonneg (hwpos s).le (Nat.cast_nonneg q)) (sub_nonneg.2 h2))
      (by positivity)
  · refine (hwd.mul ((hN 1).const_mul δ)).congr_deriv ?_
    rw [show δ * μ s * C.γ 2 s = μ s * (δ * C.γ 2 s) by ring, hh,
      show w s * (δ * (-k * C.T 1 s)) = -(w s * (δ * k) * C.T 1 s) by ring, hk, hnb', hT1]
    simp only [hμ]
    field_simp
    ring
  · refine (hwd.mul ((hN 0).const_mul δ)).neg.congr_deriv ?_
    rw [show δ * η s * C.γ 2 s = η s * (δ * C.γ 2 s) by ring, hh,
      show w s * (δ * (-k * C.T 0 s)) = -(w s * (δ * k) * C.T 0 s) by ring, hk, hna', hT0]
    simp only [hη]
    field_simp
    ring
  · refine ((hP₂d s hs).sub (hwd.mul ((hN 2).const_mul δ))).congr_deriv ?_
    obtain ⟨r1, _, r3⟩ := C.rows hs
    have hn2 : C.normal 2 s = C.γ 0 s * C.γ 1 s * (v - u) := by
      simp only [normal, Matrix.cons_val]
      rw [hT0, hT1]
      ring
    have hT2 : δ * C.T 2 s = -(C.γ 0 s * C.γ 1 s * (a s + b s)) := by
      have e : C.T 2 s = C.normal 0 s * C.γ 1 s - C.normal 1 s * C.γ 0 s := by
        simp only [normal, Matrix.cons_val]
        linear_combination -C.T 2 s * r1 + C.γ 2 s * r3
      linear_combination δ * e + C.γ 1 s * hna' - C.γ 0 s * hnb'
    have f0 : C.γ 0 s ^ 2 * (1 + u ^ 2 + a s ^ 2) = 1 := by
      have := C.frame s hs 0 0
      rw [C.nu_mul_nu hs, ite_eq_left rfl, hT0] at this
      linear_combination this - (δ * C.normal 0 s - C.γ 0 s * a s) * hna' + C.normal 0 s ^ 2 * hδ
    have f1 : C.γ 1 s ^ 2 * (1 + v ^ 2 + b s ^ 2) = 1 := by
      have := C.frame s hs 1 1
      rw [C.nu_mul_nu hs, ite_eq_left rfl, hT1] at this
      linear_combination this - (δ * C.normal 1 s + C.γ 1 s * b s) * hnb' + C.normal 1 s ^ 2 * hδ
    have key : μ s * C.γ 1 s + w s * (p * u * (a s - (q * b s - p * a s)) / a s +
        q * v * (b s - (p * a s - q * b s)) / b s) / (p + q + 1) * C.normal 2 s
          - w s * (q * b s - p * a s) * (δ * C.T 2 s) = η s * C.γ 0 s := by
      rw [hn2, hT2]
      simp only [hμ, hη]
      field_simp
      linear_combination w s * (-(p * (a s - (q * b s - p * a s)) * b s * C.γ 1 s ^ 2) * f0
        + (q * (b s - (p * a s - q * b s)) * a s * C.γ 0 s ^ 2) * f1
        - (C.γ 0 s ^ 2 * C.γ 1 s ^ 2 * (p * (a s - (q * b s - p * a s)) * b s
          - q * (b s - (p * a s - q * b s)) * a s)) * hab)
    linear_combination -δ * key + w s * C.T 2 s * hk - w s * (q * b s - p * a s) * C.T 2 s * hδ
  · have e : δ * μ s * (C.γ 2 s * C.T 1 s - C.γ 1 s * C.T 2 s) =
        w s * p * (a s - (q * b s - p * a s)) / (p + q + 1) := by
      have : δ * μ s * (C.γ 2 s * C.T 1 s - C.γ 1 s * C.T 2 s) = μ s * (C.γ 0 s * a s) := by
        simp only [normal, Matrix.cons_val] at hna'
        linear_combination -μ s * hna'
      rw [this]
      simp only [hμ]
      field_simp
    beta_reduce
    rw [e, hnb', upperHessian, show w s * (C.γ 1 s * b s) / C.γ 1 s = w s * b s by field_simp]
  · have e : δ * η s * (C.γ 2 s * C.T 0 s - C.γ 0 s * C.T 2 s) =
        w s * q * (b s + (q * b s - p * a s)) / (p + q + 1) := by
      have : δ * η s * (C.γ 2 s * C.T 0 s - C.γ 0 s * C.T 2 s) = η s * (C.γ 1 s * b s) := by
        simp only [normal, Matrix.cons_val] at hnb'
        linear_combination η s * hnb'
      rw [this]
      simp only [hη]
      field_simp
      ring
    beta_reduce
    rw [e, hna', lowerHessian,
      show -(w s * -(C.γ 0 s * a s)) / C.γ 0 s = w s * a s by field_simp]

/-- The hypotheses of the theorems above hold for the Clifford hypersurfaces. -/
theorem clifford_hypotheses {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ^ 2 + b ^ 2 = 1)
    (hmin : (q + 1) * a ^ 2 = p * b ^ 2) :
    (clifford ha hb hab hmin).RegularEnd 0 ∧ (clifford ha hb hab hmin).RegularEnd (b * Real.pi) ∧
      ChangesSignOnce (b * Real.pi) ((clifford ha hb hab hmin).γ 2) := by
  refine ⟨by simp [RegularEnd, clifford, ha.ne', hb.ne'],
    by simp [RegularEnd, clifford, ha.ne', hb.ne'], changesSignOnce_of_odd (mul_pos hb Real.pi_pos)
      ((clifford ha hb hab hmin).γ_cont 2) (fun s _ => ?_) fun s hs h => ?_⟩
  · simp [clifford, sub_div, hb.ne', Real.cos_pi_sub]
  · have h0 : Real.cos (s / b) = Real.cos (Real.pi / 2) := by
      simpa [clifford, hb.ne'] using h
    have h1 := Real.injOn_cos ⟨div_nonneg hs.1 hb.le, by rw [div_le_iff₀ hb, mul_comm]; exact hs.2⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ h0
    rw [div_eq_iff hb.ne'] at h1
    linarith

end MinimalProfile

end YauFirstEigenvalue.CohomogeneityOne
