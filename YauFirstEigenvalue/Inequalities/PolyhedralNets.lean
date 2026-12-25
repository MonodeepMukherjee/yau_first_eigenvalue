module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

/-!
# Polyhedral models of Yau's equality

Project the edges of a convex polytope to the unit sphere. The result is a *net* of great arcs. Give
the arc `vw`, of length `θ`, a weight `W` and put `ω = W / sin θ`. The *vertex form* is

`⟨f, M f⟩`, `M f v = ∑ ω (cos θ f v - f w)`.

It plays the role of `∫ |∇f|² - n f²`: the net is stationary iff `M` vanishes on the
coordinates, and since arcs shorter than `π` have no Dirichlet eigenvalue `≤ 1`, the first
eigenvalue of the net, as a metric graph with Kirchhoff conditions, is `1` iff `M` has one negative
direction. This is Yau's equality for the net (`n = 1`).

* `rootNet_gap`: the edge graph of `conv {eᵢ - eⱼ : i ≠ j}`, in every dimension. Yau's equality
  holds, and the first eigenspace consists of the coordinate functions only.
* `duoprismNet_gap`: the `N × M` grid on a torus in `S³`, the polyhedral Clifford torus. Yau's
  equality holds for all `N, M ≥ 3`. The proof is separation of variables with the discrete
  Wirtinger inequality.
* `triangleNet_indexOne_iff`: two triangles in orthogonal planes of `ℝ⁴`, with all 15 arcs. The net
  is stationary for all weights, and as every two vertices are joined, every hemisphere cuts it in a
  connected set (the two-piece property). Yau's equality fails if `ω₃² < ω₁ ω₂`. So stationarity and
  the two-piece property alone cannot imply Yau's conjecture.

Not formalized: the comparison of `M` with the metric graph.
-/

@[expose] public section

open Finset

namespace YauFirstEigenvalue.PolyhedralNets

/-- A net of great arcs on the unit sphere: vertices `X v` and, for every arc `vw`, the weight
divided by the sine of the length, `ω v w`. -/
structure Net (V d : Type*) [Fintype d] where
  /-- positions of the vertices -/
  X : V → d → ℝ
  /-- weights, divided by `sin θ` -/
  ω : V → V → ℝ
  unit : ∀ v, X v ⬝ᵥ X v = 1
  symm : ∀ v w, ω v w = ω w v
  nonneg : ∀ v w, 0 ≤ ω v w

namespace Net

variable {V d : Type*} [Fintype V] [Fintype d] (G : Net V d)

/-- The vertex operator `M f v = ∑ ω (cos θ f v - f w)`. -/
def op (f : V → ℝ) (v : V) : ℝ := ∑ w, G.ω v w * (G.X v ⬝ᵥ G.X w * f v - f w)

/-- The vertex form `⟨f, M f⟩`. -/
def form (f : V → ℝ) : ℝ := ∑ v, f v * G.op f v

/-- The weighted unit tangents of the arcs at every vertex add up to zero. -/
def Stationary : Prop := ∀ k v, G.op (fun w => G.X w k) v = 0

/-- The vertex form has at most one negative direction. -/
def IndexOne : Prop := ∃ l : V → ℝ, ∀ f, ∑ v, l v * f v = 0 → 0 ≤ G.form f

variable {G}

theorem Stationary.op_linear (h : G.Stationary) (a : d → ℝ) (v : V) :
    G.op (fun w => a ⬝ᵥ G.X w) v = 0 := by
  have e : ∀ w, a ⬝ᵥ G.X w = ∑ k, a k * G.X w k := fun _ => rfl
  calc G.op (fun w => a ⬝ᵥ G.X w) v = ∑ k, a k * G.op (fun w => G.X w k) v := by
        simp only [op, e, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun w _ => ?_
        rw [← sum_sub_distrib, mul_sum]
        exact sum_congr rfl fun k _ => by ring
    _ = 0 := by simp [h _ v]

theorem Stationary.form_linear (h : G.Stationary) (a : d → ℝ) :
    G.form (fun w => a ⬝ᵥ G.X w) = 0 := by
  simp [form, h.op_linear a]

end Net

/-! ### Root polytopes -/

section Root

variable {N : ℕ}

theorem sum_sq_sub_additive (hN : N ≠ 0) (f : Fin N → Fin N → ℝ) (r c : Fin N → ℝ)
    (hr : ∀ i, ∑ j, f i j = r i) (hc : ∀ j, ∑ i, f i j = c j) (hf : ∑ i, ∑ j, f i j = 0) :
    N * ∑ i, ∑ j, (f i j - r i / N - c j / N) ^ 2 =
      N * ∑ i, ∑ j, f i j ^ 2 - ∑ i, r i ^ 2 - ∑ j, c j ^ 2 := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have hr0 : ∑ i, r i = 0 := by rw [← hf]; exact sum_congr rfl fun i _ => (hr i).symm
  have e1 : ∑ i, ∑ j, f i j * r i = ∑ i, r i ^ 2 :=
    sum_congr rfl fun i _ => by rw [← sum_mul, hr, sq]
  have e2 : ∑ i, ∑ j, f i j * c j = ∑ j, c j ^ 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => by rw [← sum_mul, hc, sq]
  have e3 : ∑ i, r i * ∑ j, c j = 0 := by rw [← sum_mul, hr0, zero_mul]
  have e4 : ∑ i, ∑ _j : Fin N, r i ^ 2 = N * ∑ i, r i ^ 2 := by simp [mul_sum]
  have e5 : ∑ _i : Fin N, ∑ j, c j ^ 2 = N * ∑ j, c j ^ 2 := by simp
  have e : ∀ i j, (f i j - r i / N - c j / N) ^ 2 = f i j ^ 2 - 2 / N * (f i j * r i)
      - 2 / N * (f i j * c j) + 2 / N ^ 2 * (r i * c j) + 1 / N ^ 2 * r i ^ 2
      + 1 / N ^ 2 * c j ^ 2 := fun i j => by
    field_simp
    ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, e1, e2, e3, e4, e5]
  field_simp
  ring

/-- Vertices `(eᵢ - eⱼ)/√2`, `i ≠ j`, of the root polytope of type `A_(N-1)`. -/
abbrev RootVertex (N : ℕ) := {v : Fin N × Fin N // v.1 ≠ v.2}

theorem sum_rootVertex (g : Fin N × Fin N → ℝ) :
    ∑ v : RootVertex N, g v.1 = ∑ i, ∑ j, if i ≠ j then g (i, j) else 0 := by
  rw [← Fintype.sum_prod_type (f := fun x : Fin N × Fin N => if x.1 ≠ x.2 then g x else 0),
    ← sum_filter]
  exact (sum_subtype _ (by simp) g).symm

/-- Position of a root on the unit sphere. -/
noncomputable def rootPos (v : Fin N × Fin N) (k : Fin N) : ℝ :=
  ((if k = v.1 then 1 else 0) - (if k = v.2 then 1 else 0)) / √2

theorem rootPos_dot (v w : Fin N × Fin N) : rootPos v ⬝ᵥ rootPos w =
    ((if v.1 = w.1 then 1 else 0) + (if v.2 = w.2 then 1 else 0) - (if v.1 = w.2 then 1 else 0)
      - (if v.2 = w.1 then 1 else 0)) / 2 := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have e : ∀ k, rootPos v k * rootPos w k =
      ((if k = v.1 then 1 else 0) * (if k = w.1 then 1 else 0)
        + (if k = v.2 then 1 else 0) * (if k = w.2 then 1 else 0)
        - (if k = v.1 then 1 else 0) * (if k = w.2 then 1 else 0)
        - (if k = v.2 then 1 else 0) * (if k = w.1 then 1 else 0)) / 2 := fun k => by
    rw [rootPos, rootPos, div_mul_div_comm, h2]
    ring
  have d : ∀ a b : Fin N, ∑ k, (if k = a then (1 : ℝ) else 0) * (if k = b then 1 else 0) =
      if a = b then 1 else 0 := fun a b => by simp [eq_comm]
  simp only [dotProduct, e, ← sum_div, sum_sub_distrib, sum_add_distrib, d]

/-- **The root net.** The edge graph of `conv {eᵢ - eⱼ}`: two vertices are joined if they share
the first or the second index. All arcs have length `π/3`. -/
noncomputable def rootNet (N : ℕ) : Net (RootVertex N) (Fin N) where
  X v := rootPos v.1
  ω v w := if v ≠ w ∧ (v.1.1 = w.1.1 ∨ v.1.2 = w.1.2) then 1 else 0
  unit v := by simp [rootPos_dot, v.2, v.2.symm]
  symm v w := by simp only [ne_comm, eq_comm]
  nonneg v w := by split_ifs <;> norm_num

/-- `M f (i, j) = N f (i, j) - ∑ⱼ f (i, j) - ∑ᵢ f (i, j)`. -/
theorem rootNet_op (F : Fin N × Fin N → ℝ) (hF : ∀ i, F (i, i) = 0) (v : RootVertex N) :
    (rootNet N).op (fun w => F w.1) v =
      N * F v.1 - ∑ j, F (v.1.1, j) - ∑ i, F (i, v.1.2) := by
  obtain ⟨⟨i, j⟩, hij⟩ := v
  have hij' : i ≠ j := hij
  set g : Fin N × Fin N → ℝ := fun x => (if i = x.1 then F (i, j) / 2 - F x else 0) +
    (if j = x.2 then F (i, j) / 2 - F x else 0) +
    (if i = x.1 then if j = x.2 then F (i, j) else 0 else 0) with hg
  have e : ∀ w : RootVertex N, (rootNet N).ω ⟨(i, j), hij⟩ w *
      ((rootNet N).X ⟨(i, j), hij⟩ ⬝ᵥ (rootNet N).X w * F (i, j) - F w.1) = g w.1 := by
    rintro ⟨⟨k, l⟩, hkl⟩
    have hkl' : k ≠ l := hkl
    simp only [hg, rootNet, rootPos_dot, ne_eq, Subtype.mk.injEq, Prod.mk.injEq]
    by_cases h1 : i = k <;> by_cases h2 : j = l
    · subst h1 h2
      simp
      ring
    · subst h1
      simp [h2, hkl', hij'.symm]
      ring
    · subst h2
      simp [h1, hkl'.symm, hij']
      ring
    · simp [h1, h2]
  refine (sum_congr rfl fun w _ => e w).trans ((sum_rootVertex g).trans ?_)
  have e' : ∀ (k l : Fin N) (x : ℝ), (if k ≠ l then x else 0) = x - if k = l then x else 0 :=
    fun k l x => by split_ifs <;> simp_all
  simp only [hg, e', sum_sub_distrib, sum_add_distrib]
  rw [sum_comm (f := fun k l => if i = k then F (i, j) / 2 - F (k, l) else 0)]
  simp [hF, hij'.symm, sum_add_distrib]
  ring

/-- The form of the root net is `N ‖f‖² - ∑ rᵢ² - ∑ cⱼ²`, a sum of squares if `∑ f = 0`. -/
theorem rootNet_form (F : Fin N × Fin N → ℝ) (hF : ∀ i, F (i, i) = 0) :
    (rootNet N).form (fun w => F w.1) = N * ∑ i, ∑ j, F (i, j) ^ 2
      - ∑ i, (∑ j, F (i, j)) ^ 2 - ∑ j, (∑ i, F (i, j)) ^ 2 := by
  set g : Fin N × Fin N → ℝ := fun x => N * F x ^ 2 - F x * ∑ j, F (x.1, j) - F x * ∑ i, F (i, x.2)
    with hg
  have e : ∀ v : RootVertex N, F v.1 * (rootNet N).op (fun w => F w.1) v = g v.1 := fun v => by
    rw [rootNet_op F hF, hg]
    ring
  refine (sum_congr rfl fun v _ => e v).trans ((sum_rootVertex g).trans ?_)
  simp only [hg]
  have e' : ∀ i j : Fin N, (if i ≠ j then N * F (i, j) ^ 2 - F (i, j) * ∑ l, F (i, l)
      - F (i, j) * ∑ k, F (k, j) else 0) = N * F (i, j) ^ 2 - F (i, j) * ∑ l, F (i, l)
      - F (i, j) * ∑ k, F (k, j) := fun i j => by
    split_ifs with h
    · rfl
    · rw [not_not] at h
      subst h
      simp [hF]
  simp only [e', sum_sub_distrib, ← mul_sum, ← sum_mul]
  rw [sum_comm (f := fun i j => F (i, j) * ∑ k, F (k, j))]
  simp only [← sum_mul, sq]

/-- Every function on the vertices is a matrix with zero diagonal. -/
theorem exists_matrix (f : RootVertex N → ℝ) :
    ∃ F : Fin N × Fin N → ℝ, (∀ i, F (i, i) = 0) ∧ f = fun w => F w.1 := by
  refine ⟨fun x => if h : x.1 ≠ x.2 then f ⟨x, h⟩ else 0, fun i => by simp, funext fun w => ?_⟩
  simp [w.2]

theorem rootNet_stationary : (rootNet N).Stationary := by
  intro k v
  refine (rootNet_op (fun x => rootPos x k) (fun i => by simp [rootPos]) v).trans ?_
  obtain ⟨⟨i, j⟩, hij⟩ := v
  simp only [rootPos, ← sum_div, sum_sub_distrib]
  have hij' : i ≠ j := hij
  by_cases h1 : k = i <;> by_cases h2 : k = j <;> simp [h1, h2, hij', hij'.symm] <;> ring

/-- **Yau's equality for root polytopes, in every dimension.** If `∑ f = 0` then the form is
nonnegative, and it vanishes exactly for the coordinate functions. -/
theorem rootNet_gap (f : RootVertex N → ℝ) (hf : ∑ v, f v = 0) : 0 ≤ (rootNet N).form f ∧
    ((rootNet N).form f = 0 ↔ ∃ a : Fin N → ℝ, ∀ v, f v = a ⬝ᵥ (rootNet N).X v) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [Net.form]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  obtain ⟨F, hF, rfl⟩ := exists_matrix f
  have hsum : ∑ i, ∑ j, F (i, j) = 0 := by
    rw [← hf, sum_rootVertex]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rfl
    · rw [not_not] at h
      subst h
      exact hF i
  have key := sum_sq_sub_additive hN (fun i j => F (i, j)) (fun i => ∑ j, F (i, j))
    (fun j => ∑ i, F (i, j)) (fun _ => rfl) (fun _ => rfl) hsum
  have hform := (rootNet_form F hF).trans key.symm
  refine ⟨by rw [hform]; positivity, fun h => ?_, ?_⟩
  · -- all squares vanish, so `F (i, j) = rᵢ/N + cⱼ/N`, and the zero diagonal gives `cᵢ = -rᵢ`
    rw [hform, mul_eq_zero, or_iff_right hN',
      sum_eq_zero_iff_of_nonneg fun i _ => by positivity] at h
    have h' : ∀ i j, F (i, j) = (∑ l, F (i, l)) / N + (∑ k, F (k, j)) / N := fun i j => by
      have h1 := (sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 (h i (mem_univ i)) j
        (mem_univ j)
      have h2 := pow_eq_zero_iff two_ne_zero |>.1 h1
      linarith
    have h2 : √2 ≠ 0 := by positivity
    refine ⟨fun i => √2 * ((∑ l, F (i, l)) / N), fun v => ?_⟩
    obtain ⟨⟨i, j⟩, hij⟩ := v
    have hj := h' j j
    rw [hF] at hj
    simp only [rootNet, rootPos, dotProduct, mul_div_assoc', mul_sub, ← sum_div, sum_sub_distrib]
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
    rw [h' i j]
    field_simp
    field_simp at hj
    linarith
  · rintro ⟨a, ha⟩
    have e : (fun w : RootVertex N => F w.1) = fun w => a ⬝ᵥ (rootNet N).X w := funext ha
    rw [e]
    exact rootNet_stationary.form_linear a

end Root

/-! ### Cycles -/

section Cycle

open ZMod Complex

variable {N : ℕ} [NeZero N]

/-- Parseval's identity on `ℤ/N`. -/
theorem parseval (g : ZMod N → ℂ) : ∑ k, normSq (𝓕 g k) = N * ∑ j, normSq (g j) := by
  have h : ∑ k, (starRingEnd ℂ) (𝓕 g k) * 𝓕 g k = N * ∑ j, (starRingEnd ℂ) (g j) * g j := by
    have h2 : ∀ j, ∑ k, stdAddChar (j * k) * 𝓕 g k = N * g j := fun j => by
      have := congrFun (dft_dft g) (-j)
      rw [dft_apply] at this
      simp only [neg_neg, smul_eq_mul, mul_neg] at this
      rw [← this]
      exact sum_congr rfl fun k _ => by rw [mul_comm j k]
    calc ∑ k, (starRingEnd ℂ) (𝓕 g k) * 𝓕 g k
        = ∑ k, ∑ j, (starRingEnd ℂ) (g j) * (stdAddChar (j * k) * 𝓕 g k) := by
          refine sum_congr rfl fun k _ => ?_
          rw [dft_apply, map_sum, sum_mul]
          refine sum_congr rfl fun j _ => ?_
          rw [smul_eq_mul, map_mul, ← AddChar.map_neg_eq_conj, neg_neg]
          ring
      _ = ∑ j, (starRingEnd ℂ) (g j) * (N * g j) := by
          rw [sum_comm]
          exact sum_congr rfl fun j _ => by rw [← mul_sum, h2]
      _ = _ := by
          rw [mul_sum]
          exact sum_congr rfl fun j _ => by ring
  have h' : ((∑ k, normSq (𝓕 g k) : ℝ) : ℂ) = ((N * ∑ j, normSq (g j) : ℝ) : ℂ) := by
    push_cast
    simpa only [normSq_eq_conj_mul_self] using h
  exact_mod_cast h'

theorem dft_shift (g : ZMod N → ℂ) (k : ZMod N) :
    𝓕 (fun j => g (j + 1) - g j) k = (stdAddChar k - 1) * 𝓕 g k := by
  rw [dft_apply, dft_apply, sub_mul, one_mul]
  simp only [smul_eq_mul, mul_sub, sum_sub_distrib]
  congr 1
  rw [mul_sum, ← Equiv.sum_comp (Equiv.addRight (1 : ZMod N))
    fun j => (stdAddChar k : ℂ) * ((stdAddChar (-(j * k)) : ℂ) * g j)]
  refine sum_congr rfl fun j _ => ?_
  rw [Equiv.coe_addRight, ← mul_assoc, ← AddChar.map_add_eq_mul]
  congr 2
  ring

omit [NeZero N] in
theorem cos_le_cos_step (m : ℕ) (hm : 0 < m) (hmN : m < N) :
    Real.cos (2 * Real.pi * m / N) ≤ Real.cos (2 * Real.pi / N) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast hm.trans hmN
  have hpi := Real.pi_pos
  have main : ∀ l : ℕ, 0 < l → 2 * l ≤ N →
      Real.cos (2 * Real.pi * l / N) ≤ Real.cos (2 * Real.pi / N) := by
    intro l hl hlN
    have h1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
    have h2 : (2 : ℝ) * l ≤ N := by exact_mod_cast hlN
    refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
    · rw [div_le_iff₀ hN]
      nlinarith
    · exact div_le_div_of_nonneg_right (by nlinarith) hN.le
  rcases le_or_gt (2 * m) N with h | h
  · exact main m hm h
  · have e : Real.cos (2 * Real.pi * m / N) = Real.cos (2 * Real.pi * (N - m : ℕ) / N) := by
      rw [← Real.cos_two_pi_sub]
      congr 1
      rw [Nat.cast_sub hmN.le]
      field_simp
    rw [e]
    exact main (N - m) (by omega) (by omega)

theorem normSq_stdAddChar_sub_one (k : ZMod N) :
    normSq (stdAddChar k - 1) = 2 * (1 - Real.cos (2 * Real.pi * k.val / N)) := by
  have e : (stdAddChar k : ℂ) = Complex.exp ((2 * Real.pi * k.val / N : ℝ) * I) := by
    rw [stdAddChar_apply, toCircle_apply]
    congr 1
    push_cast
    ring
  rw [e, normSq_apply]
  simp only [sub_re, sub_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, one_re, one_im]
  linear_combination Real.sin_sq_add_cos_sq (2 * Real.pi * k.val / N)

/-- **Discrete Wirtinger inequality** (Fan, Taussky, Todd). -/
theorem discrete_wirtinger (g : ZMod N → ℝ) (hg : ∑ j, g j = 0) :
    2 * (1 - Real.cos (2 * Real.pi / N)) * ∑ j, g j ^ 2 ≤ ∑ j, (g (j + 1) - g j) ^ 2 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set G : ZMod N → ℂ := fun j => (g j : ℂ) with hG
  have h1 := parseval G
  have h2 := parseval fun j => G (j + 1) - G j
  have e1 : ∀ j, normSq (G j) = g j ^ 2 := fun j => by rw [hG, normSq_ofReal, sq]
  have e2 : ∀ j, normSq (G (j + 1) - G j) = (g (j + 1) - g j) ^ 2 := fun j => by
    rw [hG, ← ofReal_sub, normSq_ofReal, sq]
  simp only [e1, e2, dft_shift, normSq_mul, normSq_stdAddChar_sub_one] at h1 h2
  have h3 : ∑ k, 2 * (1 - Real.cos (2 * Real.pi / N)) * normSq (𝓕 G k) ≤
      ∑ k, 2 * (1 - Real.cos (2 * Real.pi * (k : ZMod N).val / N)) * normSq (𝓕 G k) := by
    refine sum_le_sum fun k _ => ?_
    rcases eq_or_ne k 0 with rfl | hk
    · have : 𝓕 G 0 = 0 := by
        rw [dft_apply_zero]
        simp only [hG]
        exact_mod_cast hg
      simp [this]
    · refine mul_le_mul_of_nonneg_right ?_ (normSq_nonneg _)
      have := cos_le_cos_step k.val (Nat.pos_of_ne_zero ((ZMod.val_ne_zero k).2 hk)) (ZMod.val_lt k)
      linarith
  rw [← mul_sum, h1, h2] at h3
  nlinarith

end Cycle

/-! ### The polyhedral Clifford torus -/

section Duoprism

open ZMod

variable {N M : ℕ} [NeZero N] [NeZero M]

/-- `1 - cos (2π/N)`. -/
noncomputable def step (N : ℕ) : ℝ := 1 - Real.cos (2 * Real.pi / N)

theorem step_nonneg (N : ℕ) : 0 ≤ step N := sub_nonneg.2 (Real.cos_le_one _)

omit [NeZero N] in
theorem step_pos (hN : 3 ≤ N) : 0 < step N := by
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hpi := Real.pi_pos
  have h1 : 0 < 2 * Real.pi / N := by positivity
  have h2 : 2 * Real.pi / N < 2 * Real.pi := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  refine sub_pos.2 (lt_of_le_of_ne (Real.cos_le_one _) fun h => ?_)
  have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) h2).1 h
  linarith

/-- First coordinate of the vertices of a regular polygon. -/
noncomputable def polyX (j : ZMod N) : ℝ := (stdAddChar j : ℂ).re

/-- Second coordinate of the vertices of a regular polygon. -/
noncomputable def polyY (j : ZMod N) : ℝ := (stdAddChar j : ℂ).im

theorem polyX_sq_add_polyY_sq (j : ZMod N) : polyX j ^ 2 + polyY j ^ 2 = 1 := by
  have h : Complex.normSq (stdAddChar j) = 1 := by
    rw [stdAddChar_apply]
    exact Circle.normSq_coe _
  rw [Complex.normSq_apply] at h
  rw [polyX, polyY]
  linarith

theorem stdAddChar_one_re : ((stdAddChar (1 : ZMod N) : ℂ)).re = 1 - step N := by
  have e : (stdAddChar (1 : ZMod N) : ℂ) =
      Complex.exp ((2 * Real.pi / N : ℝ) * Complex.I) := by
    have h := toCircle_natCast (N := N) 1
    rw [Nat.cast_one] at h
    rw [stdAddChar_apply, h]
    congr 1
    push_cast
    ring
  rw [e, Complex.exp_ofReal_mul_I_re, step]
  ring

/-- Neighbours on a regular polygon. -/
theorem poly_add_one (j : ZMod N) :
    polyX j * polyX (j + 1) + polyY j * polyY (j + 1) = 1 - step N := by
  have h := polyX_sq_add_polyY_sq j
  rw [← stdAddChar_one_re (N := N)]
  simp only [polyX, polyY, AddChar.map_add_eq_mul, Complex.mul_re, Complex.mul_im] at h ⊢
  linear_combination (stdAddChar (1 : ZMod N) : ℂ).re * h

theorem polyX_laplacian (j : ZMod N) :
    2 * polyX j - polyX (j + 1) - polyX (j - 1) = 2 * step N * polyX j := by
  have h := stdAddChar_one_re (N := N)
  have e : (stdAddChar (-1 : ZMod N) : ℂ) = (starRingEnd ℂ) (stdAddChar (1 : ZMod N)) :=
    AddChar.map_neg_eq_conj _ _
  simp only [polyX, sub_eq_add_neg j, AddChar.map_add_eq_mul, e, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  linear_combination -2 * (stdAddChar j : ℂ).re * h

theorem polyY_laplacian (j : ZMod N) :
    2 * polyY j - polyY (j + 1) - polyY (j - 1) = 2 * step N * polyY j := by
  have h := stdAddChar_one_re (N := N)
  have e : (stdAddChar (-1 : ZMod N) : ℂ) = (starRingEnd ℂ) (stdAddChar (1 : ZMod N)) :=
    AddChar.map_neg_eq_conj _ _
  simp only [polyY, sub_eq_add_neg j, AddChar.map_add_eq_mul, e, Complex.mul_im, Complex.conj_re,
    Complex.conj_im]
  linear_combination -2 * (stdAddChar j : ℂ).im * h

/-- Adjacency on a cycle. -/
def cyc (i j : ZMod N) : ℝ := (if j = i + 1 then 1 else 0) + if j = i - 1 then 1 else 0

omit [NeZero N] in
theorem cyc_symm (i j : ZMod N) : cyc i j = cyc j i := by
  have h1 : j = i + 1 ↔ i = j - 1 := by constructor <;> rintro rfl <;> ring
  have h2 : j = i - 1 ↔ i = j + 1 := by constructor <;> rintro rfl <;> ring
  simp only [cyc, h1, h2]
  ring

omit [NeZero N] in
theorem cyc_nonneg (i j : ZMod N) : 0 ≤ cyc i j := by
  unfold cyc
  positivity

theorem sum_cyc (i : ZMod N) (g : ZMod N → ℝ) : ∑ j, cyc i j * g j = g (i + 1) + g (i - 1) := by
  simp [cyc, add_mul, sum_add_distrib]

/-- **The polyhedral Clifford torus.** The `N × M` grid `(x P_j, y Q_k)` on a torus of radii `x, y`,
where `P` is a regular `N`-gon and `Q` a regular `M`-gon in the orthogonal plane. It is the edge
graph of the duoprism, projected to `S³`. -/
noncomputable def duoprismNet (N M : ℕ) [NeZero N] [NeZero M] {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    Net (ZMod N × ZMod M) (Fin 4) where
  X v := ![x * polyX v.1, x * polyY v.1, y * polyX v.2, y * polyY v.2]
  ω v w := (if v.2 = w.2 then cyc v.1 w.1 / step N else 0) +
    if v.1 = w.1 then cyc v.2 w.2 / step M else 0
  unit v := by
    simp only [dotProduct, Fin.sum_univ_four, Matrix.cons_val]
    linear_combination x ^ 2 * polyX_sq_add_polyY_sq v.1 + y ^ 2 * polyX_sq_add_polyY_sq v.2 + h
  symm v w := by simp only [cyc_symm v.1, cyc_symm v.2, eq_comm]
  nonneg v w := by
    have h1 := step_nonneg N
    have h2 := step_nonneg M
    have h3 := cyc_nonneg v.1 w.1
    have h4 := cyc_nonneg v.2 w.2
    positivity

variable {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1)

theorem duoprismNet_op (hN : 3 ≤ N) (hM : 3 ≤ M) (f : ZMod N × ZMod M → ℝ) (j : ZMod N)
    (k : ZMod M) : (duoprismNet N M h).op f (j, k) =
      (2 * f (j, k) - f (j + 1, k) - f (j - 1, k)) / step N +
        (2 * f (j, k) - f (j, k + 1) - f (j, k - 1)) / step M - 2 * f (j, k) := by
  have s1 := (step_pos hN).ne'
  have s2 := (step_pos hM).ne'
  set G := duoprismNet N M h with hG
  have hD1 : ∀ i, G.X (j, k) ⬝ᵥ G.X (i, k) =
      x ^ 2 * (polyX j * polyX i + polyY j * polyY i) + y ^ 2 := fun i => by
    simp only [hG, duoprismNet, dotProduct, Fin.sum_univ_four, Matrix.cons_val]
    linear_combination y ^ 2 * polyX_sq_add_polyY_sq k
  have hD2 : ∀ l, G.X (j, k) ⬝ᵥ G.X (j, l) =
      x ^ 2 + y ^ 2 * (polyX k * polyX l + polyY k * polyY l) := fun l => by
    simp only [hG, duoprismNet, dotProduct, Fin.sum_univ_four, Matrix.cons_val]
    linear_combination x ^ 2 * polyX_sq_add_polyY_sq j
  have p1 : polyX j * polyX (j - 1) + polyY j * polyY (j - 1) = 1 - step N := by
    have := poly_add_one (j - 1)
    rw [sub_add_cancel] at this
    linarith
  have p2 : polyX k * polyX (k - 1) + polyY k * polyY (k - 1) = 1 - step M := by
    have := poly_add_one (k - 1)
    rw [sub_add_cancel] at this
    linarith
  have hω : ∀ i l, G.ω (j, k) (i, l) * (G.X (j, k) ⬝ᵥ G.X (i, l) * f (j, k) - f (i, l)) =
      (if k = l then cyc j i * ((G.X (j, k) ⬝ᵥ G.X (i, l) * f (j, k) - f (i, l)) / step N) else 0)
      + if j = i then cyc k l * ((G.X (j, k) ⬝ᵥ G.X (i, l) * f (j, k) - f (i, l)) / step M)
        else 0 := fun i l => by
    change ((if k = l then cyc j i / step N else 0) + if j = i then cyc k l / step M else 0) * _ = _
    split_ifs <;> ring
  rw [Net.op, Fintype.sum_prod_type]
  simp only [hω, sum_add_distrib]
  rw [sum_comm (f := fun i l => if j = i then cyc k l *
    ((G.X (j, k) ⬝ᵥ G.X (i, l) * f (j, k) - f (i, l)) / step M) else 0)]
  simp only [sum_ite_eq, mem_univ, ite_true]
  rw [sum_cyc, sum_cyc, hD1, hD1, hD2, hD2, poly_add_one, poly_add_one, p1, p2]
  field_simp
  linear_combination (2 * f (j, k) * (step M + step N) - 2 * f (j, k) * step N * step M) * h

theorem duoprismNet_stationary (hN : 3 ≤ N) (hM : 3 ≤ M) : (duoprismNet N M h).Stationary := by
  intro i v
  obtain ⟨j, k⟩ := v
  rw [duoprismNet_op h hN hM]
  have h1 := (step_pos hN).ne'
  have h2 := (step_pos hM).ne'
  have e1 := polyX_laplacian j
  have e2 := polyY_laplacian j
  have e3 := polyX_laplacian k
  have e4 := polyY_laplacian k
  fin_cases i <;> simp only [duoprismNet, Matrix.cons_val, Fin.mk_one, Fin.zero_eta,
    Fin.reduceFinMk] <;> field_simp
  · linear_combination x * step M * e1
  · linear_combination x * step M * e2
  · linear_combination y * step N * e3
  · linear_combination y * step N * e4

/-- Summation by parts on a cycle. -/
theorem sum_mul_laplacian (g : ZMod N → ℝ) :
    ∑ j, g j * (2 * g j - g (j + 1) - g (j - 1)) = ∑ j, (g (j + 1) - g j) ^ 2 := by
  have h1 : ∑ j, g (j + 1) ^ 2 = ∑ j, g j ^ 2 :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) fun j => g j ^ 2
  have h2 : ∑ j, g (j + 1) * g j = ∑ j, g j * g (j - 1) := by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) fun j => g j * g (j - 1)]
    simp
  have e1 : ∀ j, g j * (2 * g j - g (j + 1) - g (j - 1)) =
      2 * g j ^ 2 - g (j + 1) * g j - g j * g (j - 1) := fun j => by ring
  have e2 : ∀ j, (g (j + 1) - g j) ^ 2 = g (j + 1) ^ 2 - 2 * (g (j + 1) * g j) + g j ^ 2 :=
    fun j => by ring
  simp only [e1, e2, sum_sub_distrib, sum_add_distrib, ← mul_sum, h1, h2]
  ring

theorem duoprismNet_form (hN : 3 ≤ N) (hM : 3 ≤ M) (f : ZMod N × ZMod M → ℝ) :
    (duoprismNet N M h).form f = (∑ k, ∑ j, (f (j + 1, k) - f (j, k)) ^ 2) / step N +
      (∑ j, ∑ k, (f (j, k + 1) - f (j, k)) ^ 2) / step M - 2 * ∑ j, ∑ k, f (j, k) ^ 2 := by
  have e : ∀ j k, f (j, k) * (duoprismNet N M h).op f (j, k) =
      f (j, k) * (2 * f (j, k) - f (j + 1, k) - f (j - 1, k)) / step N +
        f (j, k) * (2 * f (j, k) - f (j, k + 1) - f (j, k - 1)) / step M - 2 * f (j, k) ^ 2 :=
    fun j k => by
      rw [duoprismNet_op h hN hM]
      ring
  rw [Net.form, Fintype.sum_prod_type]
  simp only [e, sum_sub_distrib, sum_add_distrib, ← sum_div, ← mul_sum]
  rw [sum_comm]
  simp only [sum_mul_laplacian fun j => f (j, _), sum_mul_laplacian fun k => f (_, k)]

/-- **The polyhedral Clifford tori satisfy Yau's equality**, for all `N, M ≥ 3` and all radii. -/
theorem duoprismNet_gap (hN : 3 ≤ N) (hM : 3 ≤ M) (f : ZMod N × ZMod M → ℝ)
    (hf : ∑ v, f v = 0) : 0 ≤ (duoprismNet N M h).form f := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  rw [Fintype.sum_prod_type] at hf
  -- mean value over the second polygon
  obtain ⟨m, hm⟩ : ∃ m : ZMod N → ℝ, ∀ j, ∑ k, f (j, k) = M * m j :=
    ⟨fun j => (∑ k, f (j, k)) / M, fun j => by field_simp⟩
  have hm0 : ∑ j, m j = 0 := by
    simp only [hm, ← mul_sum] at hf
    exact (mul_eq_zero.1 hf).resolve_left hM0.ne'
  have hA : 2 * (M * ∑ j, m j ^ 2) * step N ≤ ∑ k, ∑ j, (f (j + 1, k) - f (j, k)) ^ 2 := by
    have w := discrete_wirtinger m hm0
    have c : ∀ j, M * (m (j + 1) - m j) ^ 2 ≤ ∑ k, (f (j + 1, k) - f (j, k)) ^ 2 := fun j => by
      have := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) fun k => f (j + 1, k) - f (j, k)
      simp only [one_mul, one_pow, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one,
        sum_sub_distrib, hm] at this
      rw [← mul_sub, mul_pow, sq (M : ℝ), mul_assoc] at this
      exact le_of_mul_le_mul_left this hM0
    rw [sum_comm]
    refine le_trans ?_ (sum_le_sum fun j _ => c j)
    rw [← mul_sum, step]
    nlinarith
  have hB : 2 * (∑ j, ∑ k, f (j, k) ^ 2 - M * ∑ j, m j ^ 2) * step M ≤
      ∑ j, ∑ k, (f (j, k + 1) - f (j, k)) ^ 2 := by
    rw [mul_sum (a := (M : ℝ)), ← sum_sub_distrib, mul_sum, sum_mul]
    refine sum_le_sum fun j _ => ?_
    have w := discrete_wirtinger (fun k => f (j, k) - m j) (by
      rw [sum_sub_distrib, hm]
      simp)
    have e1 : ∀ k, (f (j, k) - m j) ^ 2 = f (j, k) ^ 2 - 2 * m j * f (j, k) + m j ^ 2 :=
      fun k => by ring
    have e : ∑ k, (f (j, k) - m j) ^ 2 = ∑ k, f (j, k) ^ 2 - M * m j ^ 2 := by
      simp only [e1, sum_add_distrib, sum_sub_distrib, ← mul_sum, hm]
      simp
      ring
    simp only [sub_sub_sub_cancel_right] at w
    rw [e] at w
    rw [step]
    linarith
  rw [duoprismNet_form h hN hM]
  have h1 := (le_div_iff₀ (step_pos hN)).2 hA
  have h2 := (le_div_iff₀ (step_pos hM)).2 hB
  linarith

end Duoprism

/-! ### Two triangles in orthogonal planes -/

section Triangles

/-- Vertices of a regular triangle. -/
noncomputable def triangleX : Fin 3 → ℝ := ![1, -1 / 2, -1 / 2]

/-- Vertices of a regular triangle. -/
noncomputable def triangleY : Fin 3 → ℝ := ![0, √3 / 2, -(√3 / 2)]

/-- **Two triangles in orthogonal planes of `ℝ⁴`** with all 15 arcs between the six vertices: weight
`ω₁` on the first triangle, `ω₂` on the second, `ω₃` on the nine arcs between them. -/
noncomputable def triangleNet {ω₁ ω₂ ω₃ : ℝ} (h₁ : 0 ≤ ω₁) (h₂ : 0 ≤ ω₂) (h₃ : 0 ≤ ω₃) :
    Net (Fin 3 ⊕ Fin 3) (Fin 4) where
  X := Sum.elim (fun i => ![triangleX i, triangleY i, 0, 0])
    (fun i => ![0, 0, triangleX i, triangleY i])
  ω := Sum.elim (fun i => Sum.elim (fun j => if i = j then 0 else ω₁) fun _ => ω₃)
    (fun i => Sum.elim (fun _ => ω₃) fun j => if i = j then 0 else ω₂)
  unit v := by
    have h : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    rcases v with i | i <;> fin_cases i <;>
      simp [dotProduct, Fin.sum_univ_four, triangleX, triangleY] <;> linarith
  symm v w := by
    rcases v with i | i <;> rcases w with j | j <;> simp [eq_comm]
  nonneg v w := by
    rcases v with i | i <;> rcases w with j | j <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
      first | assumption | split_ifs <;> simp [*]

variable {ω₁ ω₂ ω₃ : ℝ} (h₁ : 0 ≤ ω₁) (h₂ : 0 ≤ ω₂) (h₃ : 0 ≤ ω₃)

theorem triangleNet_op_inl (f : Fin 3 ⊕ Fin 3 → ℝ) (i : Fin 3) :
    (triangleNet h₁ h₂ h₃).op f (Sum.inl i) =
      -(ω₁ * ∑ j, f (Sum.inl j)) - ω₃ * ∑ j, f (Sum.inr j) := by
  have h : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  fin_cases i <;>
    simp [Net.op, triangleNet, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, triangleX,
      triangleY] <;> grind

theorem triangleNet_op_inr (f : Fin 3 ⊕ Fin 3 → ℝ) (i : Fin 3) :
    (triangleNet h₁ h₂ h₃).op f (Sum.inr i) =
      -(ω₃ * ∑ j, f (Sum.inl j)) - ω₂ * ∑ j, f (Sum.inr j) := by
  have h : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  fin_cases i <;>
    simp [Net.op, triangleNet, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, triangleX,
      triangleY] <;> grind

/-- The net is stationary for all weights. -/
theorem triangleNet_stationary : (triangleNet h₁ h₂ h₃).Stationary := by
  intro k v
  rcases v with i | i
  · rw [triangleNet_op_inl]
    fin_cases k <;> simp [triangleNet, Fin.sum_univ_three, triangleX, triangleY] <;> grind
  · rw [triangleNet_op_inr]
    fin_cases k <;> simp [triangleNet, Fin.sum_univ_three, triangleX, triangleY] <;> grind

theorem triangleNet_form (f : Fin 3 ⊕ Fin 3 → ℝ) : (triangleNet h₁ h₂ h₃).form f =
    -(ω₁ * (∑ j, f (Sum.inl j)) ^ 2 + 2 * ω₃ * (∑ j, f (Sum.inl j)) * (∑ j, f (Sum.inr j))
      + ω₂ * (∑ j, f (Sum.inr j)) ^ 2) := by
  simp only [Net.form, Fintype.sum_sum_type, triangleNet_op_inl, triangleNet_op_inr, ← sum_mul]
  ring

/-- **A stationary net with the two-piece property for which Yau's equality fails.** -/
theorem triangleNet_indexOne_iff (h : 0 < ω₁) :
    (triangleNet h₁ h₂ h₃).IndexOne ↔ ω₁ * ω₂ ≤ ω₃ ^ 2 := by
  constructor
  · rintro ⟨l, hl⟩
    by_contra! hlt
    set A := ∑ j, l (Sum.inl j) with hA
    set B := ∑ j, l (Sum.inr j) with hB
    -- a function constant on both triangles, orthogonal to `l`
    have key : ∀ x y : ℝ, x * A + y * B = 0 → (x ≠ 0 ∨ y ≠ 0) → False := by
      intro x y hxy hne
      have h0 := hl (Sum.elim (fun _ => x) fun _ => y) (by
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← sum_mul]
        rw [← hA, ← hB]
        linarith)
      rw [triangleNet_form] at h0
      simp only [Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat] at h0
      have hpos : 0 < ω₁ * (ω₁ * x ^ 2 + 2 * ω₃ * x * y + ω₂ * y ^ 2) := by
        have e : ω₁ * (ω₁ * x ^ 2 + 2 * ω₃ * x * y + ω₂ * y ^ 2) =
            (ω₁ * x + ω₃ * y) ^ 2 + (ω₁ * ω₂ - ω₃ ^ 2) * y ^ 2 := by ring
        rw [e]
        rcases eq_or_ne y 0 with rfl | hy
        · have hx : x ≠ 0 := by simpa using hne
          have : 0 < (ω₁ * x) ^ 2 := by positivity
          simpa using this
        · have : 0 < (ω₁ * ω₂ - ω₃ ^ 2) * y ^ 2 := mul_pos (sub_pos.2 hlt) (by positivity)
          nlinarith [sq_nonneg (ω₁ * x + ω₃ * y)]
      have := pos_of_mul_pos_right hpos h.le
      nlinarith
    rcases eq_or_ne A 0 with hA0 | hA0
    · exact key 1 0 (by simp [hA0]) (Or.inl one_ne_zero)
    · exact key B (-A) (by ring) (Or.inr (neg_ne_zero.2 hA0))
  · intro hle
    refine ⟨Sum.elim (fun _ => ω₁) fun _ => ω₃, fun f hf => ?_⟩
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← mul_sum] at hf
    rw [triangleNet_form]
    set P := ∑ j, f (Sum.inl j)
    set Q := ∑ j, f (Sum.inr j)
    have e : ω₁ * -(ω₁ * P ^ 2 + 2 * ω₃ * P * Q + ω₂ * Q ^ 2) = (ω₃ ^ 2 - ω₁ * ω₂) * Q ^ 2 := by
      linear_combination -(ω₁ * P + ω₃ * Q) * hf
    have : 0 ≤ ω₁ * -(ω₁ * P ^ 2 + 2 * ω₃ * P * Q + ω₂ * Q ^ 2) := by
      rw [e]
      exact mul_nonneg (sub_nonneg.2 hle) (sq_nonneg _)
    exact nonneg_of_mul_nonneg_right this h

end Triangles

end YauFirstEigenvalue.PolyhedralNets
