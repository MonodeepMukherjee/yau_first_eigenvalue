/-
Copyright (c) 2026 Monodeep Mukherjee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import YauFirstEigenvalue.Submanifold.SimonsTensor
public import YauFirstEigenvalue.Submanifold.JacobiOperator

/-!
# The Frölicher–Nijenhuis bracket on `Ω¹(Σ, TΣ)`

For vector-valued 1-forms `K, L ∈ Ω¹(Σ, TΣ) = Γ(End TΣ)` and the (torsion-free) Levi-Civita
connection `∇`, the Frölicher–Nijenhuis bracket is the vector-valued 2-form

`[K, L](X, Y) = (∇_{KX} L)Y - (∇_{KY} L)X + (∇_{LX} K)Y - (∇_{LY} K)X`
`             - K((∇_X L)Y - (∇_Y L)X) - L((∇_X K)Y - (∇_Y K)X)`

(expanding the Lie brackets in the invariant formula with `[U, V] = ∇_U V - ∇_V U`). As in
`SimonsTensor`, everything is stated on the 1-jet of `K` at a point in an orthonormal frame
(`EndJet`): the values `Kⁱⱼ` and `(∇_{eₖ} K)ⁱⱼ`.

**Proved.**
* `fn_symm`, `fn_skew`: graded symmetry `[K, L] = [L, K]` and skew-symmetry in `(X, Y)`.
* `fn_id_left`, `fn_id_right`: `[Id, K] = 0`.
* `fn_self_eq_two_nijenhuis`, `nijenhuis_of_parallel`: `[K, K] = 2 N_K` and `N_J = 0` when
  `∇J = 0`.
* `fn_add_right`, `fn_smul_right`: additivity and the Leibniz rule
  `[K, φM] = φ[K, M] + dφ ∧_K M` (`fnWedge`).
* `SimonsJet.fn_bracket_weingarten_codazzi`: Codazzi cancels the trailing terms,
  `½[A, A](X, Y) = (∇_{AX} A)Y - (∇_{AY} A)X`; `[A, A] = 0` if `A = 0` or `∇A = 0`.
* `nijNormSq_le`, `SimonsJet.fn_simons_coupling`: for Codazzi `K`, `|N_K|² ≤ 4|K|²|∇K|²`; on a
  minimal hypersurface, with Simons' identity,
  `|½[A, A]|² ≤ 2|A|² (Δ|A|² - 2(n - |A|²)|A|²)`.
* `SimonsJet.fn_bracket_shape_hessian`: for the Hessian endomorphism `H_f` (Ricci identity
  `(∇_X H_f)Y - (∇_Y H_f)X = R(X, Y)∇f`, `R` from the Gauss equation),
  `[A, H_f](X, Y) = (∇_{AX} H_f)Y - (∇_{AY} H_f)X + (∇_{H_f X} A)Y - (∇_{H_f Y} A)X
  - A(R(X, Y)∇f)`.
* `SimonsJet.fn_bracket_coord`: for `f = xₐ|_Σ`, `H_f = -xₐ Id + νₐ A` (`hess_eq_coordHess`
  checks this against the Gauss–Weingarten jet `FrameJet`) and
  `[A, H_f] = (-dxₐ) ∧_A Id + νₐ[A, A] + dνₐ ∧_A A`.

**Corrections to the task statement.**
* `[A, A]_FN` is linear in `∇A`, while the Simons term `2(n - |A|²)|A|²` is algebraic in `A`:
  no trace of `[A, A]` equals it (at a point with `∇A = 0` the bracket vanishes while the term
  need not). The true link is the inequality `fn_simons_coupling` above, and the dichotomy
  `fn_parallel_simons_dichotomy` (`∇A ≡ 0` ⇒ `[A, A] = 0` and `(n - |A|²)|A|² = 0`).
* The bracket is not `C^∞`-linear, so `[A, xₐ Id - νₐ A]` picks up the wedge terms of
  `fn_smul_right`; the sign is that of `H_{xₐ} = -xₐ Id + νₐ A`.
* `[A, H_f]` involves only `f` on `Σ`, while the coupling defect `|∇(∂_ν u) - A∇f|²` involves
  the harmonic extension `u` off `Σ`, so no pointwise bound of the second by the first holds in
  general. `fn_gap_closure_conditional` records exactly what such a bound would give: **if**
  the improved Reilly inequality `nE - D ≤ λ₁E` and the comparison `D ≤ c‖[A, H_f]‖²E` held,
  then `λ₁ ≥ max(n/2, n - c‖[A, H_f]‖²)`, and `λ₁ = n` when the torsion vanishes. Both are
  hypotheses: proving them would prove Yau's conjecture. Its conclusion has the shape of the
  rigidity input `h_rigidity_to_n` of `unified_yau_spectral_sandwich`
  (`Inequalities/SpectralSandwich`). `ChoiWang/GapRecovery.lean` does not exist here.
-/

@[expose] public section

namespace YauFirstEigenvalue.Submanifold

open Finset

variable {n : ℕ}

/-- 1-jet at a point of an endomorphism field `K ∈ Ω¹(Σ, TΣ)` in an orthonormal frame:
`e i j = ⟨K eⱼ, eᵢ⟩` and `d k i j = ⟨(∇_{eₖ} K) eⱼ, eᵢ⟩`. -/
structure EndJet (n : ℕ) where
  e : Fin n → Fin n → ℝ
  d : Fin n → Fin n → Fin n → ℝ

namespace EndJet

/-- The identity endomorphism, which is parallel. -/
def id : EndJet n := ⟨δ, fun _ _ _ => 0⟩

/-- Sum of endomorphism fields. -/
def add (K L : EndJet n) : EndJet n :=
  ⟨fun i j => K.e i j + L.e i j, fun k i j => K.d k i j + L.d k i j⟩

/-- `φ K` for a function with value `φ` and differential `dφ` at the point (Leibniz rule). -/
def smul (K : EndJet n) (φ : ℝ) (dφ : Fin n → ℝ) : EndJet n :=
  ⟨fun i j => φ * K.e i j, fun k i j => dφ k * K.e i j + φ * K.d k i j⟩

/-- Codazzi symmetry `(∇_X K)Y = (∇_Y K)X`. -/
def IsCodazzi (K : EndJet n) : Prop := ∀ a i b, K.d a i b = K.d b i a

/-- `∇K = 0` at the point. -/
def IsParallel (K : EndJet n) : Prop := ∀ k i j, K.d k i j = 0

end EndJet

/-- The Frölicher–Nijenhuis bracket `⟨[K, L](eₐ, e_b), eᵢ⟩` (torsion-free connection formula). -/
def fnBracket (K L : EndJet n) (a b i : Fin n) : ℝ :=
  ∑ k, (K.e k a * L.d k i b - K.e k b * L.d k i a + (L.e k a * K.d k i b - L.e k b * K.d k i a)
    - K.e i k * (L.d a k b - L.d b k a) - L.e i k * (K.d a k b - K.d b k a))

/-- **Graded symmetry** of the bracket on vector-valued 1-forms: `[K, L] = [L, K]`. -/
theorem fn_symm (K L : EndJet n) (a b i : Fin n) : fnBracket K L a b i = fnBracket L K a b i :=
  sum_congr rfl fun _ _ => by ring

/-- `[K, L]` is a 2-form: skew in `(X, Y)`. -/
theorem fn_skew (K L : EndJet n) (a b i : Fin n) :
    fnBracket K L b a i = -fnBracket K L a b i := by
  unfold fnBracket
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- `[Id, K] = 0`. -/
theorem fn_id_left (K : EndJet n) (a b i : Fin n) : fnBracket EndJet.id K a b i = 0 := by
  simp [fnBracket, EndJet.id, δ, sum_sub_distrib, ite_mul]

/-- `[K, Id] = 0`. -/
theorem fn_id_right (K : EndJet n) (a b i : Fin n) : fnBracket K EndJet.id a b i = 0 := by
  rw [fn_symm, fn_id_left]

/-- Nijenhuis torsion `N_K(X, Y) = (∇_{KX} K)Y - (∇_{KY} K)X - K((∇_X K)Y - (∇_Y K)X)`. -/
def nijenhuis (K : EndJet n) (a b i : Fin n) : ℝ :=
  ∑ k, (K.e k a * K.d k i b - K.e k b * K.d k i a - K.e i k * (K.d a k b - K.d b k a))

theorem fn_self_eq_two_nijenhuis (K : EndJet n) (a b i : Fin n) :
    fnBracket K K a b i = 2 * nijenhuis K a b i := by
  unfold fnBracket nijenhuis
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- `N_K = ½[K, K]`. -/
theorem nijenhuis_eq_half_fn (K : EndJet n) (a b i : Fin n) :
    nijenhuis K a b i = (1 / 2) * fnBracket K K a b i := by
  rw [fn_self_eq_two_nijenhuis]; ring

/-- `N_J = 0` for a parallel (Kähler-like) `J`. -/
theorem nijenhuis_of_parallel (K : EndJet n) (hK : K.IsParallel) (a b i : Fin n) :
    nijenhuis K a b i = 0 := by
  unfold EndJet.IsParallel at hK
  simp [nijenhuis, hK]

theorem fn_self_of_parallel (K : EndJet n) (hK : K.IsParallel) (a b i : Fin n) :
    fnBracket K K a b i = 0 := by
  rw [fn_self_eq_two_nijenhuis, nijenhuis_of_parallel K hK, mul_zero]

/-- For a Codazzi tensor the trailing terms of `N_K` cancel. -/
theorem nijenhuis_codazzi (K : EndJet n) (hK : K.IsCodazzi) (a b i : Fin n) :
    nijenhuis K a b i = ∑ k, (K.e k a * K.d k i b - K.e k b * K.d k i a) :=
  sum_congr rfl fun k _ => by rw [hK a k b]; ring

theorem fn_add_right (K L M : EndJet n) (a b i : Fin n) :
    fnBracket K (L.add M) a b i = fnBracket K L a b i + fnBracket K M a b i := by
  unfold fnBracket
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by simp only [EndJet.add]; ring

/-- The wedge term `dφ ∧_K M` of the Leibniz rule:
`dφ(KX) MY - dφ(KY) MX - dφ(X) KMY + dφ(Y) KMX`. -/
def fnWedge (K M : EndJet n) (dφ : Fin n → ℝ) (a b i : Fin n) : ℝ :=
  ∑ k, (K.e k a * dφ k * M.e i b - K.e k b * dφ k * M.e i a
    - dφ a * (K.e i k * M.e k b) + dφ b * (K.e i k * M.e k a))

/-- **Leibniz rule**: `[K, φM] = φ[K, M] + dφ ∧_K M`. -/
theorem fn_smul_right (K M : EndJet n) (φ : ℝ) (dφ : Fin n → ℝ) (a b i : Fin n) :
    fnBracket K (M.smul φ dφ) a b i = φ * fnBracket K M a b i + fnWedge K M dφ a b i := by
  unfold fnBracket fnWedge
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by simp only [EndJet.smul]; ring

/-! ### Norms -/

/-- `|K|² = ∑ₐ ∑ₖ (Kᵏₐ)²`. -/
def colNormSq (K : EndJet n) : ℝ := ∑ a, ∑ k, K.e k a ^ 2

/-- `|∇K|² = ∑ (∇ₖK)ⁱ_b²`. -/
def covNormSq (K : EndJet n) : ℝ := ∑ b, ∑ i, ∑ k, K.d k i b ^ 2

/-- `|N_K|²`. -/
def nijNormSq (K : EndJet n) : ℝ := ∑ a, ∑ b, ∑ i, nijenhuis K a b i ^ 2

/-- `⟨(∇_{K eₐ} K) e_b, eᵢ⟩`. -/
def nijPart (K : EndJet n) (a b i : Fin n) : ℝ := ∑ k, K.e k a * K.d k i b

/-- **Torsion bound.** For a Codazzi tensor, `|N_K|² ≤ 4 |K|² |∇K|²` (Cauchy–Schwarz). -/
theorem nijNormSq_le (K : EndJet n) (hK : K.IsCodazzi) :
    nijNormSq K ≤ 4 * colNormSq K * covNormSq K := by
  have hN : ∀ a b i, nijenhuis K a b i = nijPart K a b i - nijPart K b a i := fun a b i => by
    rw [nijenhuis_codazzi K hK, sum_sub_distrib]; rfl
  have hpt : ∀ a b i, nijenhuis K a b i ^ 2 ≤
      2 * nijPart K a b i ^ 2 + 2 * nijPart K b a i ^ 2 := fun a b i => by
    rw [hN]; nlinarith [sq_nonneg (nijPart K a b i + nijPart K b a i)]
  have hswap : ∑ a, ∑ b, ∑ i, nijPart K b a i ^ 2 = ∑ a, ∑ b, ∑ i, nijPart K a b i ^ 2 :=
    sum_comm
  have hU : ∑ a, ∑ b, ∑ i, nijPart K a b i ^ 2 ≤ colNormSq K * covNormSq K := by
    calc ∑ a, ∑ b, ∑ i, nijPart K a b i ^ 2
        ≤ ∑ a, ∑ b, ∑ i, (∑ k, K.e k a ^ 2) * ∑ k, K.d k i b ^ 2 :=
          sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun i _ =>
            sum_mul_sq_le_sq_mul_sq _ _ _
      _ = colNormSq K * covNormSq K := by
          rw [colNormSq, sum_mul]
          refine sum_congr rfl fun a _ => ?_
          rw [covNormSq, mul_sum]
          refine sum_congr rfl fun b _ => ?_
          rw [mul_sum]
  calc nijNormSq K
      ≤ ∑ a, ∑ b, ∑ i, (2 * nijPart K a b i ^ 2 + 2 * nijPart K b a i ^ 2) :=
        sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun i _ => hpt a b i
    _ = 2 * ∑ a, ∑ b, ∑ i, nijPart K a b i ^ 2 + 2 * ∑ a, ∑ b, ∑ i, nijPart K b a i ^ 2 := by
        simp only [sum_add_distrib, mul_sum]
    _ ≤ 4 * colNormSq K * covNormSq K := by rw [hswap]; linarith

/-! ### The Weingarten operator -/

namespace SimonsJet

variable (J : SimonsJet n)

/-- The Weingarten operator `A` with `(∇_{eₖ} A)ⁱⱼ = hᵢⱼ,ₖ`. -/
def shape : EndJet n := ⟨J.h, fun k i j => J.h1 i j k⟩

theorem shape_codazzi : J.shape.IsCodazzi := fun a i b => J.codazzi i b a

/-- **Codazzi cancellation**: `½[A, A](X, Y) = (∇_{AX} A)Y - (∇_{AY} A)X`. -/
theorem fn_bracket_weingarten_codazzi (a b i : Fin n) :
    (1 / 2) * fnBracket J.shape J.shape a b i =
      ∑ k, (J.h k a * J.h1 i b k - J.h k b * J.h1 i a k) := by
  rw [← nijenhuis_eq_half_fn, nijenhuis_codazzi _ J.shape_codazzi]; rfl

/-- `[A, A] = 0` on a totally geodesic equator (`A = 0`). -/
theorem fn_weingarten_totally_geodesic (h0 : ∀ i j, J.h i j = 0) (a b i : Fin n) :
    fnBracket J.shape J.shape a b i = 0 := by
  simpa [h0] using J.fn_bracket_weingarten_codazzi a b i

/-- `[A, A] = 0` when `∇A = 0` (Clifford hypersurfaces). -/
theorem fn_weingarten_parallel (h0 : ∀ i j k, J.h1 i j k = 0) (a b i : Fin n) :
    fnBracket J.shape J.shape a b i = 0 :=
  fn_self_of_parallel _ (fun k i j => h0 i j k) a b i

theorem shape_colNormSq : colNormSq J.shape = normSq J.h := by
  simp only [colNormSq, shape, normSq, sq]
  exact sum_comm

theorem shape_covNormSq : covNormSq J.shape = J.gradASq := by
  simp only [covNormSq, shape, gradASq]
  exact sum_comm

/-- **Frölicher–Nijenhuis–Simons coupling.** On a minimal hypersurface of `Sⁿ⁺¹`,
`|½[A, A]|² ≤ 4|A|²|∇A|² = 2|A|² (Δ|A|² - 2(n - |A|²)|A|²)`. -/
theorem fn_simons_coupling (hmin : trace J.h = 0) (hHess : ∀ i j, J.hessH i j = 0) :
    nijNormSq J.shape ≤
      2 * normSq J.h * (J.lapNormSq - 2 * ((n : ℝ) - normSq J.h) * normSq J.h) := by
  have hb := nijNormSq_le J.shape J.shape_codazzi
  rw [shape_colNormSq, shape_covNormSq] at hb
  rw [J.simons_identity hmin hHess]
  linarith

/-- If `∇A = 0` near the point (so `Δ|A|² = 0`), then `[A, A] = 0` and Simons gives
`(n - |A|²)|A|² = 0`, i.e. `|A|² ∈ {0, n}`. -/
theorem fn_parallel_simons_dichotomy (hmin : trace J.h = 0) (hHess : ∀ i j, J.hessH i j = 0)
    (h0 : ∀ i j k, J.h1 i j k = 0) (hlap : J.lapNormSq = 0) :
    (∀ a b i, fnBracket J.shape J.shape a b i = 0) ∧
      ((n : ℝ) - normSq J.h) * normSq J.h = 0 := by
  refine ⟨J.fn_weingarten_parallel h0, ?_⟩
  have hS := J.simons_identity hmin hHess
  have hg : J.gradASq = 0 := by simp [gradASq, h0]
  rw [hlap, hg] at hS
  linarith

/-! ### Hessian endomorphisms -/

/-- `⟨R(eₐ, e_b) v, eᵢ⟩` with the Gauss curvature tensor of `Σ ⊂ Sⁿ⁺¹`. -/
def curvApply (a b : Fin n) (v : Fin n → ℝ) (i : Fin n) : ℝ := ∑ m, gaussR J.h i m a b * v m

end SimonsJet

/-- 1-jet at a point of the Hessian endomorphism `H_f(X) = ∇_X ∇f` of a function on `Σ`, with
the Ricci identity `(∇_X H_f)Y - (∇_Y H_f)X = R(X, Y)∇f`. -/
structure HessJet (J : SimonsJet n) where
  grad : Fin n → ℝ
  hess : Fin n → Fin n → ℝ
  /-- `d3 k i j = ⟨(∇_{eₖ} H_f) eⱼ, eᵢ⟩`. -/
  d3 : Fin n → Fin n → Fin n → ℝ
  hess_symm : ∀ i j, hess i j = hess j i
  ricci : ∀ a i b, d3 a i b - d3 b i a = J.curvApply a b grad i

namespace HessJet

variable {J : SimonsJet n}

/-- `H_f` as a vector-valued 1-form. -/
def toEndJet (F : HessJet J) : EndJet n := ⟨F.hess, F.d3⟩

end HessJet

namespace SimonsJet

variable (J : SimonsJet n)

/-- **FN–Hessian–Weingarten identity**: `[A, H_f](X, Y) = (∇_{AX} H_f)Y - (∇_{AY} H_f)X
+ (∇_{H_f X} A)Y - (∇_{H_f Y} A)X - A(R(X, Y)∇f)`. -/
theorem fn_bracket_shape_hessian (F : HessJet J) (a b i : Fin n) :
    fnBracket J.shape F.toEndJet a b i =
      ∑ k, (J.h k a * F.d3 k i b - J.h k b * F.d3 k i a)
        + ∑ k, (F.hess k a * J.h1 i b k - F.hess k b * J.h1 i a k)
        - ∑ k, J.h i k * J.curvApply a b F.grad k := by
  unfold fnBracket
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [shape, HessJet.toEndJet]
  rw [← F.ricci a k b, J.codazzi k b a]
  ring

/-- Hessian endomorphism of a coordinate `f = xₐ|_Σ`: `H_f = -xₐ Id + νₐ A`, with
`∇H_f = -dxₐ ⊗ Id + dνₐ ⊗ A + νₐ ∇A`. -/
def coordHess (x ν : ℝ) (dx dν : Fin n → ℝ) : EndJet n :=
  (EndJet.id.smul (-x) fun k => -dx k).add (J.shape.smul ν dν)

theorem coordHess_e (x ν : ℝ) (dx dν : Fin n → ℝ) (i j : Fin n) :
    (J.coordHess x ν dx dν).e i j = -x * δ i j + ν * J.h i j := rfl

/-- **FN bracket with a coordinate Hessian**:
`[A, -xₐ Id + νₐ A] = (-dxₐ) ∧_A Id + νₐ [A, A] + dνₐ ∧_A A`. -/
theorem fn_bracket_coord (x ν : ℝ) (dx dν : Fin n → ℝ) (a b i : Fin n) :
    fnBracket J.shape (J.coordHess x ν dx dν) a b i =
      fnWedge J.shape EndJet.id (fun k => -dx k) a b i + ν * fnBracket J.shape J.shape a b i
        + fnWedge J.shape J.shape dν a b i := by
  rw [coordHess, fn_add_right, fn_smul_right, fn_smul_right, fn_id_right]
  ring

end SimonsJet

/-- The Hessian of `⟨x, a⟩` from the Gauss–Weingarten jet is `-xₐ Id + νₐ A`. -/
theorem FrameJet.hess_eq_coordHess (F : FrameJet n) (J : SimonsJet n) (hh : J.h = F.h)
    (i j : Fin n) : F.d2x i j = (J.coordHess F.xa F.nua F.dx F.dnu).e i j := by
  rw [SimonsJet.coordHess_e, F.d2x_eq, F.gw_e, hh]
  ring

/-! ### Conditional gap closure -/

/-- **Conditional `n/2 → n` closure.** `D` is the tangential–normal coupling defect and `T` the
`L²` Frölicher–Nijenhuis torsion `‖[A, H_f]‖²`. If the improved Reilly inequality
`nE - D ≤ λ₁E` and the comparison `D ≤ cTE` hold (both **assumed**, not proved), then
`λ₁ ≥ max(n/2, n - cT)`, and `λ₁ = n` when `T = 0`. -/
theorem fn_gap_closure_conditional (n : ℕ) (lam E D T c : ℝ) (hE : 0 < E)
    (hcw : (n : ℝ) / 2 ≤ lam) (h_upper : lam ≤ n)
    (h_improved : (n : ℝ) * E - D ≤ lam * E) (h_defect : D ≤ c * T * E) :
    max ((n : ℝ) / 2) (n - c * T) ≤ lam ∧ (T = 0 → lam = n) := by
  have h1 : (n - c * T) * E ≤ lam * E := by nlinarith
  have h2 : (n : ℝ) - c * T ≤ lam := le_of_mul_le_mul_right h1 hE
  refine ⟨max_le hcw h2, fun hT => ?_⟩
  rw [hT, mul_zero, sub_zero] at h2
  linarith

end YauFirstEigenvalue.Submanifold
