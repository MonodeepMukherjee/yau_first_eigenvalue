/-
Copyright (c) 2026 Monodeep Mukherjee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import YauFirstEigenvalue.ChoiWang.ReillyBochner
public import YauFirstEigenvalue.Submanifold.JacobiOperator
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Bakry–Émery `Γ₂` calculus, Lichnerowicz–Obata bounds and coordinate drifts

## Operator layer (no hypotheses on `L` beyond those stated)
For any operator `L` on functions `X → ℝ`:
* `carre L u v = ½(L(uv) - u Lv - v Lu)` (carré du champ `Γ`), symmetric (`carre_symm`);
* `gamma2 L u v = ½(L Γ(u,v) - Γ(u, Lv) - Γ(Lu, v))`, symmetric (`gamma2_symm`);
* the drift `L_f u = L u - Γ(f, u)` (`drift`). If `Γ(f, ·)` is a derivation (true for diffusions),
  then `Γ_{L_f} = Γ_L` (`carre_drift`), and if `L` is additive
  `Γ₂^{L_f}(u) = Γ₂(u) - ½Γ(f, Γ(u)) + Γ(u, Γ(f, u))` (`gamma2_drift`).

## Frame layer
In an orthonormal frame at a point, with `Γ₂(u) = |Hess u|² + Ric(∇u, ∇u)` (pointwise Bochner)
and the two first-order product rules as hypotheses, `bochner_bakry_emery` proves
`Γ₂,f(u) = |Hess u|² + (Ric + Hess f)(∇u, ∇u)`.
For minimal `Σⁿ ⊂ Sⁿ⁺¹` the Gauss equation (`SimonsTensor.gaussR`) gives
`Ric(X,X) = (n-1)|X|² - |AX|² ≥ (n-1-|A|²)|X|²` (`ric_minimal`, `ric_lower`), hence
`CD(n-1-κ, n)` when `|A|² ≤ κ` (`cd_minimal`), and `CD(ρ, N)` for drifts with `N > n`
(`cd_weighted`).

## Integrated layer
* `bakry_emery_lichnerowicz`: `CD(ρ, N)` with `N > 1`, `∫Γ₂ = ∫(Lu)²`, `∫Γ = λ∫u²` gives
  `λ ≥ Nρ/(N-1)`. For minimal `Σ` with `|A|² ≤ κ`: `λ₁ ≥ n(n-1-κ)/(n-1)` (`lichnerowicz_minimal`).
* `obata_integral_identity`: `∫|Hess u + (λ/n)u g|² - ∫|A∇u|² = ((n-1)/n) λ (λ-n) ∫u²`, so
  `λ = n ⇔ ∫|Hess° u|² = ∫|A∇u|²` (`lambda_eq_n_iff_balance`), and
  `obata_saturation_iff`: `λ = n` with both defects vanishing a.e. iff
  `Hess u + u g = 0` and `A∇u = 0` a.e.
* `coord_hess_defect`: for the coordinate `xₐ`, `Hess xₐ + xₐ g = νₐ A` (from `FrameJet`), so
  `xₐ` saturates the Hessian condition iff `νₐ A = 0`. **`λ = n` does not force saturation**
  (Clifford torus): the balance identity is the exact statement.

## Coordinate drift
For `w = 1 + ε xₐ`, `f = -log w`: `Hess f = (ε/w)(xₐ g - νₐ A) + (ε²/w²) dxₐ ⊗ dxₐ`
(`drift_hess_coord`; the chain rule for `-log` is the definition `negLogHess`). In `CD(·, N)` the
`ε²` gain is reduced by `|∇f·X|²/(N-n)` (`drift_effective_curvature`). This does **not** close
`n/2 → n`; the Bakry–Émery bound beats Choi–Wang only when `κ < (n-1)/2`
(`lichnerowicz_beats_choi_wang_iff`). Integration by parts and the pointwise Bochner formula are
hypotheses throughout.
-/

@[expose] public section

namespace YauFirstEigenvalue.Inequalities.BakryEmery

open Finset MeasureTheory
open YauFirstEigenvalue.Submanifold (δ trace normSq msq gaussR ricci_contraction FrameJet)

/-! ### Operator layer -/

section Operator

variable {X : Type*} (L : (X → ℝ) → X → ℝ)

/-- Carré du champ `Γ(u, v) = ½(L(uv) - u Lv - v Lu)`. -/
noncomputable def carre (u v : X → ℝ) : X → ℝ :=
  fun p => (L (u * v) p - u p * L v p - v p * L u p) / 2

/-- Iterated carré du champ `Γ₂(u, v) = ½(L Γ(u,v) - Γ(u, Lv) - Γ(Lu, v))`. -/
noncomputable def gamma2 (u v : X → ℝ) : X → ℝ :=
  fun p => (L (carre L u v) p - carre L u (L v) p - carre L (L u) v p) / 2

/-- Drift operator `L_f u = L u - Γ(f, u)` (for `L = Δ`: `Δ_f u = Δu - ⟨∇f, ∇u⟩`). -/
noncomputable def drift (f : X → ℝ) : (X → ℝ) → X → ℝ :=
  fun u => L u - carre L f u

theorem carre_symm (u v : X → ℝ) : carre L u v = carre L v u := by
  funext p; simp only [carre, mul_comm u v]; ring

theorem gamma2_symm (u v : X → ℝ) : gamma2 L u v = gamma2 L v u := by
  funext p; unfold gamma2
  rw [carre_symm L u v, carre_symm L u (L v), carre_symm L (L u) v]; ring

/-- `Γ` is additive in its second slot when `L` is. -/
theorem carre_sub_right (hL : ∀ a b, L (a - b) = L a - L b) (u v w : X → ℝ) :
    carre L u (v - w) = carre L u v - carre L u w := by
  funext p; simp only [carre, Pi.sub_apply, mul_sub, hL]; ring

/-- If `Γ(f, ·)` obeys the Leibniz rule (diffusion), the drift does not change `Γ`. -/
theorem carre_drift (f : X → ℝ)
    (hf : ∀ u v, carre L f (u * v) = u * carre L f v + v * carre L f u) (u v : X → ℝ) :
    carre (drift L f) u v = carre L u v := by
  funext p
  have h := congrFun (hf u v) p
  simp only [Pi.add_apply, Pi.mul_apply] at h
  change (drift L f (u * v) p - u p * drift L f v p - v p * drift L f u p) / 2 =
    (L (u * v) p - u p * L v p - v p * L u p) / 2
  simp only [drift, Pi.sub_apply]
  rw [h]; ring

/-- **Drift formula for `Γ₂`.** `Γ₂^{L_f}(u) = Γ₂(u) - ½Γ(f, Γ(u)) + Γ(u, Γ(f, u))`. -/
theorem gamma2_drift (f : X → ℝ) (hL : ∀ a b, L (a - b) = L a - L b)
    (hf : ∀ u v, carre L f (u * v) = u * carre L f v + v * carre L f u) (u : X → ℝ) (p : X) :
    gamma2 (drift L f) u u p =
      gamma2 L u u p - carre L f (carre L u u) p / 2 + carre L u (carre L f u) p := by
  have hc : carre (drift L f) = carre L := funext fun a => funext fun b => carre_drift L f hf a b
  have hs : carre L u (drift L f u) = carre L u (L u) - carre L u (carre L f u) :=
    carre_sub_right L hL u _ _
  change (drift L f (carre (drift L f) u u) p - carre (drift L f) u (drift L f u) p -
    carre (drift L f) (drift L f u) u p) / 2 = _
  rw [hc, carre_symm L (drift L f u) u, hs]
  simp only [drift, gamma2, Pi.sub_apply]
  rw [carre_symm L (L u) u]; ring

end Operator

/-! ### Frame layer -/

section Frame

variable {n : ℕ}

/-- Euclidean inner product in the frame. -/
def dot (x y : Fin n → ℝ) : ℝ := ∑ i, x i * y i

/-- Bilinear form `B(x, y)` in the frame. -/
def bil (B : Fin n → Fin n → ℝ) (x y : Fin n → ℝ) : ℝ := ∑ i, ∑ j, B i j * x i * y j

/-- `A X` in the frame. -/
def Av (h : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : Fin n → ℝ := fun i => ∑ j, h i j * x j

/-- Ricci tensor from the Gauss equation in `Sⁿ⁺¹`. -/
def ricGauss (h : Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ := fun i j => ∑ k, gaussR h i k j k

theorem dot_self_nonneg (x : Fin n → ℝ) : 0 ≤ dot x x :=
  sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem dot_self_eq_zero (x : Fin n → ℝ) : dot x x = 0 ↔ ∀ i, x i = 0 := by
  unfold dot
  rw [sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (x i)]
  simp

theorem normSq_nonneg (H : Fin n → Fin n → ℝ) : 0 ≤ normSq H :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => mul_self_nonneg (H i j)

theorem normSq_eq_zero (H : Fin n → Fin n → ℝ) : normSq H = 0 ↔ ∀ i j, H i j = 0 := by
  unfold normSq
  rw [sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg fun j _ => mul_self_nonneg (H i j)]
  simp only [mem_univ, true_implies]
  refine forall_congr' fun i => ?_
  rw [sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (H i j)]
  simp

theorem bil_symm {B : Fin n → Fin n → ℝ} (hB : ∀ i j, B i j = B j i) (x y : Fin n → ℝ) :
    bil B x y = bil B y x := by
  unfold bil; rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hB]; ring

theorem bil_add (B C : Fin n → Fin n → ℝ) (x y : Fin n → ℝ) :
    bil (fun i j => B i j + C i j) x y = bil B x y + bil C x y := by
  simp only [bil, add_mul, sum_add_distrib]

theorem bil_delta (x : Fin n → ℝ) : bil (fun i j => δ i j) x x = dot x x := by
  simp [bil, dot, δ, ite_mul]

theorem bil_outer (a x : Fin n → ℝ) : bil (fun i j => a i * a j) x x = dot a x ^ 2 := by
  simp only [bil, dot, sq, sum_mul, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

/-- **Bochner–Bakry–Émery identity.** Pointwise Bochner `Γ₂(u) = |Hess u|² + Ric(∇u,∇u)` and the
product rules `Γ(f, Γ(u)) = 2 Hess u(∇u, ∇f)`, `Γ(u, Γ(f,u)) = Hess f(∇u,∇u) + Hess u(∇f,∇u)`
give `Γ₂,f(u) = |Hess u|² + (Ric + Hess f)(∇u, ∇u)`. -/
theorem bochner_bakry_emery {X : Type*} (L : (X → ℝ) → X → ℝ) (f u : X → ℝ)
    (hL : ∀ a b, L (a - b) = L a - L b)
    (hf : ∀ a b, carre L f (a * b) = a * carre L f b + b * carre L f a) (p : X)
    (H Hf Ric : Fin n → Fin n → ℝ) (gu gf : Fin n → ℝ) (hH : ∀ i j, H i j = H j i)
    (h_bochner : gamma2 L u u p = normSq H + bil Ric gu gu)
    (h_grad_carre : carre L f (carre L u u) p = 2 * bil H gu gf)
    (h_grad_drift : carre L u (carre L f u) p = bil Hf gu gu + bil H gf gu) :
    gamma2 (drift L f) u u p = normSq H + bil (fun i j => Ric i j + Hf i j) gu gu := by
  rw [gamma2_drift L f hL hf u p, h_bochner, h_grad_carre, h_grad_drift, bil_symm hH gf gu,
    bil_add]
  ring

/-- `|A X|² ≤ |A|² |X|²` (Cauchy–Schwarz row by row). -/
theorem norm_Av_le (h : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    dot (Av h x) (Av h x) ≤ normSq h * dot x x := by
  unfold dot Av normSq; rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  have := sum_mul_sq_le_sq_mul_sq univ (h i) x
  simp only [sq] at this; exact this

/-- `∑ (A²)ᵢⱼ Xᵢ Xⱼ = |A X|²` for symmetric `A`. -/
theorem bil_msq (h : Fin n → Fin n → ℝ) (hs : ∀ i j, h i j = h j i) (x : Fin n → ℝ) :
    bil (msq h) x x = dot (Av h x) (Av h x) := by
  calc bil (msq h) x x
      = ∑ i, ∑ k, ∑ j, h k i * x i * (h k j * x j) := by
        refine sum_congr rfl fun i _ => ?_
        simp only [msq, sum_mul]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
        rw [hs i k]; ring
    _ = ∑ k, ∑ i, ∑ j, h k i * x i * (h k j * x j) := Finset.sum_comm
    _ = dot (Av h x) (Av h x) := by
        simp only [dot, Av, sum_mul, mul_sum]
        exact sum_congr rfl fun k _ => Finset.sum_comm

/-- **Gauss–Ricci on minimal `Σⁿ ⊂ Sⁿ⁺¹`.** `Ric(X,X) = (n-1)|X|² - |AX|²`. -/
theorem ric_minimal (h : Fin n → Fin n → ℝ) (hs : ∀ i j, h i j = h j i) (hmin : trace h = 0)
    (x : Fin n → ℝ) :
    bil (ricGauss h) x x = ((n : ℝ) - 1) * dot x x - dot (Av h x) (Av h x) := by
  have hR : ricGauss h = fun i j => ((n : ℝ) - 1) * δ i j + -msq h i j := by
    funext i j; simp only [ricGauss, ricci_contraction, hmin]; ring
  rw [hR, bil_add, ← bil_msq h hs]
  have e1 : bil (fun i j => ((n : ℝ) - 1) * δ i j) x x = ((n : ℝ) - 1) * dot x x := by
    rw [← bil_delta]; simp only [bil, mul_assoc, mul_sum]
  have e2 : bil (fun i j => -msq h i j) x x = -bil (msq h) x x := by
    simp only [bil, neg_mul, sum_neg_distrib]
  rw [e1, e2]; ring

/-- `Ric(X,X) ≥ (n - 1 - |A|²)|X|²` on minimal hypersurfaces of `Sⁿ⁺¹`. -/
theorem ric_lower (h : Fin n → Fin n → ℝ) (hs : ∀ i j, h i j = h j i) (hmin : trace h = 0)
    (x : Fin n → ℝ) : (((n : ℝ) - 1) - normSq h) * dot x x ≤ bil (ricGauss h) x x := by
  rw [ric_minimal h hs hmin]; nlinarith [norm_Av_le h x]

/-- `(tr H)² ≤ n |H|²`. -/
theorem trace_sq_le (H : Fin n → Fin n → ℝ) : trace H ^ 2 ≤ n * normSq H := by
  have h1 := sum_mul_sq_le_sq_mul_sq univ (fun i => H i i) (fun _ => (1 : ℝ))
  have h2 : ∑ i, H i i ^ 2 ≤ normSq H := sum_le_sum fun i _ => by
    have := single_le_sum (f := fun j => H i j * H i j) (fun j _ => mul_self_nonneg _)
      (mem_univ i)
    simpa [sq] using this
  simp only [mul_one, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  unfold trace
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- **`CD(n - 1 - κ, n)` on minimal `Σ`.** -/
theorem cd_minimal (H h : Fin n → Fin n → ℝ) (gu : Fin n → ℝ) (hn : 0 < n)
    (hs : ∀ i j, h i j = h j i) (hmin : trace h = 0) (κ : ℝ) (hκ : normSq h ≤ κ) :
    trace H ^ 2 / n + (((n : ℝ) - 1) - κ) * dot gu gu ≤
      normSq H + bil (ricGauss h) gu gu := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : trace H ^ 2 / n ≤ normSq H := by
    rw [div_le_iff₀ hn']; nlinarith [trace_sq_le H]
  have h2 := ric_lower h hs hmin gu
  nlinarith [dot_self_nonneg gu]

/-- `(a - b)²/N ≤ a²/n + b²/(N - n)` for `0 < n < N`. -/
theorem sq_sub_div_le (a b m N : ℝ) (hm : 0 < m) (hN : m < N) :
    (a - b) ^ 2 / N ≤ a ^ 2 / m + b ^ 2 / (N - m) := by
  have hNm : 0 < N - m := sub_pos.2 hN
  rw [div_add_div _ _ hm.ne' hNm.ne', div_le_div_iff₀ (by linarith) (by positivity)]
  nlinarith [sq_nonneg ((N - m) * a + m * b)]

/-- **Weighted `CD(ρ, N)`, `N > n`.** If `(Ric + Hess f - df⊗df/(N-n))(∇u,∇u) ≥ ρ|∇u|²` then
`Γ₂,f(u) ≥ (Δ_f u)²/N + ρ Γ(u)`, where `Δ_f u = tr Hess u - ⟨∇f, ∇u⟩`. -/
theorem cd_weighted (H Rf : Fin n → Fin n → ℝ) (gu gf : Fin n → ℝ) (N ρ : ℝ) (hn : 0 < n)
    (hN : (n : ℝ) < N)
    (hρ : ρ * dot gu gu ≤ bil Rf gu gu - dot gf gu ^ 2 / (N - n)) :
    (trace H - dot gf gu) ^ 2 / N + ρ * dot gu gu ≤ normSq H + bil Rf gu gu := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : trace H ^ 2 / n ≤ normSq H := by
    rw [div_le_iff₀ hn']; nlinarith [trace_sq_le H]
  have h2 := sq_sub_div_le (trace H) (dot gf gu) n N hn' hN
  linarith

/-- Link to `ChoiWang.reilly_pointwise_identity`: its Cauchy–Schwarz input is `trace_sq_le`. -/
theorem reilly_via_gamma2 (n : ℕ) (hn : 2 ≤ n) (H : Fin (n + 1) → Fin (n + 1) → ℝ) (r : ℝ)
    (h_bochner : trace H ^ 2 - normSq H = n * r) (hr : 0 ≤ r) :
    (n : ℝ) * r ≤ ((n : ℝ) / (n + 1 : ℝ)) * trace H ^ 2 := by
  refine ChoiWang.reilly_pointwise_identity n hn (trace H ^ 2) (normSq H) r h_bochner ?_ hr
  have h := trace_sq_le H
  push_cast at h
  rw [ge_iff_le, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  linarith

end Frame

/-! ### Integrated layer: Lichnerowicz and Obata -/

section Integrated

variable {X : Type*} [MeasurableSpace X]

/-- **Bakry–Émery–Lichnerowicz.** `CD(ρ, N)` pointwise, `∫Γ₂ = ∫(Lu)²`, `∫Γ = λ∫u²`,
`Lu = -λu`, `λ > 0`, `∫u² > 0` give `λ ≥ Nρ/(N-1)`. -/
theorem bakry_emery_lichnerowicz (μ : Measure X) (G2 G Lu u : X → ℝ) (lam ρ N : ℝ)
    (hN : 1 < N) (hlam : 0 < lam) (hCD : ∀ p, Lu p ^ 2 / N + ρ * G p ≤ G2 p)
    (hi2 : Integrable G2 μ) (hiG : Integrable G μ) (hiL : Integrable (fun p => Lu p ^ 2) μ)
    (h_eig : ∀ p, Lu p = -lam * u p)
    (h_bochner : ∫ p, G2 p ∂μ = ∫ p, Lu p ^ 2 ∂μ)
    (h_dirichlet : ∫ p, G p ∂μ = lam * ∫ p, u p ^ 2 ∂μ)
    (hu : 0 < ∫ p, u p ^ 2 ∂μ) : N / (N - 1) * ρ ≤ lam := by
  set I := ∫ p, u p ^ 2 ∂μ
  have hL2 : ∫ p, Lu p ^ 2 ∂μ = lam ^ 2 * I := by
    rw [← integral_const_mul]; congr 1; funext p; rw [h_eig]; ring
  have hmono : ∫ p, (Lu p ^ 2 / N + ρ * G p) ∂μ ≤ ∫ p, G2 p ∂μ :=
    integral_mono ((hiL.div_const N).add (hiG.const_mul ρ)) hi2 hCD
  rw [integral_add (hiL.div_const N) (hiG.const_mul ρ), integral_div, integral_const_mul,
    h_bochner, hL2, h_dirichlet] at hmono
  have hN0 : 0 < N := by linarith
  have hJ : 0 < lam * I := mul_pos hlam hu
  have k : lam ^ 2 * I = N * (lam ^ 2 * I / N) := by field_simp
  have k2 : N * ρ * (lam * I) ≤ (N - 1) * lam * (lam * I) := by
    nlinarith [mul_le_mul_of_nonneg_left hmono hN0.le]
  have k3 : N * ρ ≤ (N - 1) * lam := le_of_mul_le_mul_right k2 hJ
  rw [div_mul_eq_mul_div, div_le_iff₀ (sub_pos.2 hN)]; linarith

/-- Pointwise data of an eigenfunction on a minimal hypersurface `Σⁿ ⊂ Sⁿ⁺¹`, in frames. -/
structure MinimalEigenData (X : Type*) (n : ℕ) where
  u : X → ℝ
  grad : X → Fin n → ℝ
  hess : X → Fin n → Fin n → ℝ
  A : X → Fin n → Fin n → ℝ
  lam : ℝ
  A_symm : ∀ p i j, A p i j = A p j i
  minimal : ∀ p, trace (A p) = 0
  /-- `Δu = tr Hess u = -λu`. -/
  eigen : ∀ p, trace (hess p) = -lam * u p

namespace MinimalEigenData

variable {n : ℕ} (D : MinimalEigenData X n)

/-- `Γ(u) = |∇u|²`. -/
def G (p : X) : ℝ := dot (D.grad p) (D.grad p)
/-- `Γ₂(u) = |Hess u|² + Ric(∇u, ∇u)` (pointwise Bochner, Gauss Ricci). -/
def G2 (p : X) : ℝ := normSq (D.hess p) + bil (ricGauss (D.A p)) (D.grad p) (D.grad p)
/-- `|A ∇u|²`. -/
def aGradSq (p : X) : ℝ := dot (Av (D.A p) (D.grad p)) (Av (D.A p) (D.grad p))
/-- Traceless Hessian defect `|Hess u + (λ/n) u g|²`. -/
noncomputable def hessDefect (p : X) : ℝ :=
  normSq (fun i j => D.hess p i j + D.lam / n * D.u p * δ i j)

/-- The integration-by-parts identities on closed `Σ`: integrated Bochner and Dirichlet. -/
structure IBP (μ : Measure X) : Prop where
  bochner : ∫ p, D.G2 p ∂μ = ∫ p, trace (D.hess p) ^ 2 ∂μ
  dirichlet : ∫ p, D.G p ∂μ = D.lam * ∫ p, D.u p ^ 2 ∂μ

/-- **Lichnerowicz on minimal `Σ`.** `|A|² ≤ κ` gives `λ ≥ n(n-1-κ)/(n-1)`. -/
theorem lichnerowicz_minimal (μ : Measure X) (hn : 2 ≤ n) (κ : ℝ)
    (hκ : ∀ p, normSq (D.A p) ≤ κ) (hlam : 0 < D.lam) (hI : D.IBP μ)
    (hi2 : Integrable D.G2 μ) (hiG : Integrable D.G μ)
    (hiL : Integrable (fun p => trace (D.hess p) ^ 2) μ) (hu : 0 < ∫ p, D.u p ^ 2 ∂μ) :
    (n : ℝ) / (n - 1) * (((n : ℝ) - 1) - κ) ≤ D.lam := by
  have hN : (1 : ℝ) < n := by exact_mod_cast hn
  exact bakry_emery_lichnerowicz μ D.G2 D.G (fun p => trace (D.hess p)) D.u D.lam _ n hN hlam
    (fun p => cd_minimal _ _ _ (by omega) (D.A_symm p) (D.minimal p) κ (hκ p)) hi2 hiG hiL
    D.eigen hI.bochner hI.dirichlet hu

theorem normSq_add_delta {m : ℕ} (H : Fin m → Fin m → ℝ) (c : ℝ) :
    normSq (fun i j => H i j + c * δ i j) = normSq H + 2 * c * trace H + m * c ^ 2 := by
  have e : ∀ i j, (H i j + c * δ i j) * (H i j + c * δ i j) =
      H i j * H i j + 2 * c * (H i j * δ i j) + c ^ 2 * δ i j := by
    intro i j; unfold δ; split_ifs <;> ring
  simp only [normSq, e, sum_add_distrib, ← mul_sum]
  simp [δ, trace]
  ring

omit [MeasurableSpace X] in
theorem hessDefect_eq (hn : 0 < n) (p : X) :
    D.hessDefect p = normSq (D.hess p) - D.lam ^ 2 / n * D.u p ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [hessDefect, normSq_add_delta, D.eigen]; field_simp; ring

omit [MeasurableSpace X] in
theorem G2_eq (hn : 0 < n) (p : X) :
    D.G2 p = D.hessDefect p + D.lam ^ 2 / n * D.u p ^ 2 + ((n : ℝ) - 1) * D.G p - D.aGradSq p := by
  rw [D.hessDefect_eq hn, G2, ric_minimal _ (D.A_symm p) (D.minimal p), G, aGradSq]; ring

/-- **Obata integral identity.**
`∫|Hess u + (λ/n)u g|² - ∫|A∇u|² = ((n-1)/n) λ (λ - n) ∫u²`. -/
theorem obata_integral_identity (μ : Measure X) (hn : 0 < n) (hI : D.IBP μ)
    (hiD : Integrable D.hessDefect μ) (hiA : Integrable D.aGradSq μ)
    (hiu : Integrable (fun p => D.u p ^ 2) μ) (hiG : Integrable D.G μ) :
    ∫ p, D.hessDefect p ∂μ - ∫ p, D.aGradSq p ∂μ =
      ((n : ℝ) - 1) / n * D.lam * (D.lam - n) * ∫ p, D.u p ^ 2 ∂μ := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hb := hI.bochner
  have hL : ∫ p, trace (D.hess p) ^ 2 ∂μ = D.lam ^ 2 * ∫ p, D.u p ^ 2 ∂μ := by
    rw [← integral_const_mul]; congr 1; funext p; rw [D.eigen]; ring
  have i1 : Integrable (fun p => D.hessDefect p + D.lam ^ 2 / n * D.u p ^ 2) μ :=
    hiD.add (hiu.const_mul _)
  have i2 : Integrable (fun p => D.hessDefect p + D.lam ^ 2 / n * D.u p ^ 2 +
      ((n : ℝ) - 1) * D.G p) μ := i1.add (hiG.const_mul _)
  have hG2 : ∫ p, D.G2 p ∂μ = ∫ p, D.hessDefect p ∂μ + D.lam ^ 2 / n * ∫ p, D.u p ^ 2 ∂μ +
      ((n : ℝ) - 1) * ∫ p, D.G p ∂μ - ∫ p, D.aGradSq p ∂μ := by
    simp_rw [D.G2_eq hn]
    rw [integral_sub i2 hiA, integral_add i1 (hiG.const_mul _),
      integral_add hiD (hiu.const_mul _), integral_const_mul, integral_const_mul]
  rw [hb, hL, hI.dirichlet] at hG2
  have : ((n : ℝ) - 1) / n * D.lam * (D.lam - n) * ∫ p, D.u p ^ 2 ∂μ =
      D.lam ^ 2 * ∫ p, D.u p ^ 2 ∂μ - D.lam ^ 2 / n * ∫ p, D.u p ^ 2 ∂μ -
        ((n : ℝ) - 1) * (D.lam * ∫ p, D.u p ^ 2 ∂μ) := by field_simp
  rw [this]; linarith

/-- **`λ = n` iff the Hessian and `A∇u` defects balance.** -/
theorem lambda_eq_n_iff_balance (μ : Measure X) (hn : 2 ≤ n) (hI : D.IBP μ)
    (hiD : Integrable D.hessDefect μ) (hiA : Integrable D.aGradSq μ)
    (hiu : Integrable (fun p => D.u p ^ 2) μ) (hiG : Integrable D.G μ)
    (hlam : 0 < D.lam) (hu : 0 < ∫ p, D.u p ^ 2 ∂μ) :
    D.lam = n ↔ ∫ p, D.hessDefect p ∂μ = ∫ p, D.aGradSq p ∂μ := by
  have h := D.obata_integral_identity μ (by omega) hI hiD hiA hiu hiG
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hc : 0 < ((n : ℝ) - 1) / n * D.lam := by
    have : (0 : ℝ) < n := by linarith
    positivity
  constructor
  · intro hl; rw [hl, sub_self, mul_zero, zero_mul] at h; linarith
  · intro he
    rw [he, sub_self] at h
    have : (((n : ℝ) - 1) / n * D.lam) * ((D.lam - n) * ∫ p, D.u p ^ 2 ∂μ) = 0 := by
      linear_combination (-1 : ℝ) * h
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hc.ne'
    · rcases mul_eq_zero.1 h0 with h1 | h1
      · linarith
      · exact absurd h1 hu.ne'

/-- **Obata saturation.** `λ = n` with both Bochner defects vanishing a.e. iff
`Hess u + u g = 0` and `A∇u = 0` a.e. -/
theorem obata_saturation_iff (μ : Measure X) (hn : 0 < n) (hu : 0 < ∫ p, D.u p ^ 2 ∂μ) :
    (D.lam = n ∧ D.hessDefect =ᵐ[μ] 0 ∧ D.aGradSq =ᵐ[μ] 0) ↔
      ((∀ᵐ p ∂μ, ∀ i j, D.hess p i j + D.u p * δ i j = 0) ∧
        ∀ᵐ p ∂μ, ∀ i, Av (D.A p) (D.grad p) i = 0) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hA : ∀ p, D.aGradSq p = 0 ↔ ∀ i, Av (D.A p) (D.grad p) i = 0 := fun p =>
    dot_self_eq_zero _
  constructor
  · rintro ⟨hl, hD, hAz⟩
    refine ⟨hD.mono fun p hp => ?_, hAz.mono fun p hp => (hA p).1 hp⟩
    have := (normSq_eq_zero _).1 hp
    intro i j; have h := this i j
    simp only [hl, div_self hn', one_mul] at h; exact h
  · rintro ⟨hH, hAz⟩
    have hl : D.lam = n := by
      by_contra hne
      have hz : (fun p => D.u p ^ 2) =ᵐ[μ] 0 := hH.mono fun p hp => by
        have ht : trace (D.hess p) = -(n : ℝ) * D.u p := by
          have : ∀ i, D.hess p i i = -D.u p := fun i => by
            have := hp i i; simp [δ] at this; linarith
          simp [trace, this]
        have h2 := D.eigen p
        have : (D.lam - n) * D.u p = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · exact absurd (sub_eq_zero.1 h) hne
        · simp [h]
      rw [integral_congr_ae hz] at hu; simp at hu
    refine ⟨hl, hH.mono fun p hp => ?_, hAz.mono fun p hp => (hA p).2 hp⟩
    change normSq _ = 0
    rw [normSq_eq_zero]; intro i j
    simp only [hl, div_self hn', one_mul]; exact hp i j

/-- **Classical Obata (with `A∇u = 0`).** If `A∇u = 0` a.e. (e.g. `Σ` totally geodesic), then
`λ = n` iff `Hess u + u g = 0` a.e. -/
theorem obata_of_A_grad_zero (μ : Measure X) (hn : 2 ≤ n) (hI : D.IBP μ)
    (hiD : Integrable D.hessDefect μ) (hiA : Integrable D.aGradSq μ)
    (hiu : Integrable (fun p => D.u p ^ 2) μ) (hiG : Integrable D.G μ)
    (hlam : 0 < D.lam) (hu : 0 < ∫ p, D.u p ^ 2 ∂μ) (hA0 : D.aGradSq =ᵐ[μ] 0) :
    D.lam = n ↔ ∀ᵐ p ∂μ, ∀ i j, D.hess p i j + D.u p * δ i j = 0 := by
  have hsat := D.obata_saturation_iff μ (by omega) hu
  have hAv : ∀ᵐ p ∂μ, ∀ i, Av (D.A p) (D.grad p) i = 0 :=
    hA0.mono fun p hp => (dot_self_eq_zero _).1 hp
  constructor
  · intro hl
    have hbal := (D.lambda_eq_n_iff_balance μ hn hI hiD hiA hiu hiG hlam hu).1 hl
    rw [integral_congr_ae hA0] at hbal
    simp only [Pi.zero_apply, integral_zero] at hbal
    have hD := (integral_eq_zero_iff_of_nonneg (fun p => by
      exact normSq_nonneg _) hiD).1 hbal
    exact (hsat.1 ⟨hl, hD, hA0⟩).1
  · intro hH; exact (hsat.2 ⟨hH, hAv⟩).1

end MinimalEigenData

end Integrated

/-! ### Coordinate functions and coordinate drifts -/

section Coordinate

variable {n : ℕ} (J : FrameJet n)

/-- **Coordinate Hessian defect.** `Hess xₐ + xₐ g = νₐ A`. -/
theorem coord_hess_defect (i j : Fin n) : J.d2x i j + J.xa * δ i j = J.h i j * J.nua := by
  rw [J.d2x_eq, J.gw_e]; ring

/-- `xₐ` satisfies `Hess xₐ + xₐ g = 0` at the point iff `νₐ = 0` or `A = 0` there. -/
theorem coord_obata_iff :
    (∀ i j, J.d2x i j + J.xa * δ i j = 0) ↔ (J.nua = 0 ∨ ∀ i j, J.h i j = 0) := by
  simp only [coord_hess_defect, mul_eq_zero]
  constructor
  · intro h
    by_cases hnu : J.nua = 0
    · exact Or.inl hnu
    · exact Or.inr fun i j => (h i j).resolve_right hnu
  · rintro (h | h) i j
    · exact Or.inr h
    · exact Or.inl (h i j)

/-- Chain rule for `f = -log w`: `Hess f = -Hess w / w + dw ⊗ dw / w²`. -/
noncomputable def negLogHess (w : ℝ) (dw : Fin n → ℝ) (d2w : Fin n → Fin n → ℝ) :
    Fin n → Fin n → ℝ :=
  fun i j => -d2w i j / w + dw i * dw j / w ^ 2

/-- **Drift Hessian for `w = 1 + ε xₐ`.**
`Hess f = (ε/w)(xₐ g - νₐ A) + (ε²/w²) dxₐ ⊗ dxₐ`. -/
theorem drift_hess_coord (ε : ℝ) (i j : Fin n) :
    negLogHess (1 + ε * J.xa) (fun k => ε * J.dx k) (fun k l => ε * J.d2x k l) i j =
      ε / (1 + ε * J.xa) * (J.xa * δ i j - J.nua * J.h i j) +
        ε ^ 2 / (1 + ε * J.xa) ^ 2 * (J.dx i * J.dx j) := by
  simp only [negLogHess, J.d2x_eq, J.gw_e]; ring

/-- **Effective drift curvature.** With `w = 1 + ε xₐ`, `∇f = -(ε/w)∇xₐ` and `|A X|² ≤ |A|²|X|²`,
`(Ric + Hess f)(X,X) - ⟨∇f,X⟩²/(N-n) ≥ (n-1-|A|² + (ε/w)xₐ)|X|² - (ε/w)νₐ A(X,X)`
for `N ≥ n + 1`. The `ε²` gain is (partly) cancelled by the dimensional correction. -/
theorem drift_effective_curvature (hs : ∀ i j, J.h i j = J.h j i) (hmin : trace J.h = 0)
    (ε N : ℝ) (hN : (n : ℝ) + 1 ≤ N) (x : Fin n → ℝ) :
    (((n : ℝ) - 1) - normSq J.h + ε / (1 + ε * J.xa) * J.xa) * dot x x -
        ε / (1 + ε * J.xa) * J.nua * bil J.h x x ≤
      bil (fun i j => ricGauss J.h i j +
          negLogHess (1 + ε * J.xa) (fun k => ε * J.dx k) (fun k l => ε * J.d2x k l) i j) x x -
        dot (fun k => -(ε / (1 + ε * J.xa)) * J.dx k) x ^ 2 / (N - n) := by
  set w := 1 + ε * J.xa
  have hH : negLogHess w (fun k => ε * J.dx k) (fun k l => ε * J.d2x k l) =
      fun i j => (ε / w * J.xa * δ i j + -(ε / w * J.nua) * J.h i j) +
        ε ^ 2 / w ^ 2 * (J.dx i * J.dx j) := by
    funext i j; rw [drift_hess_coord]; ring
  have hsc : ∀ (c : ℝ) (B : Fin n → Fin n → ℝ), bil (fun i j => c * B i j) x x = c * bil B x x :=
    fun c B => by simp only [bil, mul_assoc, mul_sum]
  rw [bil_add, hH, bil_add, bil_add, hsc, hsc, hsc, bil_delta, bil_outer]
  have hd : dot (fun k => -(ε / w) * J.dx k) x = -(ε / w) * dot J.dx x := by
    simp only [dot, mul_assoc, mul_sum]
  rw [hd]
  have hr := ric_lower J.h hs hmin x
  have hNn : 1 ≤ N - n := by linarith
  have hq : (-(ε / w) * dot J.dx x) ^ 2 / (N - n) ≤ ε ^ 2 / w ^ 2 * dot J.dx x ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ ε ^ 2 / w ^ 2 * dot J.dx x ^ 2 := by positivity
    have e : (-(ε / w) * dot J.dx x) ^ 2 = ε ^ 2 / w ^ 2 * dot J.dx x ^ 2 := by
      rw [neg_mul, neg_sq, mul_pow, div_pow]
    rw [e]; nlinarith
  nlinarith

end Coordinate

/-- The Bakry–Émery bound `n(n-1-κ)/(n-1)` improves Choi–Wang `n/2` iff `κ < (n-1)/2`. -/
theorem lichnerowicz_beats_choi_wang_iff (n : ℕ) (hn : 2 ≤ n) (κ : ℝ) :
    (n : ℝ) / 2 < (n : ℝ) / (n - 1) * (((n : ℝ) - 1) - κ) ↔ κ < ((n : ℝ) - 1) / 2 := by
  have h1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn0 : (0 : ℝ) < n := by linarith
  rw [div_mul_eq_mul_div, lt_div_iff₀ h1]
  constructor <;> intro h <;> nlinarith

end YauFirstEigenvalue.Inequalities.BakryEmery
