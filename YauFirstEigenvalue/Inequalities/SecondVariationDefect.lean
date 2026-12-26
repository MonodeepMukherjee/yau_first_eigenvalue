module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import YauFirstEigenvalue.Inequalities.JacobiIndexCount

/-!
# What `λ₁ < n` forces on the second variation

`Σⁿ ⊂ Sⁿ⁺¹ ⊂ E` is closed and minimal, `Q(φ) = ∫ |∇φ|² - (|A|² + n) φ²` is its second variation, and
`ν_a = ⟨ν, a⟩`, `x_a = ⟨x, a⟩` are the `n + 2` normal and coordinate functions. `JacobiIndexCount`
bounds the index of `Q` from below by a dimension count. This module looks for a finer obstruction,
against the ambient directions.

**A trace identity** (`trace_normal`, `trace_coord`). If `-Δu = lam u`, then
* `∑_a Q(ν_a u) = (lam - n) ∫ u²`,
* `∑_a Q(x_a u) = ∫ (lam - |A|²) u²`.

The curvature cancels in the first one. So `lam < n` *if and only if* the trace of `Q` over the
`n + 2` products `ν_a u` is negative (`lam_lt_iff_trace_neg`), and then some direction `a` makes
`ν_a u` destabilizing (`exists_destabilizing_direction`).

**Joining the Killing directions to the count** (`finrank_sup_le_morseIndex`). `Q` is negative
definite on `V ⊔ N`, where `N = span ν_a`, for every `V` on which `∫|∇v|² ≤ ∫|A|²v²`. If `V` and `N`
meet only in `0`, the index is at least `n + 2 + dim V` (`add_finrank_le_morseIndex`). With
`V = span 1` this is the classical bound `n + 3`. An eigenfunction with eigenvalue `lam` can lie in
`N` only if `|A|² = lam` wherever it is nonzero (`normSq_eq_of_mem_normals`).

**The wall** (`index_constraints_consistent`). These are constraints and not a contradiction: there
are forms on `ℝ⁶` with an eigenvalue `1 < 2` that satisfy all hypotheses of the count of
`JacobiIndexCount`. Counting negative directions alone cannot prove Yau's conjecture. A proof has to
use an upper bound for the index, or a property of `Σ` that the forms do not see.
-/

@[expose] public section

open MeasureTheory Module Finset
open scoped InnerProductSpace

namespace YauFirstEigenvalue.SecondVariation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]
  {n : ℕ}

/-! ### Pointwise identities -/

theorem sum_inner_sq (b : OrthonormalBasis ι ℝ E) (v : E) : ∑ a, ⟪v, b a⟫_ℝ ^ 2 = ‖v‖ ^ 2 := by
  have h := b.sum_inner_mul_inner v v
  rw [real_inner_self_eq_norm_sq] at h
  rw [← h]
  exact sum_congr rfl fun a _ => by rw [sq, real_inner_comm v (b a)]

/-- `∂ᵢ(ν_a u) = ν_a ∂ᵢu - u ∑ₖ hᵢₖ ⟨eₖ, a⟩`, by the Weingarten formula. -/
noncomputable def dNormal (h : Fin n → Fin n → ℝ) (ν : E) (e : Fin n → E) (u : ℝ) (du : Fin n → ℝ)
    (a : E) (i : Fin n) : ℝ := ⟪ν, a⟫_ℝ * du i - u * ∑ k, h i k * ⟪e k, a⟫_ℝ

/-- `∂ᵢ(x_a u) = x_a ∂ᵢu + u ⟨eᵢ, a⟩`. -/
noncomputable def dCoord (x : E) (e : Fin n → E) (u : ℝ) (du : Fin n → ℝ) (a : E) (i : Fin n) : ℝ :=
  ⟪x, a⟫_ℝ * du i + u * ⟪e i, a⟫_ℝ

/-- `∑_a |∇(ν_a u)|² = |∇u|² + |A|² u²`. -/
theorem sum_dNormal_sq (b : OrthonormalBasis ι ℝ E) (h : Fin n → Fin n → ℝ) {ν : E}
    {e : Fin n → E} (hν : ‖ν‖ = 1) (he : Orthonormal ℝ e) (hνe : ∀ k, ⟪ν, e k⟫_ℝ = 0) (u : ℝ)
    (du : Fin n → ℝ) : ∑ a, ∑ i, dNormal h ν e u du (b a) i ^ 2
      = ∑ i, du i ^ 2 + (∑ i, ∑ k, h i k ^ 2) * u ^ 2 := by
  rw [sum_comm, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  set w := ∑ k, h i k • e k
  have hw : ‖w‖ ^ 2 = ∑ k, h i k ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, he.inner_sum]
    simp [sq]
  have hνw : ⟪ν, w⟫_ℝ = 0 := by simp [w, inner_sum, inner_smul_right, hνe]
  have e1 : ∀ a, dNormal h ν e u du (b a) i = ⟪du i • ν - u • w, b a⟫_ℝ := fun a => by
    simp only [dNormal, w, inner_sub_left, inner_smul_left, sum_inner]
    simp [mul_comm]
  simp only [e1, sum_inner_sq]
  rw [norm_sub_sq_real, inner_smul_left, inner_smul_right, hνw, norm_smul, norm_smul, mul_pow,
    mul_pow, hν, hw]
  simp
  ring

/-- `∑_a |∇(x_a u)|² = |∇u|² + n u²`. -/
theorem sum_dCoord_sq (b : OrthonormalBasis ι ℝ E) {x : E} {e : Fin n → E} (hx : ‖x‖ = 1)
    (he : Orthonormal ℝ e) (hxe : ∀ k, ⟪x, e k⟫_ℝ = 0) (u : ℝ) (du : Fin n → ℝ) :
    ∑ a, ∑ i, dCoord x e u du (b a) i ^ 2 = ∑ i, du i ^ 2 + n * u ^ 2 := by
  have e2 : (n : ℝ) * u ^ 2 = ∑ _i : Fin n, u ^ 2 := by simp
  rw [sum_comm, e2, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have e1 : ∀ a, dCoord x e u du (b a) i = ⟪du i • x + u • e i, b a⟫_ℝ := fun a => by
    simp [dCoord, inner_add_left, inner_smul_left, mul_comm]
  simp only [e1, sum_inner_sq]
  rw [norm_add_sq_real, inner_smul_left, inner_smul_right, hxe, norm_smul, norm_smul, hx, he.1 i]
  simp

/-! ### The trace of the second variation -/

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A minimal hypersurface of the unit sphere, with a function `u` on it, in orthonormal frames. -/
structure Frame (X E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) where
  /-- position -/
  x : X → E
  /-- unit normal -/
  ν : X → E
  /-- tangent frame -/
  e : X → Fin n → E
  /-- second fundamental form -/
  h : X → Fin n → Fin n → ℝ
  /-- the function -/
  u : X → ℝ
  /-- its gradient -/
  du : X → Fin n → ℝ
  norm_x : ∀ p, ‖x p‖ = 1
  norm_ν : ∀ p, ‖ν p‖ = 1
  frame : ∀ p, Orthonormal ℝ (e p)
  x_e : ∀ p k, ⟪x p, e p k⟫_ℝ = 0
  ν_e : ∀ p k, ⟪ν p, e p k⟫_ℝ = 0

namespace Frame

variable (F : Frame X E n)

/-- `|A|²` -/
def normSqA (p : X) : ℝ := ∑ i, ∑ k, F.h p i k ^ 2

/-- Density of `Q(φ)` for a function with value `φ` and gradient `dφ` at `p`. -/
def density (p : X) (φ : ℝ) (dφ : Fin n → ℝ) : ℝ := ∑ i, dφ i ^ 2 - (F.normSqA p + n) * φ ^ 2

/-- `Q(ν_a u)` -/
noncomputable def QNormal (μ : Measure X) (a : E) : ℝ :=
  ∫ p, F.density p (⟪F.ν p, a⟫_ℝ * F.u p) (dNormal (F.h p) (F.ν p) (F.e p) (F.u p) (F.du p) a) ∂μ

/-- `Q(x_a u)` -/
noncomputable def QCoord (μ : Measure X) (a : E) : ℝ :=
  ∫ p, F.density p (⟪F.x p, a⟫_ℝ * F.u p) (dCoord (F.x p) (F.e p) (F.u p) (F.du p) a) ∂μ

/-- **`∑_a Q(ν_a u) = (lam - n) ∫ u²`.** The curvature cancels. -/
theorem trace_normal (b : OrthonormalBasis ι ℝ E) {lam : ℝ}
    (eigen : ∫ p, ∑ i, F.du p i ^ 2 ∂μ = lam * ∫ p, F.u p ^ 2 ∂μ)
    (i₁ : Integrable (fun p => ∑ i, F.du p i ^ 2) μ) (i₂ : Integrable (fun p => F.u p ^ 2) μ)
    (iQ : ∀ a, Integrable (fun p => F.density p (⟪F.ν p, b a⟫_ℝ * F.u p)
      (dNormal (F.h p) (F.ν p) (F.e p) (F.u p) (F.du p) (b a))) μ) :
    ∑ a, F.QNormal μ (b a) = (lam - n) * ∫ p, F.u p ^ 2 ∂μ := by
  have hp : ∀ p, ∑ a, F.density p (⟪F.ν p, b a⟫_ℝ * F.u p)
      (dNormal (F.h p) (F.ν p) (F.e p) (F.u p) (F.du p) (b a))
      = ∑ i, F.du p i ^ 2 - n * F.u p ^ 2 := fun p => by
    simp only [density, sum_sub_distrib, sum_dNormal_sq b (F.h p) (F.norm_ν p) (F.frame p)
      (F.ν_e p), mul_pow, ← mul_sum, ← sum_mul, sum_inner_sq, F.norm_ν, normSqA]
    ring
  simp only [QNormal]
  rw [← integral_finsetSum _ fun a _ => iQ a]
  simp only [hp]
  rw [integral_sub i₁ (i₂.const_mul _), integral_const_mul, eigen]
  ring

/-- **`∑_a Q(x_a u) = lam ∫ u² - ∫ |A|² u²`.** -/
theorem trace_coord (b : OrthonormalBasis ι ℝ E) {lam : ℝ}
    (eigen : ∫ p, ∑ i, F.du p i ^ 2 ∂μ = lam * ∫ p, F.u p ^ 2 ∂μ)
    (i₁ : Integrable (fun p => ∑ i, F.du p i ^ 2) μ)
    (i₂ : Integrable (fun p => F.normSqA p * F.u p ^ 2) μ)
    (iQ : ∀ a, Integrable (fun p => F.density p (⟪F.x p, b a⟫_ℝ * F.u p)
      (dCoord (F.x p) (F.e p) (F.u p) (F.du p) (b a))) μ) :
    ∑ a, F.QCoord μ (b a) = lam * ∫ p, F.u p ^ 2 ∂μ - ∫ p, F.normSqA p * F.u p ^ 2 ∂μ := by
  have hp : ∀ p, ∑ a, F.density p (⟪F.x p, b a⟫_ℝ * F.u p)
      (dCoord (F.x p) (F.e p) (F.u p) (F.du p) (b a))
      = ∑ i, F.du p i ^ 2 - F.normSqA p * F.u p ^ 2 := fun p => by
    simp only [density, sum_sub_distrib, sum_dCoord_sq b (F.norm_x p) (F.frame p) (F.x_e p),
      mul_pow, ← mul_sum, ← sum_mul, sum_inner_sq, F.norm_x]
    ring
  simp only [QCoord]
  rw [← integral_finsetSum _ fun a _ => iQ a]
  simp only [hp]
  rw [integral_sub i₁ i₂, eigen]

/-- **`lam < n` if and only if the trace of the second variation over `ν_a u` is negative.** -/
theorem lam_lt_iff_trace_neg (b : OrthonormalBasis ι ℝ E) {lam : ℝ}
    (eigen : ∫ p, ∑ i, F.du p i ^ 2 ∂μ = lam * ∫ p, F.u p ^ 2 ∂μ)
    (i₁ : Integrable (fun p => ∑ i, F.du p i ^ 2) μ) (i₂ : Integrable (fun p => F.u p ^ 2) μ)
    (iQ : ∀ a, Integrable (fun p => F.density p (⟪F.ν p, b a⟫_ℝ * F.u p)
      (dNormal (F.h p) (F.ν p) (F.e p) (F.u p) (F.du p) (b a))) μ)
    (hu : 0 < ∫ p, F.u p ^ 2 ∂μ) : lam < n ↔ ∑ a, F.QNormal μ (b a) < 0 := by
  rw [F.trace_normal b eigen i₁ i₂ iQ, ← sub_neg]
  exact ⟨fun h => mul_neg_of_neg_of_pos h hu, fun h => neg_of_mul_neg_left h hu.le⟩

/-- **A counterexample has a destabilizing direction.** If `lam < n`, some `ν_a u` has negative
second variation. -/
theorem exists_destabilizing_direction (b : OrthonormalBasis ι ℝ E) {lam : ℝ}
    (eigen : ∫ p, ∑ i, F.du p i ^ 2 ∂μ = lam * ∫ p, F.u p ^ 2 ∂μ)
    (i₁ : Integrable (fun p => ∑ i, F.du p i ^ 2) μ) (i₂ : Integrable (fun p => F.u p ^ 2) μ)
    (iQ : ∀ a, Integrable (fun p => F.density p (⟪F.ν p, b a⟫_ℝ * F.u p)
      (dNormal (F.h p) (F.ν p) (F.e p) (F.u p) (F.du p) (b a))) μ)
    (hu : 0 < ∫ p, F.u p ^ 2 ∂μ) (hlam : lam < n) : ∃ a, F.QNormal μ (b a) < 0 := by
  by_contra! h
  exact absurd ((F.lam_lt_iff_trace_neg b eigen i₁ i₂ iQ hu).1 hlam)
    (not_lt.2 (sum_nonneg fun a _ => h a))

end Frame

/-! ### The count with the Killing directions -/

section Count

open JacobiIndex
open LinearMap (BilinForm)

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- `D`, `M`, `P` are the forms `∫⟨∇u,∇v⟩`, `∫uv`, `∫|A|²uv`, and `N` is the span of the normal
functions, for which `-Δν_a = |A|² ν_a` (`normals`). If `D ≤ P` on `V`, then `D - n M - P` is
negative definite on `V ⊔ N`. -/
theorem negDefOn_sup (D M P : BilinForm ℝ W) (n : ℕ) (hn : 0 < n) (V N : Submodule ℝ W)
    (hD : ∀ u v, D u v = D v u) (hP : ∀ u v, P u v = P v u) (hM : ∀ u, u ≠ 0 → 0 < M u u)
    (normals : ∀ w ∈ N, ∀ v, D w v = P w v) (hV : ∀ v ∈ V, D v v ≤ P v v) :
    NegDefOn (D - n • M - P) (V ⊔ N) := by
  intro y hy hne
  obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.1 hy
  have h1 := hM _ hne
  have h2 := hV v hv
  have h3 : D (v + w) (v + w) - P (v + w) (v + w) = D v v - P v v := by
    simp only [map_add, LinearMap.add_apply]
    rw [hD v w, hP v w, normals w hw v, normals w hw w]
    ring
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, nsmul_eq_mul]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  nlinarith [mul_pos hn' h1]

theorem finrank_sup_le_morseIndex (D M P : BilinForm ℝ W) (n : ℕ) (hn : 0 < n)
    (V N : Submodule ℝ W) (hD : ∀ u v, D u v = D v u) (hP : ∀ u v, P u v = P v u)
    (hM : ∀ u, u ≠ 0 → 0 < M u u) (normals : ∀ w ∈ N, ∀ v, D w v = P w v)
    (hV : ∀ v ∈ V, D v v ≤ P v v) :
    (finrank ℝ (V ⊔ N : Submodule ℝ W) : ℕ∞) ≤ morseIndex (D - n • M - P) :=
  finrank_le_morseIndex (negDefOn_sup D M P n hn V N hD hP hM normals hV)

/-- **Index at least `n + 2 + dim V`**, if the `n + 2` normal functions are independent and `V`
meets their span only in `0`. -/
theorem add_finrank_le_morseIndex (D M P : BilinForm ℝ W) (n : ℕ) (hn : 0 < n)
    (V N : Submodule ℝ W) [FiniteDimensional ℝ V] [FiniteDimensional ℝ N]
    (hD : ∀ u v, D u v = D v u) (hP : ∀ u v, P u v = P v u) (hM : ∀ u, u ≠ 0 → 0 < M u u)
    (normals : ∀ w ∈ N, ∀ v, D w v = P w v) (hV : ∀ v ∈ V, D v v ≤ P v v)
    (hN : finrank ℝ N = n + 2) (hVN : V ⊓ N = ⊥) :
    ((n + 2 + finrank ℝ V : ℕ) : ℕ∞) ≤ morseIndex (D - n • M - P) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq V N
  rw [hVN, finrank_bot, add_zero, hN] at h
  rw [show n + 2 + finrank ℝ V = finrank ℝ (V ⊔ N : Submodule ℝ W) by omega]
  exact finrank_sup_le_morseIndex D M P n hn V N hD hP hM normals hV

/-- **Eigenfunctions among the normal functions.** If `u = ν_a`, so that `Δu = -|A|² u`, is also an
eigenfunction, `Δu = -lam u`, then `|A|² = lam` wherever `u ≠ 0`. -/
theorem normSq_eq_of_mem_normals {Y : Type*} {u lapU normSqA : Y → ℝ} {lam : ℝ}
    (normal : ∀ p, lapU p = -normSqA p * u p) (eigen : ∀ p, lapU p = -lam * u p) :
    ∀ p, u p ≠ 0 → normSqA p = lam := fun p hp => by
  have h := (normal p).symm.trans (eigen p)
  linarith [mul_right_cancel₀ hp h]

/-- The diagonal form with weights `d` on `ℝᵏ`. -/
noncomputable def diag {k : ℕ} (d : Fin k → ℝ) : BilinForm ℝ (Fin k → ℝ) :=
  Matrix.toBilin' (Matrix.diagonal d)

theorem diag_apply {k : ℕ} (d x y : Fin k → ℝ) : diag d x y = ∑ i, d i * (x i * y i) := by
  rw [diag, Matrix.toBilin'_apply']
  simp only [dotProduct, Matrix.mulVec_diagonal]
  exact sum_congr rfl fun i _ => by ring

/-- **The wall.** The constraints used by `JacobiIndex.six_le_index_of_counterexample` are
consistent: on `ℝ⁶` take `M = P = ∑ xᵢ²` and `D` with eigenvalues `0, 1, 2, 2, 2, 2`. The eigenvalue
`1` lies in `(0, 2)`, all hypotheses hold with `N = 1`, and the index is `6`. -/
theorem index_constraints_consistent : ∃ D M P : BilinForm ℝ (Fin 6 → ℝ),
    (∃ u, u ≠ 0 ∧ ∀ v, D u v = 1 * M u v) ∧ (∀ u, u ≠ 0 → 0 < M u u) ∧
    (∀ u, D u u ≤ 2 * M u u) ∧ (∀ u, u ≠ 0 → 0 < P u u) ∧
    morseIndex (D - 2 • M - P) = 6 := by
  have hpos : ∀ u : Fin 6 → ℝ, u ≠ 0 → 0 < diag (fun _ => 1) u u := fun u hu => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
    rw [diag_apply]
    exact sum_pos' (fun j _ => by nlinarith [mul_self_nonneg (u j)])
      ⟨i, mem_univ i, by simpa using mul_self_pos.2 hi⟩
  have hle : ∀ u : Fin 6 → ℝ,
      diag ![0, 1, 2, 2, 2, 2] u u ≤ 2 * diag (fun _ => 1) u u := fun u => by
    rw [diag_apply, diag_apply, mul_sum]
    refine sum_le_sum fun i _ => ?_
    fin_cases i <;> simp <;> nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1)]
  refine ⟨diag ![0, 1, 2, 2, 2, 2], diag fun _ => 1, diag fun _ => 1,
    ⟨Pi.single 1 1, by simp, fun v => ?_⟩, hpos, hle, hpos, le_antisymm ?_ ?_⟩
  · simp [diag_apply, Pi.single_apply]
  · refine iSup₂_le fun W _ => ?_
    have := W.finrank_le
    rw [finrank_fin_fun] at this
    exact_mod_cast this
  · have h := finrank_le_morseIndex (negDefOn_jacobi (diag ![0, 1, 2, 2, 2, 2]) (diag fun _ => 1)
      (diag fun _ => 1) ⊤ (fun u _ => hle u) fun u _ => hpos u)
    rw [finrank_top, finrank_fin_fun] at h
    exact_mod_cast h

end Count

end YauFirstEigenvalue.SecondVariation
