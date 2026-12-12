/-
Copyright (c) 2026 Monodeep Mukherjee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import YauFirstEigenvalue.Submanifold.SimonsTensor
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Coordinate functions, normal components and the Jacobi operator

Let `Σⁿ ⊂ Sⁿ⁺¹ ⊂ ℝⁿ⁺²` be a hypersurface with unit normal `ν` and second fundamental form
`A = (hᵢⱼ)`. Fix a constant vector `a ∈ ℝⁿ⁺²` and a point `p`, with an orthonormal frame
`e₁, …, eₙ` that is geodesic at `p`. The Gauss–Weingarten formulas of `Σ ⊂ Sⁿ⁺¹ ⊂ ℝⁿ⁺²` are

* `D_{eᵢ} x = eᵢ`,
* `D_{eⱼ} eₖ = hₖⱼ ν - δₖⱼ x` (at `p`, where the tangential part vanishes),
* `D_{eᵢ} ν = -∑ₖ hᵢₖ eₖ`.

`FrameJet` records the values and the first and second frame derivatives of `⟨x, a⟩` and
`⟨ν, a⟩` at `p`, with these formulas and their derivatives as fields. From them we **derive**
the following.

* `lap_coord`: `Δ⟨x, a⟩ = H ⟨ν, a⟩ - n ⟨x, a⟩`, so `Δxₐ = -n xₐ` when `Σ` is minimal.
* `lap_normal`: `Δ⟨ν, a⟩ = -⟨∇H, aᵀ⟩ - |A|² ⟨ν, a⟩ + H ⟨x, a⟩`, so `Δνₐ = -|A|² νₐ` when
  `Σ` is minimal. This uses Codazzi.
* `jacobi_coord`, `jacobi_normal`: for the Jacobi operator `L = Δ + |A|² + n`,
  `L xₐ = |A|² xₐ` and `L νₐ = n νₐ`.

  **Correction to the task statement.** `L xᵢ = 2n xᵢ` is false in general. The correct
  identities are `L xᵢ = |A|² xᵢ` and `L νₐ = n νₐ`. For the totally geodesic equator
  (`A = 0`) `L xᵢ = 0`. `jacobi_coord_eq_two_n_iff` shows `L xₐ = 2n xₐ` at a point where
  `xₐ ≠ 0` holds exactly when `|A|² = 2n` there.

The second part, `sum_sq_coord` and `sum_grad_sq_coord`, proves the pointwise identities
`∑ₐ xₐ² = 1` and `∑ₐ |∇xₐ|² = n` behind the coordinate bound `λ₁ ≤ n`. It uses Parseval for an
orthonormal basis of the ambient space and an orthonormal frame of `T_pΣ` (which, together with
`x` and `ν`, is orthonormal in `ℝⁿ⁺²`).

What is **not** formalized: that a smooth immersion yields such jets. The Gauss–Weingarten
formulas are fields of the structure, not derived from a manifold structure.
-/

@[expose] public section

namespace YauFirstEigenvalue.Submanifold

open Finset

variable {n : ℕ}

/-- Second-order jet at a point of `⟨x, a⟩` and `⟨ν, a⟩` along `Σ ⊂ Sⁿ⁺¹ ⊂ ℝⁿ⁺²`, in a frame
geodesic at the point. -/
structure FrameJet (n : ℕ) where
  /-- Second fundamental form `hᵢⱼ`. -/
  h : Fin n → Fin n → ℝ
  /-- Covariant derivative `hᵢⱼ,ₖ = (∇_{eₖ} A)(eᵢ, eⱼ)`. -/
  h1 : Fin n → Fin n → Fin n → ℝ
  /-- `⟨x, a⟩`, `⟨ν, a⟩`, `⟨eₖ, a⟩`. -/
  xa : ℝ
  nua : ℝ
  ea : Fin n → ℝ
  /-- `eᵢ⟨x, a⟩`, `eᵢ⟨ν, a⟩`, `eⱼ⟨eₖ, a⟩` (indexed `k j`). -/
  dx : Fin n → ℝ
  dnu : Fin n → ℝ
  de : Fin n → Fin n → ℝ
  /-- Hessians `∇²⟨x, a⟩(eᵢ, eⱼ)` and `∇²⟨ν, a⟩(eᵢ, eⱼ)`. -/
  d2x : Fin n → Fin n → ℝ
  d2nu : Fin n → Fin n → ℝ
  /-- `A` is symmetric. -/
  h_symm : ∀ i j, h i j = h j i
  /-- Codazzi: `hᵢⱼ,ₖ` is symmetric in all indices (ambient space form). -/
  codazzi : ∀ i j k, h1 i j k = h1 i k j
  h1_symm : ∀ i j k, h1 i j k = h1 j i k
  /-- Gauss–Weingarten: `D_{eᵢ} x = eᵢ`. -/
  gw_x : ∀ i, dx i = ea i
  /-- Gauss–Weingarten: `D_{eⱼ} eₖ = hₖⱼ ν - δₖⱼ x` at the point. -/
  gw_e : ∀ k j, de k j = h k j * nua - δ k j * xa
  /-- Weingarten: `D_{eᵢ} ν = -∑ₖ hᵢₖ eₖ`. -/
  gw_nu : ∀ i, dnu i = -∑ k, h i k * ea k
  /-- Differentiating `gw_x` once more. -/
  d2x_eq : ∀ i j, d2x i j = de i j
  /-- Differentiating `gw_nu` once more (product rule). -/
  d2nu_eq : ∀ i j, d2nu i j = -∑ k, (h1 i k j * ea k + h i k * de k j)

namespace FrameJet

variable (J : FrameJet n)

/-- Laplacians as traces of the Hessians. -/
def lapX : ℝ := ∑ i, J.d2x i i
def lapNu : ℝ := ∑ i, J.d2nu i i

/-- Gradient of the mean curvature, `∇ₖ H = ∑ᵢ hᵢᵢ,ₖ`. -/
def gradH (k : Fin n) : ℝ := ∑ i, J.h1 i i k

/-- **`Δ⟨x, a⟩ = H ⟨ν, a⟩ - n ⟨x, a⟩`.** -/
theorem lap_coord : J.lapX = trace J.h * J.nua - n * J.xa := by
  simp only [lapX, J.d2x_eq, J.gw_e, sum_sub_distrib, trace, sum_mul]
  simp [δ]

/-- **`Δ⟨ν, a⟩ = -⟨∇H, aᵀ⟩ - |A|² ⟨ν, a⟩ + H ⟨x, a⟩`**, using Codazzi. -/
theorem lap_normal :
    J.lapNu = -∑ k, J.gradH k * J.ea k - normSq J.h * J.nua + trace J.h * J.xa := by
  simp only [lapNu, J.d2nu_eq, J.gw_e, gradH, normSq, trace]
  have hcod : ∀ i k, J.h1 i k i = J.h1 i i k := fun i k => J.codazzi i k i
  simp only [hcod, mul_sub, sum_add_distrib, sum_sub_distrib, neg_add, sum_neg_distrib,
    sum_mul]
  have h1 : ∑ i, ∑ k, J.h1 i i k * J.ea k = ∑ k, ∑ i, J.h1 i i k * J.ea k := sum_comm
  have h2 : ∑ i, ∑ k, J.h i k * (δ k i * J.xa) = ∑ i, J.h i i * J.xa := by
    refine sum_congr rfl fun i _ => ?_
    simp [δ, mul_ite]
  have h3 : ∑ i, ∑ k, J.h i k * (J.h k i * J.nua) = ∑ i, ∑ j, J.h i j * J.h i j * J.nua := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    rw [J.h_symm k i]; ring
  rw [h1, h2, h3]
  ring

/-- The Jacobi (stability) operator `L f = Δf + (|A|² + n) f` evaluated on a jet. -/
def jacobi (lap f : ℝ) : ℝ := lap + (normSq J.h + n) * f

/-- **Minimal case: `Δxₐ = -n xₐ`.** -/
theorem lap_coord_minimal (hmin : trace J.h = 0) : J.lapX = -(n : ℝ) * J.xa := by
  rw [J.lap_coord, hmin]; ring

/-- **Minimal case: `Δνₐ = -|A|² νₐ`.** Requires `∇H = 0`. -/
theorem lap_normal_minimal (hmin : trace J.h = 0) (hdH : ∀ k, J.gradH k = 0) :
    J.lapNu = -normSq J.h * J.nua := by
  rw [J.lap_normal, hmin]; simp [hdH]

/-- **`L xₐ = |A|² xₐ`** on a minimal hypersurface. -/
theorem jacobi_coord (hmin : trace J.h = 0) :
    J.jacobi J.lapX J.xa = normSq J.h * J.xa := by
  unfold jacobi; rw [J.lap_coord_minimal hmin]; ring

/-- **`L νₐ = n νₐ`** on a minimal hypersurface: the normal components of constant vectors
are Jacobi eigenfunctions with eigenvalue `n` (they come from rotations of `Sⁿ⁺¹`). -/
theorem jacobi_normal (hmin : trace J.h = 0) (hdH : ∀ k, J.gradH k = 0) :
    J.jacobi J.lapNu J.nua = n * J.nua := by
  unfold jacobi; rw [J.lap_normal_minimal hmin hdH]; ring

/-- `L xₐ = 2n xₐ` at a point with `xₐ ≠ 0` holds iff `|A|² = 2n` there. So the identity
`L xᵢ = 2n xᵢ` is not a general fact. -/
theorem jacobi_coord_eq_two_n_iff (hmin : trace J.h = 0) (hx : J.xa ≠ 0) :
    J.jacobi J.lapX J.xa = 2 * n * J.xa ↔ normSq J.h = 2 * n := by
  rw [J.jacobi_coord hmin]
  constructor
  · intro h; exact mul_right_cancel₀ hx (by linarith)
  · intro h; rw [h]

end FrameJet

/-! ### Pointwise identities for the coordinate functions -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- **`∑ₐ xₐ² = |x|² = 1`** for the ambient coordinates `xₐ = ⟨x, bₐ⟩` of a unit vector. -/
theorem sum_sq_coord (b : OrthonormalBasis ι ℝ E) {x : E} (hx : ‖x‖ = 1) :
    ∑ a, ⟪x, b a⟫ ^ 2 = 1 := by
  have h := b.sum_inner_mul_inner x x
  rw [real_inner_self_eq_norm_sq, hx] at h
  simpa [pow_two, real_inner_comm] using h

/-- **`∑ₐ |∇xₐ|² = n`.** The gradient of `xₐ` has components `⟨eₖ, bₐ⟩` in an orthonormal
frame `e₁, …, eₙ` of `T_pΣ`, so `∑ₐ ∑ₖ ⟨eₖ, bₐ⟩² = ∑ₖ |eₖ|² = n`. -/
theorem sum_grad_sq_coord (b : OrthonormalBasis ι ℝ E) (e : Fin n → E)
    (he : Orthonormal ℝ e) : ∑ a, ∑ k, ⟪e k, b a⟫ ^ 2 = n := by
  rw [sum_comm]
  have : ∀ k, ∑ a, ⟪e k, b a⟫ ^ 2 = 1 := fun k => sum_sq_coord b (he.1 k)
  simp [this]

end YauFirstEigenvalue.Submanifold
