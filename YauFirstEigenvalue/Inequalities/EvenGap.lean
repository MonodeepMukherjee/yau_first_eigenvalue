module

public import YauFirstEigenvalue.Inequalities.NodalBalance
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

/-!
# The Hessian gap is needed only for mirror-even densities

`HessianResonance` shows `T ≥ n W` for *all* densities implies `λ₁ = n`; on some embedded surfaces
that inequality is false. Here the two known steps are combined: below `n` every eigenfunction of
an embedded minimal hypersurface is even under each mirror symmetry (`NodalBalance`), so the
inequality is needed only for even densities.

* `mirror_fixes`: on an embedded surface a mirror symmetry fixes the points on the mirror. For a
  surface that crosses itself this may fail, and then odd eigenfunctions can lie below `n`.
* `dim_le_of_even_gap`: `T ≥ n W` for even densities implies `λ ≥ n`.
* `two_mode_iff`: when a combination of two eigenfunctions breaks `T ≥ n W`.

Numerics: `numerics/even_gap.py`, `results_hessian/EVEN_GAP.md`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace YauFirstEigenvalue.EvenGap

open NodalBalance

section Mirror

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Where embeddedness enters.** If `x` is injective and `s` induces the reflection in `v^⊥`, then
`s` fixes every point of the surface on the mirror. -/
theorem mirror_fixes {x : X → E} (hinj : Function.Injective x) {v : E} {s : X → X}
    (hs : ∀ p, x (s p) = x p - (2 * ⟪x p, v⟫_ℝ / ⟪v, v⟫_ℝ) • v) (p : X) (hp : ⟪x p, v⟫_ℝ = 0) :
    s p = p :=
  hinj (by rw [hs, hp]; simp)

end Mirror

section Criterion

open MeasureTheory

variable {E X ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] {A : Measure X} [A.IsOpenPosMeasure] {x : X → E}
  {n lam : ℝ} {u : X → ℝ}

/-- **The mirror version of the Hessian criterion.** `x` is an embedded minimal hypersurface with
mirror symmetries `s i`, `V` its `lam`-eigenspace and `D ⊇ V` the densities orthogonal to the
constants and the coordinates (`lam ≠ 0, n`). `hid` is the two-sided Reilly identity at resonance
and `hgap` the Hessian gap, **for even densities only**; this is an assumption. Then `n ≤ lam`. -/
theorem dim_le_of_even_gap (V D : Submodule ℝ (X → ℝ)) (hVD : V ≤ D) (hx : Continuous x)
    (hinj : Function.Injective x)
    (hnodal : ∀ w ∈ V, w ≠ 0 → ∃ N, NodalDomain A x n lam w N ∨
      NodalDomain A x n lam (fun p => -w p) N)
    (v : ι → E) (hv : ∀ i, v i ≠ 0) (s : ι → X → X) (hinv : ∀ i p, s i (s i p) = p)
    (hs : ∀ i p, x (s i p) = x p - (2 * ⟪x p, v i⟫_ℝ / ⟪v i, v i⟫_ℝ) • v i)
    (hV : ∀ i, ∀ w ∈ V, w ∘ s i ∈ V) (W T : (X → ℝ) → ℝ)
    (hW : ∀ w ∈ V, w ≠ 0 → 0 < W w) (hid : ∀ w ∈ V, (2 * lam - n) * W w = T w)
    (hgap : ∀ w ∈ D, (∀ i, w ∘ s i = w) → n * W w ≤ T w) (hu : u ∈ V) (hu0 : u ≠ 0) :
    n ≤ lam := by
  by_contra! hlt
  have heven : ∀ i, u ∘ s i = u := fun i =>
    eigenfunction_reflection_invariant V hx hlt hnodal (hv i) (s i) (hinv i)
      (fun p hp => mirror_fixes hinj (hs i) p hp) (hV i) hu
  have h1 := hgap u (hVD hu) heven
  rw [← hid u hu] at h1
  linarith [le_of_mul_le_mul_right h1 (hW u hu hu0)]

end Criterion

/-- **Two eigenfunctions together.** With `a = λᵢ - n`, `b = λⱼ - n > 0` and the correlation `ρ` of
the two modes under the layer potential, `T - n W` on their span is
`2 a α² + 2 (a + b) ρ α β + 2 b β²`. It is nonnegative iff `((a + b) ρ)² ≤ 4 a b`. -/
theorem two_mode_iff {a b ρ : ℝ} (ha : 0 < a) :
    (∀ α β : ℝ, 0 ≤ 2 * a * α ^ 2 + 2 * ((a + b) * ρ) * α * β + 2 * b * β ^ 2) ↔
      ((a + b) * ρ) ^ 2 ≤ 4 * a * b := by
  constructor
  · intro h
    have h1 := h (-((a + b) * ρ)) (2 * a)
    have h2 : 0 ≤ 2 * a * (4 * a * b - ((a + b) * ρ) ^ 2) := by linarith
    linarith [nonneg_of_mul_nonneg_right h2 (by positivity)]
  · intro h α β
    have h1 : 0 ≤ (2 * a * α + (a + b) * ρ * β) ^ 2 + (4 * a * b - ((a + b) * ρ) ^ 2) * β ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
    refine nonneg_of_mul_nonneg_right (a := 2 * a) ?_ (by positivity)
    linarith

end YauFirstEigenvalue.EvenGap
