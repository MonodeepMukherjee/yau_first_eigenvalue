/-
Copyright (c) 2026 Monodeep Mukherjee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Basic.Real.Basic

/-!
# Jacobi index counts small Laplace eigenvalues (Willmore / Marques–Neves bridge)

For a closed minimal non-totally-geodesic `Σ ⊂ S³`, the Jacobi form is
`Q(u) = ∫|∇u|² − 2∫u² − ∫|A|²u²`. On `V = span{1, eigenfunctions with eigenvalue ≤ 2}` we have
`∫|∇u|² ≤ 2∫u²` and `∫|A|²u² > 0` for `u ≠ 0`, so `Q` is negative definite on `V`. Hence
`index(Σ) ≥ dim V = 5 + N₍<2₎`, where the 5 counts `{1, x₁, …, x₄}`.

With Urbano's theorem (index ≥ 5, equality only for Clifford), a counterexample to Yau's
conjecture has index ≥ 6.

The analysis (Rayleigh bound on `V`, positivity of `∫|A|²u²`) enters as hypotheses. The index is the
supremum of the dimensions of the negative-definite subspaces, valued in `ℕ∞`.
-/

@[expose] public section

namespace YauFirstEigenvalue.JacobiIndex

open Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `Q` is negative definite on the subspace `W`. -/
def NegDefOn (Q : LinearMap.BilinForm ℝ E) (W : Submodule ℝ E) : Prop :=
  ∀ w ∈ W, w ≠ 0 → Q w w < 0

/-- Morse index: supremum of the dimensions of the negative-definite subspaces. -/
noncomputable def morseIndex (Q : LinearMap.BilinForm ℝ E) : ℕ∞ :=
  ⨆ (W : Submodule ℝ E) (_ : NegDefOn Q W), (finrank ℝ W : ℕ∞)

/-- A negative-definite subspace bounds the index from below. -/
theorem finrank_le_morseIndex {Q : LinearMap.BilinForm ℝ E} {W : Submodule ℝ E}
    (hW : NegDefOn Q W) : (finrank ℝ W : ℕ∞) ≤ morseIndex Q :=
  le_iSup₂_of_le (f := fun W (_ : NegDefOn Q W) => (finrank ℝ W : ℕ∞)) W hW le_rfl

/-- Jacobi form `Q = D − 2M − P` (Dirichlet, mass, `|A|²`-weighted mass) is negative definite on
any subspace where the Rayleigh quotient is `≤ 2` and `P` is positive. -/
theorem negDefOn_jacobi (D M P : LinearMap.BilinForm ℝ E) (V : Submodule ℝ E)
    (hRay : ∀ u ∈ V, D u u ≤ 2 * M u u) (hP : ∀ u ∈ V, u ≠ 0 → 0 < P u u) :
    NegDefOn (D - 2 • M - P) V := by
  intro u hu hne
  have h1 := hRay u hu
  have h2 := hP u hu hne
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
  linarith

/-- **Index count.** If `V` (Rayleigh ≤ 2, `P > 0` on it) has dimension `5 + N`, then the
Jacobi index is at least `5 + N`. -/
theorem five_add_le_index (D M P : LinearMap.BilinForm ℝ E) (V : Submodule ℝ E) (N : ℕ)
    (hRay : ∀ u ∈ V, D u u ≤ 2 * M u u) (hP : ∀ u ∈ V, u ≠ 0 → 0 < P u u)
    (hdim : finrank ℝ V = 5 + N) :
    ((5 + N : ℕ) : ℕ∞) ≤ morseIndex (D - 2 • M - P) := by
  rw [← hdim]; exact finrank_le_morseIndex (negDefOn_jacobi D M P V hRay hP)

/-- **Yau from low index.** If the Jacobi index is at most 5, there is no eigenvalue in `(0, 2)`
(`N = 0`). -/
theorem no_small_eigenvalue_of_index_le_five (D M P : LinearMap.BilinForm ℝ E)
    (V : Submodule ℝ E) (N : ℕ)
    (hRay : ∀ u ∈ V, D u u ≤ 2 * M u u) (hP : ∀ u ∈ V, u ≠ 0 → 0 < P u u)
    (hdim : finrank ℝ V = 5 + N) (hind : morseIndex (D - 2 • M - P) ≤ 5) : N = 0 := by
  have h := (five_add_le_index D M P V N hRay hP hdim).trans hind
  have : 5 + N ≤ 5 := by exact_mod_cast h
  omega

/-- A Yau counterexample (`N ≥ 1`) has Jacobi index at least 6. -/
theorem six_le_index_of_counterexample (D M P : LinearMap.BilinForm ℝ E)
    (V : Submodule ℝ E) (N : ℕ) (hN : 1 ≤ N)
    (hRay : ∀ u ∈ V, D u u ≤ 2 * M u u) (hP : ∀ u ∈ V, u ≠ 0 → 0 < P u u)
    (hdim : finrank ℝ V = 5 + N) : (6 : ℕ∞) ≤ morseIndex (D - 2 • M - P) := by
  refine le_trans ?_ (five_add_le_index D M P V N hRay hP hdim)
  exact_mod_cast (by omega : 6 ≤ 5 + N)

end YauFirstEigenvalue.JacobiIndex
