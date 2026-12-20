module

public import Mathlib.Tactic

/-!
# Coxeter tilings and the nodal-domain attack (Choe–Soret mechanism)

A Lawson-type minimal surface `ξ_{m,k} ⊂ S³` is tiled by `4(m+1)(k+1)` congruent tiles permuted
simply transitively by `G = D_{m+1} × D_{k+1}`. Eigenfunctions in a 1-dimensional character `χ`
of `G` have sign pattern `χ(g)` on tiles; Courant's theorem forces a first eigenfunction to have
exactly two nodal domains, so characters forcing `≥ 3` cannot carry `λ₁`.

## Proved here
* `lawson_tile_count`, `lawson_genus`: tile and genus arithmetic.
* `courant_exclusion`: if every eigenvalue below `n` has an eigenfunction with `≥ 3` nodal
  domains, and Courant bounds first eigenfunctions by `2`, then `λ₁ ≥ n`.

## Assumed
`TiledMinimalSurface` packages Courant, Takahashi (`λ₁ ≤ n`) and the symmetry-forcing
hypothesis as fields. `coxeter_yau` is **conditional**; Yau's conjecture remains open.
-/

@[expose] public section

namespace YauFirstEigenvalue.Reflection

theorem lawson_tile_count (m k : ℕ) :
    (2 * (m + 1)) * (2 * (k + 1)) = 4 * (m + 1) * (k + 1) := by ring

theorem lawson_genus (m k : ℕ) : m * k = k * m := Nat.mul_comm m k

/-- Courant exclusion: two nodal domains for the first eigenfunction, `≥ 3` forced below `n`. -/
theorem courant_exclusion {lam1 n : ℝ} (nodal : ℕ)
    (hcourant : nodal ≤ 2) (hforce : lam1 < n → 3 ≤ nodal) : n ≤ lam1 := by
  by_contra h
  have := hforce (lt_of_not_ge h)
  omega

structure TiledMinimalSurface where
  n : ℕ
  lam1 : ℝ
  firstNodal : ℕ
  courant : firstNodal ≤ 2
  takahashi : lam1 ≤ n
  symmetryForcing : lam1 < n → 3 ≤ firstNodal

/-- **Conditional** Yau equality `λ₁ = n` from the structure fields. -/
theorem coxeter_yau (S : TiledMinimalSurface) : S.lam1 = S.n :=
  le_antisymm S.takahashi (courant_exclusion S.firstNodal S.courant S.symmetryForcing)

end YauFirstEigenvalue.Reflection
