# Categorical attack: the gap as right orthogonality

**Verdict: Yau's conjecture is not proved.** The categorical layer organizes the problem and
removes the odd sectors of symmetric hypersurfaces. It does not create a spectral gap.

## Setup

A spectral object is `(V, T)`: an algebra over the identity functor of `ModuleCat ℝ`, with
`T = -Δ`. `Gap c X` says there is no eigenvalue `μ ≠ 0` with `μ < c`. Yau is `Gap n`.

![map](../visuals_categorical/category_map.png)

## Kernel-checked statements

| Lean | Statement |
| :-- | :-- |
| `homLineEquiv` | `Hom(line μ, X)` is the `μ`-eigenspace |
| `gap_iff_hom_eq_zero` | `Gap c` is right orthogonality to the lines `0 ≠ μ < c` |
| `gap_of_injective`, `gap_extension`, `gap_pi` | closed under subobjects, extensions, products |
| `gap_iff_sectors` | with involutive symmetries: gap ⟺ invariant sector and odd sectors |
| `gap_iff_gap_invariant` | reflections of `Σ`: gap ⟺ gap on invariant functions |
| `not_gap_line` | the formal properties alone give no gap |

Sources: [`SpectralCategory`](../YauFirstEigenvalue/Categorical/SpectralCategory.lean),
[`SymmetryReduction`](../YauFirstEigenvalue/Categorical/SymmetryReduction.lean).

## What is and is not new

- The mathematics is elementary. That eigenfunctions below `n` are reflection-invariant was
  already in the repository (`NodalBalance.eigenfunction_reflection_invariant`).
  `gap_iff_gap_invariant` restates it as an equivalence of gaps.
- Green's identity on nodal domains (`hnodal`) stays a named hypothesis.
- Functorial arguments move a gap between objects. They need a source that already has one, and
  embeddedness does not appear in the category. A generic `Σ` has no symmetry, so nothing reduces.

## Illustration: the Clifford torus

Here the conjecture is classical. A finite-difference Laplacian on each of the 16 parity sectors
matches `2(j² + l²)` to within 0.004 ([data](clifford_sectors.json)).

![gallery](../visuals_categorical/sector_gallery.png)
![ladder](../visuals_categorical/sector_ladder.png)

Reproduce: `pip install numpy matplotlib && python3 numerics/categorical_figures.py`
