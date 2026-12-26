# Morse index and nullity against Yau's first eigenvalue conjecture

**Status: this neither proves nor disproves Yau's conjecture.** It turns the conjecture into an exact statement about the
Morse index, shows which symmetry types could still hide a counterexample, and explains why index and nullity
cannot settle the conjecture without further input.

![Spectral flow](../visuals_index/previews/01_spectral_flow.jpg)

Marks: **[Lean]** accepted by the Lean kernel, with the spectral decompositions as hypotheses · **[paper]** argued here ·
**[known]** from the literature · **[numerics]** floating-point computation, not certified. Nothing here is peer reviewed.

## 1. Setting

Let M be a closed minimal surface in S³, not a great sphere. Its *Jacobi operator* is J = −Δ − 2 − |A|². The *Morse
index* counts the negative eigenvalues of J: the independent directions in which the area decreases. The *nullity*
is the dimension of its kernel.

Yau's conjecture says that −Δ has no eigenvalue in (0, 2) if M is embedded. Let N be the number of such eigenvalues,
with multiplicity. The constant and the four coordinates have eigenvalues 0 and 2.

What is known about a counterexample **[known]**:

* Its genus is at least 2, because genus 0 is the great sphere (Almgren) and genus 1 the Clifford torus (Brendle).
* Its index is at least 7, by a recent preprint of Carlotto on all surfaces of genus ≥ 2. The bound is sharp for Lawson's
  ξ<sub>2,1</sub>.
* Its nullity is at least 6. **[paper]** A rotation field of S³ that is tangent to M generates symmetries of M, and a surface of
  genus ≥ 2 has only finitely many. So the 6-dimensional space of rotation fields injects into the kernel of J.

## 2. An exact formula

Join −Δ − 2 to J by the path −Δ − 2 − s|A|², 0 ≤ s ≤ 1. Since |A|² ≥ 0, eigenvalues only move down. Let F be the number of
values s in (0, 1), with multiplicity, at which one of them passes through 0.

> **Theorem 1 [Lean]** `morseIndex_eq_low_add_flow`, `yau_iff_flow`.
> index(M) = 5 + N + F. So Yau's conjecture holds for M if and only if index(M) = 5 + F.

This replaces the inequality index ≥ 5 + N that was already in this repository. (If 2 has multiplicity m instead of 4, read
1 + m for 5.)

![Index budget](../visuals_index/previews/02_index_budget.jpg)

| Surface **[numerics]** | embedded | index | N | F | nullity |
| :-- | :-: | :-: | :-: | :-: | :-: |
| Lawson ξ<sub>2,1</sub>, genus 2 | yes | 7 | 0 | 2 | 6 |
| Lawson ξ<sub>3,1</sub>, genus 3 | yes | 9 | 0 | 4 | 6 |
| Lawson ξ<sub>2,2</sub>, genus 4 | yes | 13 | 0 | 8 | 6 |
| Lawson ξ<sub>3,2</sub>, genus 6 | yes | 19 | 0 | 14 | 6 |
| two glued Clifford tori (A), genus 9 | yes | 26 | 0 | 21 | 6 |
| Lawson ξ<sub>3,3</sub>, genus 9 | yes | 27 | 0 | 22 | 6 |
| Lawson's torus τ<sub>3,1</sub> | no | 12 | 4 | 3 | 5 |
| Lawson's torus τ<sub>5,3</sub> | no | 20 | 10 | 5 | 5 |
| Lawson's torus τ<sub>9,7</sub> | no | 44 | 24 | 15 | 5 |

* The first two rows agree with the theorem of Kapouleas and Wiygul, index 2g + 3 and nullity 6 for ξ<sub>g,1</sub>.
  I did not check the other embedded rows against the literature.
* For 15 tori τ<sub>m,k</sub> with m ≤ 11 the four numbers come from separate eigenvalue problems, and the formula holds
  every time. The tori have nullity 5, not 6, because they have a one-parameter symmetry.
* ξ<sub>4,1</sub> and ξ<sub>5,1</sub> were left out: the meshes were too coarse for their Jacobi spectrum near 0.

## 3. Symmetry types: where a counterexample could hide

Theorem 1 holds separately for each irreducible representation of the symmetry group of M ("symmetry type").

> **Theorem 2 [Lean]** `finrank_low_le_index`. In each symmetry type, the index is at least the number of eigenvalues ≤ 2.
> A type that contributes nothing to the index has no eigenvalue ≤ 2.

So the index acquits most types without looking at the Laplacian. The remaining *suspects* are the types with more index
than the constant and the coordinates explain. **[numerics]**

| Surface | symmetries used | types | types with index | suspects | largest N the index allows |
| :-- | :-: | :-: | :-: | :-: | :-: |
| ξ<sub>2,1</sub> | 48 | 15 | 4 | 1 | 2 |
| ξ<sub>3,1</sub> | 64 | 19 | 5 | 2 | 4 |
| ξ<sub>2,2</sub> | 72 | 18 | 6 | 3 | 8 |
| ξ<sub>3,2</sub> | 96 | 21 | 8 | 5 | 14 |
| glued tori (A), genus 9 | 64 | 16 | 8 | 7 | 21 |
| ξ<sub>3,3</sub> | 128 | 26 | 11 | 8 | 22 |

For ξ<sub>2,1</sub> there is a single suspect, of dimension 2. The Laplacian then acquits all suspects in the table: the
computed N is 0. For the Lawson surfaces that is a theorem of Choe and Soret, proved with reflections. For surface A, on which I
found no reflection, it rests on the computation alone.

![Jacobi modes](../visuals_index/previews/03_jacobi_modes.jpg)

## 4. Two more bounds

> **Theorem 3 [Lean]** `eigenvalue_gt_of_jacobi`. The j-th eigenvalues satisfy λ<sub>j</sub> > 2 + μ<sub>j</sub>, in every
> symmetry type.

> **Theorem 4 [Lean]** `finrank_nonpos_le_count`. index + nullity ≤ number of eigenvalues of −Δ that are ≤ 2 + max |A|².

With section 1, a counterexample has at least 7 + 6 = 13 eigenvalues of −Δ, counting 0, up to 2 + max |A|².

## 5. Why this does not settle the conjecture

* **The bounds are already used up.** ξ<sub>2,1</sub> has index 7 and nullity 6, exactly the least values possible for a
  counterexample, and yet λ₁ = 2. So no lower bound for index or nullity can separate good surfaces from bad ones.
* **The normal vector gets in the way.** Its four components ν<sub>i</sub> satisfy Jν<sub>i</sub> = −2ν<sub>i</sub>. In a type that
  contains them but no coordinate, Theorem 3 only gives λ > 0. Such a type is a suspect on every surface.
* **The index does not see embeddedness.** τ<sub>3,1</sub> has index 12, less than the embedded ξ<sub>2,2</sub> with 13, but
  N = 4.
* **It treats a surface and its polar alike. [paper]** The Gauss map ν is a minimal surface with metric (|A|²/2)g, possibly branched.
  The equation −Δu = (2 + |A|²)u is the same for both, so they have the same index. For the polar surface, N counts
  the eigenvalues of −Δu = σ|A|²u with 0 < σ < 1. An argument through the index alone would have to work for both at once.

**What remains to prove:** for embedded surfaces, every suspect type must cross zero at some s > 0 and not start below it.
That needs embeddedness, for instance through Reilly's formula as in Choi and Wang.

## 6. Correction to the gluing report

This computation exposed an error in [the previous report](../results_gluing/GLUING_REPORT.md). It described all 16 glued surfaces as
free of mirror symmetry. The genus-9 surface B is Lawson's ξ<sub>3,3</sub>, which has mirror symmetry: a best fit
of the two meshes leaves a distance of 0.0008, while surface A misses by 0.12. Its value λ₁ = 2 was therefore already known.
The other results of that report are not affected.

## 7. Reproduce

```bash
python3 numerics/index_yau.py
```

```bash
python3 -m unittest tests.test_index_yau
```

Figures: `python3 numerics/index_figures.py`, after bundling `numerics/gluing_explorer`. Lean:
[`JacobiIndexFlow`](../YauFirstEigenvalue/Inequalities/JacobiIndexFlow.lean).

## Sources

* A. Carlotto, [There exist no embedded index six minimal surfaces in the round three-sphere](https://arxiv.org/abs/2611.36543) (preprint; I read the abstract and excerpts, not the full text)
* N. Kapouleas, D. Wiygul, [The index and nullity of the Lawson surfaces ξ<sub>g,1</sub>](https://arxiv.org/abs/1904.05812)
* M. Karpukhin, M. Schulz, [Index and nullity of minimal surfaces via representation theory](https://arxiv.org/abs/2610.03023) (also splits the index by symmetry; only the abstract was accessible, so overlap with section 3 is possible)
* M. Gianocca, [Note on energy index and first eigenvalue of minimal surfaces in spheres](https://arxiv.org/abs/2510.11811)
* S. Brendle, [Minimal surfaces in S³: a survey of recent results](https://arxiv.org/abs/1307.6938)
