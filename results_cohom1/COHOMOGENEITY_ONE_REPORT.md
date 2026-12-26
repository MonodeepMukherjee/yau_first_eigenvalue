# Cohomogeneity-one attack on Yau's first eigenvalue conjecture

**Status: the conjecture is not proved in general.** λ₁ = n is proved for two symmetric families,
one of them the Carlotto–Schulz hypertori in every dimension. The part about ordinary differential
equations is checked in Lean; §5 lists what is not. Not peer reviewed.

## 1. Results

Σⁿ ⊂ Sⁿ⁺¹ ⊂ ℝ^k₁ × ℝ^k₂ × ℝ is closed, minimal and invariant under O(k₁) × O(k₂), where
k₁ + k₂ = n + 1 and kᵢ ≥ 2. It is given by its profile curve γ = (r₁, r₂, z), rᵢ ≥ 0, in a quarter
of S².

* **A. Arcs.** If γ is an arc along which z changes sign once, then λ₁(Σ) = n. Every embedded arc
  has this property (§3). So Yau's equality holds for every embedded Σ of this kind whose profile
  curve is an arc, for example for Hsiang's minimal hyperspheres with this symmetry.
* **B. Closed curves.** If γ is closed and symmetric under z ↦ −z, and
  h = √(k₂−1) r₁ − √(k₁−1) r₂ changes sign once on its upper half, then λ₁(Σ) = n. If γ is embedded
  and also symmetric under r₁ ↔ r₂, the condition on h holds automatically. This covers the
  hypertori S^(k−1) × S^(k−1) × S¹ ⊂ S^(2k) of Carlotto and Schulz for **every k ≥ 2**.
* **C. Perdomo's criterion.** For the curves in B with both symmetries, let w solve
  (V w′)′ + n V w = 0 with w = 1, w′ = 0 at a point on z = 0. Then w′ > 0 after one period. This was
  known in floating-point arithmetic for k ≤ 260.

Embeddedness is needed: immersed curves of the same kind have λ₁ far below n (§4).

![Profile curves](../visuals_cohom1/profile_curves.png)

## 2. Proof

Let V = r₁^(k₁−1) r₂^(k₂−1) and mᵢ = kᵢ − 1. An eigenfunction U(s) Y₁ Y₂, with spherical harmonics Yᵢ
of degree lᵢ, solves −(V U′)′ = (λ − Σ lᵢ(lᵢ + mᵢ − 1)/rᵢ²) V U. The curve itself supplies the
comparison functions:

    −(V rᵢ′)′ = (n − mᵢ/rᵢ²) V rᵢ,    −(V z′)′ = n V z,    −(V h′)′ = (n + √(m₁m₂)/(r₁r₂)) V h.

Assume λ < n.

1. **Some lᵢ ≥ 1.** The radius rᵢ > 0 solves an equation with a larger potential, so U = 0.
2. **U invariant.** U has mean zero, so it takes both signs. No nodal interval of ±U can lie where a
   comparison function has one sign, by the same argument. If the comparison function changes sign
   only at c, both a positive and a negative nodal interval contain c. Contradiction.
3. **Arcs.** Use z in step 2. V = 0 at the ends, so there are no boundary terms.
4. **Closed curves.** The part of U that is odd under z ↦ −z vanishes on the mirror and is excluded
   by z > 0. The even part has no flux through the mirror, and h excludes it as in step 2.
5. **The crossing in B.** If h(s) = 0, then r₁ = r₂ there, so γ(s) is fixed by the exchange
   s ↦ L − s of the upper half [0, L]. As γ is embedded, s = L/2.
6. **C.** Split w on [0, L] into its even and odd part about L/2. The even part is a multiple of z,
   so the odd part o has o(0) > 0, o(L/2) = 0 and o′(0) = w′(L)/2. Comparing o with ±h > 0 on the
   first nodal interval of o gives w′(L) < 0, and w′(2L) = −2 w′(L).

There is also a version on Σ itself, without separation of variables. By `NodalBalance`, a nodal
domain with λ < n meets every great sphere, so u takes both signs on **every** section Σ ∩ v^⊥. It is
also even under all reflection symmetries. If these act transitively on *one* section, then λ ≥ n.
In case A the section z = 0 is a single orbit S^(k₁−1) × S^(k₂−1).

For arcs the condition in A is sharp. By Sturm oscillation, if z changes sign j times, exactly
j − 1 invariant eigenvalues lie in (0, n).

## 3. Why embedded arcs cross z = 0 once

This is the two-piece property: a great sphere cuts an embedded minimal hypersurface that is not
totally geodesic into exactly two pieces (Ros for n = 2, Choe–Soret in general). If γ is symmetric
under z ↦ −z, it is elementary and proved in Lean (`oneCrossing_of_mirror`).

Direct argument for profile curves (a sketch, not formalized). They are geodesics of V² g on the
quarter sphere D, and E = {z = 0} is one of them. Let γ ≠ E be an embedded arc; it splits D into two
closed sides. Since ∫ V z = 0 on γ, it meets E at some point p. In each side take a shortest path σ
from p to ∂D. If z ≢ 0 on σ, vary σ by z on the first nodal interval J from p: the second variation
is −∫_J V|A|²z² < 0 unless σ is totally geodesic, which means σ ⊂ E. So both shortest paths lie in E.
They differ, as γ ≠ E, so E is their union, and E meets γ only at p. In the same way a closed
embedded γ meets E exactly twice.

Consequence for closed embedded curves without any symmetry (not formalized): z has two zeros on γ,
so n is the first or second positive invariant eigenvalue, λ₁ or λ₂. If h also has two zeros, then
n = λ₁: h has eigenvalue n for an operator with a strictly smaller potential, so n ≤ λ₂′ < λ₂.

## 4. Numerics

40 curves found by shooting; cubic finite elements for the spectrum; sectors with l₁ + l₂ ≤ 2.
`j` and `h` count the sign changes of z and h on the whole curve.

| Profile curve | (k₁, k₂) | curves | j | h | eigenvalues in (0, n) | λ₁ |
| :-- | :-- | --: | :-: | :-: | :-: | :-- |
| embedded arc | (2,2) (2,3) (3,3) (3,4) | 9 | 1 | 2–7 | 0 | n |
| immersed arc | (2,2) (3,3) | 18 | 2–4 | 4–13 | j − 1 | 0.00005 … 0.38 |
| embedded closed | (2,2) (3,3) (4,4) (10,10) (100,100) (2,3) (2,4) (3,6) | 8 | 2 | 2 | 0 | n |
| immersed closed | (2,2) (3,3) (4,4) (2,3) (2,4) | 5 | 2 | 6 | 1 | 0.07 … 0.18 |

* On embedded curves λ₁ = n up to a relative error of 5·10⁻⁸, with multiplicity n + 2.
* In every other sector the lowest eigenvalue is ≥ n on all 40 curves (step 1 needs no embeddedness).
* All 40 eigenfunctions with 0 < λ < n take both signs on z = 0.
* w′(T) > 0 on the 8 embedded closed curves and < 0 on the 5 immersed ones. For k = 2 it is 5.8188;
  Perdomo gives 5.82. The quarter period 0.728035 also agrees.
* For (4,4) and (4,5) the search, over arcs that start at height z ≥ 0.08 and cross z = 0 once,
  finds no hypersphere. This agrees with the theorem of Cheng, Lai and Wei for k₁, k₂ ≥ 4.

Floating-point results without rigorous bounds. The proofs do not use them.

## 5. Lean, and what is not formalized

Standard axioms only.

| Theorem | Content |
| :-- | :-- |
| `MinimalProfile.coord_solves`, `cone_solves` | the equations of rᵢ, z and h |
| `eq_zero_of_changesSignOnce` | step 2 |
| `isLeast_dim_of_arc` | A |
| `isLeast_dim_of_double`, `isLeast_dim_of_exchange` | B |
| `deriv_period_pos` | C |
| `isLeast_dim_clifford` | A for S^p × S^(q+1): its hypotheses can be satisfied |
| `SectionCriterion.dim_le_of_one_orbit`, `dim_le_of_exchange` | the version on Σ itself |

| `isLeast_rayleigh_of_arc`, `isLeast_rayleigh_of_exchange` | A and B over all test functions of mean zero, not only separated ones |
| `dim_mul_noninvariant_le_energy` | on every profile curve, functions without invariant part have Rayleigh quotient ≥ n |
| `isLeast_rayleigh_cert12`, `cert13`, `cert25` | λ₁ = n for S¹×S²×S¹, S¹×S³×S¹, S²×S⁵×S¹, from interval bounds on the curve |

Files: `YauFirstEigenvalue/Inequalities/CohomogeneityOne.lean`, `SectionCriterion.lean`,
`OrbitRayleigh.lean`, `RayleighCertificate.lean`, `ProfileCertificates.lean`.

Not formalized:

* the formula |∇u|² = u_s² + Σᵢ |∇ᵢu|²/rᵢ² for the metric of Σ, and the first eigenvalue of the round
  spheres (fields of `OrbitForm`);
* the two-piece property for arcs without a mirror symmetry;
* the existence, embeddedness and symmetry of the Carlotto–Schulz curves, which are cited.

## 6. Literature

Only abstracts and search summaries were available while writing this, not the papers. A brief
search found no proof of A, B or C; that is not a claim of novelty.

* Carlotto, Schulz: *Minimal hypertori in the four-dimensional sphere*,
  [arXiv:2109.11768](https://arxiv.org/abs/2109.11768).
* Perdomo: *The stability index and Yau's conjecture for Carlotto–Schulz minimal hypertori*,
  [arXiv:2508.09104](https://arxiv.org/abs/2508.09104) and part II,
  [arXiv:2606.16980](https://arxiv.org/abs/2606.16980): the criterion in C, and numerics for
  2 ≤ k ≤ 260.
* Yu: a computer-assisted proof for these hypertori that is stated as conditional,
  [Zenodo 24910822](https://zenodo.org/records/24910822).
* Cheng, Lai, Wei: *Minimal embedded hyperspheres with O(p) × O(q) symmetry*,
  [arXiv:2612.13567](https://arxiv.org/abs/2612.13567): for p, q ≥ 4 only the equator. So for
  hyperspheres A has content only if min(k₁, k₂) ≤ 3.
* Two-piece property: attributed to Ros (1995, n = 2) and to Choe and Soret (n ≥ 3); another proof
  in [arXiv:2004.08358](https://arxiv.org/abs/2004.08358).

## 7. What is missing

A general Σ has no section on which the symmetries act transitively, so nothing here transfers to
it directly. An eigenvalue below n must have an invariant eigenfunction, and on a curve with a mirror
symmetry an even one, so for closed curves only a one-dimensional inequality is open. Next steps, in
order of difficulty: show that h has two zeros on *every* embedded closed
profile curve; replace O(k₁) × O(k₂) by other groups with a two-dimensional orbit space; and use the
fact that u takes both signs on every section when there is no symmetry at all.

## Reproduce

```bash
python3 numerics/cohomogeneity_one.py && python3 numerics/plot_cohomogeneity_one.py
```

```bash
python3 -m pytest -q tests/test_cohomogeneity_one.py
```
