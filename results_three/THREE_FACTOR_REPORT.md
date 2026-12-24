# Three-factor attack: symmetric curves with no invariant coordinate

**Status.** Conditional Lean theorem, plus numerics. For `m = (p, p, p)`, if the profile curve is
embedded and has the two mirror symmetries below, then `λ₁ = n = 3p + 1`
(`ClosedProfile.isLeast_dim_of_permutations`). The curves satisfying those hypotheses are found
numerically for `p = 1, …, 4`, and their existence for every `p` is **not proved**. Nothing here
covers the general conjecture, and I have not established that the result is new.

## 1. Why this family is different

`CohomogeneityOne` treats `O(k₀) × O(k₁)`-invariant hypersurfaces. There the height `z` is an
invariant eigenfunction with eigenvalue `n`, and that forces `λ₁ ≥ n` on invariant functions. With
three factors `O(k₀) × O(k₁) × O(k₂)` no coordinate is invariant, so nothing forces that bound.
The invariant eigenvalues are those of `−(V U')' = λ V U` on the profile curve, with `V = ∏ rᵢ^mᵢ`.
For a closed curve they are periodic. The hypersurface has topology `S^p × S^p × S^p × S¹` and
lives in `S^(3p+2)`, with `n = 3p + 1`.

## 2. The theorem and its proof

`ClosedProfile m L` is a closed unit-speed curve in the octant of `S²` with period `L`.
The statement needs three hypotheses.

* **Embedded:** the curve does not revisit a point except after whole periods.
* **Mirror at 0:** the exchange of radii `0 ↔ 1` reverses the curve about `s = 0`.
* **Mirror at L/3:** the exchange `0 ↔ 2` reverses the curve about `s = L/3`.

Under these, `λ₁ = n`. The proof has four steps.

1. **Cone barrier.** The cone function `h = √mⱼ rᵢ − √mᵢ rⱼ` solves
   `−(V h')' = (n + √(mᵢmⱼ)/(rᵢrⱼ)) V h`. So it is a positive supersolution with potential `≥ n`
   on every arc where it has no zero. Barta's argument then forces an invariant eigenfunction with
   `λ < n` to vanish between two of its zeros on such an arc (`barrier_of_cone`,
   `IsEigenfunction.eq_zero_between`).
2. **Embeddedness gives the zeros of `h`.** At a mirror, the cone function vanishes only at the
   points `a + nL/2`, for integers `n` (`Mirror.crossing`). So the arcs between consecutive
   crossings are barriers (`Mirror.barrier`).
3. **Mirror lemma.** At a mirror of an embedded curve, every invariant eigenfunction with
   `λ < n` is even about it (`IsEigenfunction.even_of_mirror`). The odd part vanishes at the mirror
   point and half a period later, so it vanishes on a whole half period by step 2.
4. **Two mirrors.** The two mirrors at `0` and `L/3` compose to a translation by `2L/3`, so the
   even eigenfunction has period `L/3`. It has a zero in `[0, L/6]`, and the barrier on
   `[−z, −z + L/3]` then forces it to vanish on a full period, a contradiction
   (`isLeast_dim_of_permutations`).

`isLeast_dim_of_barrier` is the general form of step 1: if every two points within one period
bound an arc carrying such a barrier, then `λ₁ = n`. The Lean proof of the permutation theorem uses
`isLeast_dim_of_invariant`, which reduces to invariant eigenvalues, and the non-invariant sectors
are handled by the radii as in `CohomogeneityOne`.

## 3. Numerics: the curves for `m = (p, p, p)`

`numerics/three_factor.py` shoots from the wall `r₀ = r₁` orthogonally and finds the angles `x` at
which the first hit of another wall is orthogonal. Because of the `S₃` symmetry, that hit comes
after length `L/6`, and the closed curve has length `L = 6 t`. There are two orthogonal roots per
`p`. The second is the same curve started at its midpoint, since its half-period angle equals the
first root's `x` to `10⁻⁶`. The table gives the first root, which satisfies the Lean hypotheses.

| p | n | x | L | mirror 0↔1 | mirror 0↔2 at L/3 | closure | min separation (far pairs) | λ₁^inv / n |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| 1 | 4 | 0.252938 | 2.177609 | 1.2e-11 | 1.3e-11 | 4.3e-12 | 0.310 | **2.0725** |
| 2 | 7 | 0.343438 | 1.662595 | 8.9e-12 | 7.7e-12 | 2.2e-11 | 0.238 | **2.0359** |
| 3 | 10 | 0.388673 | 1.395652 | 6.4e-12 | 6.8e-12 | 2.3e-12 | 0.200 | **2.0239** |
| 4 | 13 | 0.416974 | 1.226102 | 5.4e-12 | 3.8e-12 | 1.6e-12 | 0.176 | **2.0179** |

The mirror residuals are maximal distances on the curve, sampled on 801 points, between `γ(L−s)`
and the swapped `γ(s)`. Closure is `|γ(L) − γ(0)| + |T(L) − T(0)|`. The separation is the minimum
distance between points at least `0.15 L` apart in parameter, on 3000 samples. A positive value
is numerical evidence of embeddedness, not a proof. The eigenvalue is the first nonzero eigenvalue
of the periodic piecewise-linear problem, with `N = 1440` elements. For `p = 1` the `N = 720`
value differs by under `10⁻⁵` relative. The ratio decreases towards `2` as `p` grows.

Two things follow from the table. The curves satisfy the Lean hypotheses to about `10⁻¹¹`, which
is the accuracy of the shooting. And the first invariant eigenvalue is about `2n`, not just above
`n`. So `λ₁ = n` for these `Σ`, from the coordinate functions, and the invariant sector is not the
obstruction. Nothing in this table is a proof: existence and embeddedness are numerical.

## 4. Lean inventory

| Declaration | Statement | Status |
| :--- | :--- | :--- |
| `ClosedProfile.isLeast_dim_of_invariant` | `λ₁ = n` if no invariant eigenvalue lies in `(0, n)` | proved |
| `ClosedProfile.isLeast_dim_of_barrier` | `λ₁ = n` if every two points bound a barrier arc | proved |
| `ClosedProfile.barrier_of_cone` | the cone function is a barrier on a zero-free arc | proved |
| `ClosedProfile.IsEigenfunction.even_of_mirror` | invariant eigenfunctions below `n` are even at a mirror | proved, uses `Embedded` |
| `ClosedProfile.isLeast_dim_of_permutations` | `λ₁ = 3p+1` for two mirrors and an embedded curve | proved, conditional on the hypotheses |

Headline restatement: `verify/Headline.lean`, section (13), with `#print axioms` showing only the
three standard axioms. The module is `YauFirstEigenvalue/Inequalities/ThreeFactor.lean` (483 lines).
Every line is under 100 characters, and there is no `sorry`, `axiom` or `admit`.

## 5. Not formalized, and what is missing

* **Existence.** The curves for `p ≤ 4` come from numerical shooting. A proof would need a
  fixed-point argument for the shooting map, and no such argument is given for any `p`.
* **Embeddedness.** The separation test is a sample. The Lean hypothesis `Embedded` is assumed.
* **Other symmetry classes.** No search over non-`S₃`-symmetric closed curves was completed, and
  none over arcs from side to side of the octant. A shooting search from the sides of the octant
  was tried. Its reflection test was not robust enough to publish, so the survey is not reported.
  Exploratory runs of that search, not committed here, found boundary arcs with `λ₁^inv` of about
  `2.2 n` to `2.7 n` for the small `m` tested. Those numbers are not reproducible from the
  repository and are not used.
* **Separation of variables and the Laplacian.** As in `CohomogeneityOne`, the separated equations
  are taken as given and not derived from the Laplacian of `Σ`.

## 6. Literature (brief, from search summaries only)

I did not open the papers. The statements below come from search summaries, so check the sources
before relying on them.

* The conjecture and its status: [Yau's conjecture on the first eigenvalue (Wikipedia)](https://en.wikipedia.org/wiki/Yau%27s_conjecture_on_the_first_eigenvalue).
* Perdomo, stability index and Yau's conjecture for the Carlotto–Schulz two-factor hypertori,
  with a reduction to a one-dimensional Hill operator and numerics for `n ≤ 260`:
  [arXiv:2508.09104](https://arxiv.org/html/2508.09104v2), and Part II
  [arXiv:2606.16980](https://arxiv.org/html/2606.16980). These are the source of the two-factor
  criterion already in `CohomogeneityOne`.
* A search summary attributed to Carlotto–Schulz an expectation of minimal embeddings of
  `S¹ × S^(n−1) × S^(n−1) × S^(n−1)` in `S^(3n−1)`, which is the family here. The search pointed to
  [arXiv:2109.11768](https://arxiv.org/pdf/2109.11768v1) for this, but I did not check the paper.
  No result I found computes `λ₁` for this three-factor family.
* Tang–Yan proved Yau's conjecture for minimal isoparametric hypersurfaces (JDG 2013). Muto,
  Ohnita and Urakawa studied homogeneous minimal hypersurfaces (Tohoku 1984). Neither was checked
  for the `O(k)×O(k)×O(k)` symmetry.

So the result is best described as a conditional extension of the two-factor method to a
three-factor family, with a numerical existence check. Novelty is not established.

## 7. Reproduce

```bash
python3 numerics/three_factor.py          # writes results_three/three_factor.json, about 8 s
python3 -m pytest tests/test_three_factor.py
python3 scripts/verify_and_log.py YauFirstEigenvalue.Inequalities.ThreeFactor \
  YauFirstEigenvalue/Inequalities/ThreeFactor.lean claude-app
bash scripts/verify_headline.sh
```
