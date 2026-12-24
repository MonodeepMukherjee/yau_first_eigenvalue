# Dip hunt: does the lowest symmetric eigenvalue ever fall below n?

**Status.** A numerical search with interval-arithmetic certificates. No Lean theorem, and no proof
of Yau's conjecture. In 244 symmetric families, **no embedded minimal hypersurface has a lowest
invariant eigenvalue below `n`**. Dips are common, but every one belongs to a hypersurface that
crosses itself. 40 closed curves are certified in ball arithmetic: 14 embedded ones with
`λ₁^inv = n` exactly, 20 with `λ₁^inv > n`, and 6 immersed ones with a true dip.

Yau's conjecture says that `λ₁ = n` for every closed embedded minimal hypersurface `Σⁿ` of `S^{n+1}`.
An embedded, symmetric `Σ` with an invariant eigenvalue below `n` would disprove it.

![verdict](../visuals_dip/verdict.png)

## Which families

`G` acts on `R^{n+2}` as the isotropy group of a symmetric space of rank 3. A flat 3-space (the
section) meets every orbit orthogonally, and the orbit space of the sphere is a triangle cut out by
mirrors. With root normals `α` of multiplicity `m_α`, the orbit volume is `V(x) = ∏⟨α,x⟩^{m_α}`,
`n = 1 + Σ m_α`, and an invariant `Σ` is a curve `γ` on `S²` with

    γ'' = −γ + κν,   κ = Σ m_α ⟨α,ν⟩ / ⟨α,γ⟩,        −(V U')' = λ V U  for invariant functions U.

The curve is closed, or it is an arc that meets two mirrors at right angles.

| type | example | lowest invariant degree `d` |
| :--- | :--- | :-: |
| `O(k)` (Otsuki), `O(a)×O(b)`, `A₂+ℝ`, `B₂+ℝ`, `G₂+ℝ` | Clifford, Carlotto–Schulz `S¹×S^k×S^k`, `S¹×M` with `M` isoparametric | 1 |
| `O(a)×O(b)×O(c)`, `A₂×A₁`, `B₂×A₁`, `G₂×A₁` | the three-factor hypertori | 2 |
| `A₃` | `SU(4)` acting on its Lie algebra | 3 |
| `B₃` | `SO(3)×SO(k+3)` on 3×(k+3) matrices | 4 |

`d` is the lowest degree of a `G`-invariant polynomial other than `|x|²`.

## Results

| type | groups | embedded arcs | embedded closed | lowest ratio, arcs | lowest ratio, closed | `d` |
| :--- | :-: | :-: | :-: | :-: | :-: | :-: |
| `O(k)` | 6 | 0 | 6 | – | 1.000000 | 1 |
| `O(a)×O(b)` | 28 | 84 | 28 | 1.000000 | 1.000000 | 1 |
| `A₂+ℝ` | 4 | 26 | 4 | 1.000000 | 1.000000 | 1 |
| `B₂+ℝ` | 18 | 165 | 18 | 1.000000 | 1.000000 | 1 |
| `G₂+ℝ` | 2 | 33 | 2 | 1.000000 | 1.000000 | 1 |
| `O(a)×O(b)×O(c)` | 42 | 180 | 42 | 2.060606 | 2.002382 | 2 |
| `A₂×A₁` | 20 | 55 | 20 | 2.090909 | 2.003089 | 2 |
| `B₂×A₁` | 90 | 467 | 90 | 2.011341 | 2.001619 | 2 |
| `G₂×A₁` | 10 | 71 | 10 | 2.009563 | 2.000202 | 2 |
| `A₃` | 3 | 10 | 3 | 3.381028 | 3.053354 | 3 |
| `B₃` | 21 | 45 | 21 | 4.206720 | 4.036173 | 4 |

The survey has 1380 embedded and 3713 immersed curves (the immersed ones are a control group: the
shortest in each family, and the doublings). 3710 of the immersed ones dip below `n`. The ratios
`1.000000` equal 1 to within `10⁻¹¹`. Each group has exactly one embedded closed curve, up to
symmetry, among the curves found.

![doublings](../visuals_dip/doublings.png)

**The near misses are doublings.** A curve that runs along an arc and back describes two parallel
sheets joined by thin necks. A function with opposite signs on the two sheets has a very small
eigenvalue, so this is where a counterexample would most plausibly live. The search looks for these
curves specifically. It found 133 of them, with ratios down to less than `10⁻⁹`. 16 are embedded, and
their ratio is at least 1. All the others cross themselves. The closest call is
`G₂×A₁` (1,1,6), with one crossing and ratio 0.918.

![limits](../visuals_dip/large_n_limits.png)

**Large `n`.** For the closed embedded curves, `λ₁^inv / n` tends to `d`. The Hessian of `−log V` at its
maximum on `S²` has the eigenvalues `(n−1)·d_i`, where `d_i` are the two other invariant degrees
(checked numerically to `10⁻⁹` for six groups in the tests, not derived here). Since the closed curve shrinks to that
maximum like `1/√n`, the limiting problem is a Gaussian one, in which the two coordinates are
eigenfunctions with eigenvalues `n·d_i`. This is a heuristic, not a proof.

![kaleidoscope](../visuals_dip/kaleidoscope_spheres.png)

## Certificates (`numerics/dip_rigorous.py`, `numerics/dip_return.py`)

Everything is computed in Arb balls at 192 bits with an interval Taylor method of order 28. Each step
has an a-priori enclosure from a Picard iteration, and the Lagrange remainder is evaluated on it. For
each curve the script proves:

1. **Existence.** With a mirror: a sign change of the reflection defect over an interval of starting
   angles of width `2·10⁻²²`, with a transversal return for every angle in it. Without a mirror: an
   interval Newton step for the return map, with derivatives from the variational equations.
2. **Embeddedness.** The polar angle about a centre is strictly monotone, and the curve goes around
   once.
3. **Eigenvalue.** Prüfer angles just below and just above the eigenvalue. Without a mirror, the
   trace of the monodromy matrix takes this role.

For families with an invariant coordinate `x₃`, that coordinate is an eigenfunction with eigenvalue
`n`, and the certificate shows that nothing lies in `(0, n)`, so `λ₁^inv = n` exactly.

![certificates](../visuals_dip/certificates.png)

The certificates cover `λ₁^inv` of the listed closed curves only. They do not cover arcs, other
curves in the same family, or non-invariant eigenfunctions. They rely on Arb, on python-flint and on
about 500 lines of Python in this repository, and they are not checked by Lean. Two tests guard the
integrator: it must enclose a solution known in closed form, and the certifier must reject a wrong
eigenvalue. The two methods agree on `O(2)³`, `n = 4`,
so the 41 certificates cover 40 curves.

## A barrier for all families with an invariant coordinate (pen and paper, not in Lean)

Let `V = ρ^{n−1} w(φ)`, where `w` is the volume of an isoparametric family with `g` principal
curvatures. Let `φ*` be the maximum of `w`, `δ = φ − φ*` and `h = ρ sin δ`, the linear function that
vanishes on the minimal leaf. Then

    −(V h')' = n V h + V E,    E = −(1/ρ) [(n−1) sin δ + cos δ · (log w)'(φ)].

Put `q = −(log w)'/(n−1)`. Since `Σ m_i = n−1`, Cauchy–Schwarz gives
`q' = 1 + Σ m_i cot²(·)/(n−1) ≥ 1 + q²`, and `q = 0` at `δ = 0`. So `q ≥ tan δ` for `δ > 0`, `q ≤ tan δ`
for `δ < 0`, and `E` has the sign of `h`.

So `h` is a supersolution at level `n` wherever it is positive. This extends the repository's
`cone_solves` barrier from `O(a)×O(b)` (`g = 2`) to every isoparametric family. The argument of
[the cohomogeneity-one report](../results_cohom1/COHOMOGENEITY_ONE_REPORT.md) then applies unchanged:
if the closed profile curve is symmetric under `x₃ → −x₃` and `h` changes sign once on its upper half,
then `λ₁^inv = n`. It says nothing about non-invariant eigenfunctions.

## False dips, and what they were

The first versions of the search reported dips on embedded curves. All of them were numerical errors:

| symptom | cause | fix |
| :--- | :--- | :--- |
| arcs near a corner at `0.99998 n` | the start offset was as large as the distance to the corner | the offset scales with that distance |
| arcs at `10⁻⁴ n` in 12 families | the halves shot from the two ends did not meet | two-sided Newton, and a test that they meet |
| an "embedded" arc at `0.055 n` | a NaN state was accepted, so half of the curve skipped the embeddedness test | NaN rejected, finiteness checked |
| a closed curve at `0.9998 n` | a uniform Fourier grid did not resolve necks `0.0015` from the walls | adaptive rotation number, which gives `1.000000000` |

One more error went the other way: a grid of 12 phases skipped eigenvalues near `10⁻¹¹` on two immersed
doublings. The monodromy test now has the last word.

Three more errors would have made the results look better than they were:

* **Unsound certificates.** The first interval integrator cut off its top Taylor coefficient, and with
  it the whole remainder. A test against an exact solution exposed this. All certificates were
  recomputed afterwards.
* **Missed arcs.** The search dropped hits that came within `10⁻⁸` of the wall, which lost all arcs in
  dozens of families. Arcs through a symmetric grid point were lost as well.
* **Arcs that do not exist.** Near a stable singular cone, curves arrive at the wall orthogonally up to
  round-off without ever hitting it exactly. The smallest singular value of the Newton matrix tells
  them apart: about `10⁻¹¹`, against `10⁻⁸` or more for real arcs.

The last two rows of the table and these three errors have regression tests.

## Completeness checks

* All embedded arcs of the older [arc survey](../results_arcs/ARC_SURVEY_REPORT.md), which used a different integrator and
  finite elements, are found again with the same lengths and ratios.
* A grid 3.4 times finer finds the same embedded arcs in seven test families.
* A grid of starting points 2.6 times finer finds the same single embedded closed curve in four families
  (`B₃`, `A₃`, `O(2)×O(3)×O(4)` and `B₂×A₁`).
* For all 244 embedded closed curves, a second method (rotation and trace of the monodromy matrix) confirms
  that no eigenvalue lies below the reported one.
* 35 curves stay undecided: their strands cross at an angle below 0.01 rad. All of them have
  at least one computed self-crossing.
* 529 candidate arcs were not confirmed by Newton's method and are not counted. None of them
  looks embedded.

## Relation to the earlier arc survey

That report asked whether `16/7` and `8/3` have a closed form. Both do:

* The arc `x₃ = const` of a product group is `S^{m₀} × S^q`, where the rank-two factor acts on `S^q`
  with `g` principal curvatures. Its ratio is `g(g+q−1)/q`. For `O(2)³` that is `8/3`.
* Arcs that start closer and closer to a corner converge to a singular cone, and their ratio tends to
  `2 + 2/n`. That is `16/7` for `n = 7`. It is a limit: the arcs themselves are slightly above it.

## Limits

* Only `G`-invariant eigenfunctions are tested. `λ₁` itself could be smaller through a non-invariant one.
* Only polar groups with a two-dimensional orbit space are covered. Hypersurfaces with less symmetry, where
  most known examples live, are not.
* The search is not a completeness proof. Arcs longer than 3.5 and closed curves longer than about 7
  are not followed, and curves without a mirror are found only from a finite grid of starting points.
* Infinitely many groups exist. The survey takes small multiplicities and a few large ones.

## Literature

Only search results and abstracts were available while writing this, not the papers. The search
found no computation of `λ₁` for the hypersurfaces `S¹×M`; that is not a claim of novelty.

* Hsiang, Lawson:
  [*Minimal submanifolds of low cohomogeneity*](https://projecteuclid.org/journals/journal-of-differential-geometry/volume-5/issue-1-2/Minimal-submanifolds-of-low-cohomogeneity/10.4310/jdg/1214429775.pdf)
  (1971): the reduction to the orbit space.
* Carlotto, Schulz: *Minimal hypertori in the four-dimensional sphere*,
  [arXiv:2109.11768](https://arxiv.org/abs/2109.11768).
* Lai, Wei: *Minimal hypersurfaces in spheres generated by isoparametric foliations*,
  [arXiv:2603.03676](https://arxiv.org/abs/2603.03676): closed embedded minimal `S¹×M` for every
  isoparametric `M`. These are the closed curves of the families with an invariant coordinate.
* Penskoi: *Extremal spectral properties of Otsuki tori*,
  [arXiv:1108.5160](https://arxiv.org/abs/1108.5160).
* *Minimal hypersurfaces with small first eigenvalue in manifolds of positive Ricci curvature*,
  [arXiv:1512.00105](https://arxiv.org/abs/1512.00105): the title suggests that the round metric
  matters for the conjecture. I did not check how.

## Reproduce

```bash
pip install numpy scipy matplotlib numba python-flint pytest
python3 numerics/dip_hunt.py                 # 20 min on 4 cores, writes results_dip/dip_hunt.json
python3 numerics/dip_rigorous.py             # 6 min on 4 cores, writes results_dip/certificates.json
python3 numerics/dip_figures.py              # visuals_dip/*.png
python3 numerics/dip_explorer.py --three three.module.min.js   # visuals_dip/explorer.html (three.js r170)
python3 -m pytest tests/test_dip_hunt.py
```
