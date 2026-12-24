# Ten attacks on Yau's first eigenvalue conjecture

**Status: the conjecture is not proved here, and no counterexample was found.**

These are short sharpness tests, not long campaigns. A lower bound that is meant to prove
λ₁ = n must return n on the Clifford torus (n = 2, λ₁ = 2, area 2π², flat). Values come from
[`numerics/ten_attacks.py`](../numerics/ten_attacks.py).

| # | Route | Test | Outcome |
| :-: | :-- | :-- | :-- |
| 1 | Ricci-condition flat metric (\|A\|²/2) g on minimal surfaces in S³ | λ₁(g) ≥ min(\|A\|²/2) · λ₁(flat) | Sharp on the Clifford torus, void for genus ≥ 2: the factor vanishes at umbilics |
| 2 | Zhong–Yang diameter bound π²/d² (needs Ric ≥ 0) | d = π | gives 1, not 2 |
| 3 | Boundary-eigenvalue estimates for Σ = ∂Ω with convex boundary | needs second fundamental form ≥ k > 0 | hypothesis fails: principal curvatures are ±1 |
| 4 | Lévy–Gromov comparison of Σ with the round Sⁿ | half-area cut, length / area | torus 0.450 < sphere 0.5: comparison is false |
| 5 | Brendle's sharp Sobolev inequality for Faber–Krahn on nodal domains | half torus | vacuous: ∫\|H\| = 19.7 already exceeds 2√π\|D\|^½ = 11.1 |
| 6 | Bochner on Σ with \|A∇u\|² ≤ ((n−1)/n)\|A\|²\|∇u\|² | λ ≥ n − max\|A\|² | gives 0; by the Simons gap it beats n/2 only on the equator |
| 7 | Unit normal ν of Σ ⊂ S³ as test functions | λ₁ ≤ ∫\|A\|²/area = 2 + 8π(g−1)/area (needs ∫ν = 0) | an upper bound, weaker than λ₁ ≤ n for g ≥ 2 |
| 8 | Yang-type universal inequalities for minimal Σ ⊂ Sᴺ, first index | λ₁² ≤ n λ₁ | only λ₁ ≤ n |
| 9 | Homogeneous harmonic functions on the cone over Σ | degree a with a(a+n−1) = λ | λ ≥ n ⇔ a ≥ 1: a restatement, no new inequality |
| 10 | Two-sided Reilly at a free parameter μ | λ ≥ n/2 + nμ(1−μ/(n+1))F/(2W) | λ > n/2 for 0 < μ < n+1; no uniform gain (below) |

The hand arguments behind 1–9 use classical theorems that are not formalized here.

## Attack 10

`HessianResonance.two_sided_identity` gives (2λ − n)W = T + nμ(1 − μ/(n+1))F with T ≥ 0.
Dropping only T gives the bound in the table, formalized as `tuned_lower_bound` and `half_dim_lt`
in [`TunedReilly`](../YauFirstEigenvalue/Inequalities/TunedReilly.lean). The hypotheses are the
identity itself, T ≥ 0, W > 0 and, for strictness, F > 0.

On the coordinate eigenfunctions of the Clifford torus the bound is about 1.996 at μ = 2.99 and
tends to 2 as μ → 3. **This is an artifact of the test.** At μ = n+1 the extension of a coordinate
is the coordinate itself, so W → 0 and F/W blows up. For an eigenfunction orthogonal to the
coordinates, as any counterexample is, the resonant problem is solvable and the correction
goes to 0. On non-coordinate modes of the torus the best value over μ is far from sharp:

| mode (m, l) | true λ | best bound |
| :-- | --: | --: |
| (1, 1) | 4 | 1.09 |
| (2, 0) | 8 | 1.07 |
| (2, 1) | 10 | 1.04 |

**Not new.** Model 8 of [`docs/GEOMETRIC_MODELS.md`](../docs/GEOMETRIC_MODELS.md) (Helmholtz–Reilly),
added to `main` while these tests were being prepared, states the same identity and draws a bound
between n/2 and n from it. Improvements of Choi–Wang above n/2 are also in the literature
(Duncan–Sire–Spruck, arXiv:2308.12235, and later work).

## Reproduce

```bash
python3 numerics/ten_attacks.py
```
