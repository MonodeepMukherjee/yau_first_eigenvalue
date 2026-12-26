# The Hessian gap on embedded surfaces, and what one mirror changes

**Status: this does not prove Yau's conjecture.** It explains why the Hessian criterion fails on some embedded surfaces, and shows
numerically that with a single mirror symmetry it holds on all ten embedded surfaces tested, including the two where it had failed. Surfaces without
mirror symmetry get no help from this.

![With one mirror the criterion holds](../visuals_gluing/previews/14_even_gap.jpg)

[8K version](../visuals_gluing/14_even_gap_8k.png)

T is the integral of the squared trace-free Hessian, W the energy; both are quadratic in a density φ on Σ
([report](HESSIAN_ATTACK_REPORT.md), [CROSSING.md](../results_gluing/CROSSING.md)). If T ≥ 2W with strict gap for all φ orthogonal to 1 and the
coordinates, then λ₁ = 2.

## 1. The total carries no information, and the splits do not help

For an eigenfunction, T = (2λ − 2)W exactly. So T ≥ 2W for eigenfunctions *is* the conjecture, and measuring T/W only returns λ.
I looked at how T is distributed instead.

* **Between the two sides.** On the Clifford torus, for x₁ extended harmonically, T/W is 5.19 on one side and 0.81 on the other;
  the two sides together give 2. One side alone is not enough. If an isometry of Σ exchanges the sides, and u is even or odd under it, both sides
  carry the same T. Lawson's surfaces have such isometries (half-turns about great circles in Σ).
* **In depth.** T sits close to the surface. On ξ<sub>1,9</sub> about 92% of it lies within distance 0.1, which is 23% of the volume;
  on ξ<sub>2,2</sub> it is 62% in 27%. But the densities that *break* T ≥ 2W have nearly the same profile (94% on ξ<sub>1,9</sub>). So location
  does not tell good densities from bad ones. (1500 random points, a rough measurement.)

## 2. Why some densities break T ≥ 2W

Take two eigenfunctions with gaps a = λᵢ − 2, b = λⱼ − 2 and correlation ρ under the layer potential. **[Lean]** `two_mode_iff`:

> T ≥ 2W on all their combinations  ⇔  |ρ| ≤ 2√(ab) / (a + b).

The bound is small when a is small and b is large. That is what happens on ξ<sub>1,k</sub>: the next eigenvalue tends towards 2 as k grows, while
ρ with a mode near λ = 13 does not decrease (0.12, 0.16, 0.18, 0.19 for k = 5, 9, 17, 24). On ξ<sub>1,24</sub>, |ρ| = 0.186 against a bound of 0.209, and a few more modes finish the job.
The worst density there is 96% modes with λ ≈ 2.12 and 4% high modes, with λ about 21 on average. An eigenfunction has no such mixture.

## 3. Only mirror-even densities matter

Suppose Σ is embedded and symmetric under the reflection in v<sup>⊥</sup>, and −Δu = λu with λ < 2. Then u is even under it: the odd part vanishes on
the mirror, so a nodal domain lies on one side, which is impossible below 2. This argument is known (Choe and Soret use it for
Lawson's surfaces) and was already in Lean here (`eigenfunction_reflection_invariant`). **[Lean]** `dim_le_of_even_gap` combines it with the Hessian identity:

> If T ≥ 2W for all **mirror-even** densities orthogonal to 1 and the coordinates, then λ₁ = 2.

The gap stays an assumption in this theorem. But it is a weaker one than before.

## 4. Measurement **[numerics]**

min T/W on the finest mesh of each surface. "One mirror" is the best single mirror. For "all mirrors" even functions were
computed on one mirror cell.

| Surface | genus | λ<sub>next</sub> | all densities | one mirror | all mirrors |
| :-- | :-: | :-: | :-: | :-: | :-: |
| ξ<sub>1,2</sub> | 2 | 3.04 | 4.06 | 8.47 | 12.80 |
| ξ<sub>1,5</sub> | 5 | 2.42 | 2.72 | 9.52 | 11.03 |
| ξ<sub>1,9</sub> | 9 | 2.25 | 2.27 | 9.65 | 10.51 |
| ξ<sub>1,17</sub> | 17 | 2.15 | **1.98** | 9.68 | 10.15 |
| ξ<sub>1,24</sub> | 24 | 2.12 | **1.87** | 9.68 | 10.00 |
| ξ<sub>2,2</sub> | 4 | 4.33 | 6.59 | 6.59 | 15.25 |
| ξ<sub>2,8</sub> | 16 | 2.64 | 3.22 | 3.22 | 11.73 |
| ξ<sub>3,3</sub> | 9 | 4.23 | 6.35 | 6.35 | 15.69 |
| doubled Clifford torus, 4×4 necks | 17 | 4.52 | 7.01 | 7.01 | 6.97 |
| doubled Clifford torus, 5×5 necks | 26 | 4.07 | 6.15 | 6.15 | 6.09 |
| *control: sheets crossing* | 31 | 0.94 | **−0.12** | 2.05 | 5.62 |

* The criterion failed on ξ<sub>1,17</sub> and ξ<sub>1,24</sub>. **With one mirror it holds there, with room to spare.** The bad densities are odd in
  the mirrors whose normal lies in the (x₃, x₄)-plane. The other mirrors do not help.
* The constant for all mirrors stays near 10 along ξ<sub>1,k</sub>. It does not approach 2 as k grows, up to k = 24.

**Control: a surface with crossings.** The out-of-order surface of genus 31 has λ₁ = 0.94. Its even densities also satisfy the inequality, with
constant 5.6. This is no contradiction: its first eigenfunction is **odd** in the mirror that exchanges the crossing sheets (parity
−1.00 numerically). On an embedded surface that cannot happen, because a mirror symmetry fixes the points on the mirror. **[Lean]** `mirror_fixes`: this uses
injectivity. On the crossing curve it moves a point of one sheet to the other. So for surfaces with mirrors embeddedness is used in two places: here, and in X = 0.

## 5. Limits

* **Nothing new about Lawson's surfaces.** λ₁ = 2 is a theorem of Choe and Soret for them. The point is that the criterion no longer
  has a known embedded counterexample among surfaces with mirrors.
* **Floating point, finite spans.** min T/W is computed among 60–160 eigenfunctions (all densities, one mirror) and 10–34 even ones, so
  it is an upper bound for the true minimum. The first column depends on that number, most of all on the crossing surface: −0.12 with 60, −2.2 with 80.
* **Resolution.** With 60 even modes ξ<sub>1,17</sub> and ξ<sub>1,24</sub> gave values down to −245. That is a mesh artefact: these modes have λ up to 80,000 on
  a cell with 81 vertices, and the layer potential is off by 10–28% from its known size 1/(2√λ). I therefore use at most one mode for every eight
  vertices of a cell. Below that limit the values hardly move (10.04, 10.01, 10.00 with 10, 15, 20 modes on ξ<sub>1,24</sub>).
* **General surfaces.** A surface without mirrors has no even densities to restrict to. There the original criterion is all there is.
  [CHIRAL_GAP.md](CHIRAL_GAP.md) tests it on 15 such surfaces.

## 6. Next question

Is min T/W > 2 on even densities *provable* for embedded surfaces with one mirror? By section 2 it needs two things: even eigenvalues that
stay away from 2, or a small correlation ρ. The first is close to the conjecture itself. The second is a statement about the layer
potential alone.

```bash
python3 numerics/even_gap.py && python3 numerics/even_figures.py
```

Source: J. Choe, M. Soret, *First eigenvalue of symmetric minimal surfaces in S³*, Indiana Univ. Math. J. 58 (2009).
