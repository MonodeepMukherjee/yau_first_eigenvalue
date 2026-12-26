# The Hessian criterion on surfaces without mirrors

**Status: this does not prove Yau's conjecture.** [EVEN_GAP.md](EVEN_GAP.md) used mirror symmetries to repair the Hessian criterion and left
surfaces without mirrors open. Here the criterion is tested on 15 embedded minimal surfaces that have no mirror. It holds on all of them, with
min T/W ≥ 6.0 where 2 is needed. The reason is not the symmetry: the next eigenvalue of these surfaces is far from 2.

![No mirror, and the criterion still holds](../visuals_gluing/previews/15_chiral_gap.jpg)

[8K version](../visuals_gluing/15_chiral_gap_8k.png)

## 1. How to see that a surface has no mirror

Identify S³ with the unit quaternions. The Gauss map of Σ has a left part x̄N and a right part Nx̄, both with values in S². Rotations of S³
rotate each part. A mirror exchanges them: for the reflection R in q<sup>⊥</sup>,

> conj(Rx) · RN = − q̄ (N x̄) q.   **[Lean]** `left_mirror` in [`MirrorObstruction`](../YauFirstEigenvalue/Inequalities/MirrorObstruction.lean)

So if Σ has a mirror symmetry, the 3×3 matrices ∫ g gᵀ of the left and right part have the same eigenvalues. **If the eigenvalues differ, there is no
mirror symmetry.** Orientation does not matter, since g gᵀ does not see the sign. The test works in one direction only: equal eigenvalues prove nothing.

**The surfaces.** Choe and Soret's desingularizations of k Clifford tori through two common circles, with 4kl half-periods along each circle and
two kinds (±); see [the gluing report](../results_gluing/GLUING_REPORT.md). Four surfaces with mirrors serve as controls, among them (2, 1, −) = ξ<sub>3,3</sub>.

## 2. Results **[numerics]**

All eigenfunctions up to λ ≈ 80–90 were used, which is 215 to 477 of them. The moments are normalized to sum 1. For k, l with both signs in
one row the values agree in the digits shown.

| surface (k, l, kind) | genus | left moments | right moments | mirror? | λ<sub>next</sub> | min T/W | bound 2λ<sub>next</sub> − 2 |
| :-- | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| (2, 1, +) | 9 | 0.18 0.18 0.63 | 0.32 0.34 0.34 | **no** | 4.61 | 7.10 | 7.22 |
| (2, 2, ±) | 17 | 0.21 0.21 0.58 | 0.07 0.47 0.47 | **no** | 4.04 | 6.06, 6.07 | 6.07 |
| (2, 3, ±) | 25 | 0.22 0.22 0.55 | 0.04 0.48 0.48 | **no** | 4.01 | 6.03 | 6.03 |
| (2, 4, ±) | 33 | 0.23 0.23 0.54 | 0.03 0.49 0.49 | **no** | 4.01 | 6.02 | 6.02 |
| (3, 1, +) | 25 | 0.15 0.15 0.70 | 0.32 0.34 0.34 | **no** | 4.51 | 6.89 | 7.03 |
| (3, 1, −) | 25 | 0.15 0.15 0.70 | 0.28 0.36 0.36 | **no** | 4.38 | 6.65 | 6.77 |
| (3, 2, ±) | 49 | 0.19 0.19 0.63 | 0.10 0.45 0.45 | **no** | 4.04 | 6.05 | 6.08 |
| (4, 1, +) | 49 | 0.13 0.13 0.74 | 0.32 0.34 0.34 | **no** | 4.43 | 6.79 | 6.86 |
| (4, 1, −) | 49 | 0.13 0.13 0.74 | 0.31 0.34 0.34 | **no** | 4.40 | 6.69 | 6.80 |
| (5, 1, ±) | 81 | 0.12 0.12 0.77 | 0.31 0.34 0.34 | **no** | 4.29 | 6.52, 6.53 | 6.57 |
| control (2, 1, −) = ξ<sub>3,3</sub> | 9 | 0.19 0.19 0.61 | 0.19 0.19 0.61 | yes | 4.21 | 6.31 | 6.43 |
| control ξ<sub>1,5</sub> | 5 | 0.29 0.29 0.41 | 0.29 0.29 0.41 | yes | 2.45 | 2.77 | 2.90 |
| control doubled torus, 4×4 | 17 | 0.15 0.43 0.43 | 0.15 0.43 0.43 | yes | 4.43 | 6.81 | 6.85 |

For the fourth control ξ<sub>3,3</sub> was built a second time, by Lawson's method: moments 0.19 0.19 0.61 on both sides, min T/W = 6.41 on a coarser mesh.

The two kinds are different surfaces, but for l ≥ 2 they are hard to tell apart: for k = 2 the first eigenvalues differ by 4·10⁻⁴, 5·10⁻⁷ and 10⁻⁹
for l = 2, 3, 4.

## 3. What decides whether the criterion holds

min T/W ≤ 2λ<sub>next</sub> − 2 always holds: insert the next eigenfunction. On every embedded surface computed here and in [EVEN_GAP.md](EVEN_GAP.md) the
true value is close to this bound, at most 0.4 below. **So the criterion fails only where λ<sub>next</sub> is close to 2**, on ξ<sub>1,k</sub>
with large k. There the surface is close to two great spheres. Mirrors help on ξ<sub>1,k</sub> because they remove exactly these low modes.

This agrees with the two-mode condition `two_mode_iff`. On the surfaces without mirrors the correlation ρ of the worst pair is 0.07 to 0.27,
and the allowed value is 0.49 to 0.91.

## 4. Limits

* **λ₁ = 2 is supported here, not proved.** These are floating-point results in finite spans, so min T/W is an upper bound for the true
  minimum. High modes lowered it by at most 0.15.
* **Meshes.** Two meshes were used for most surfaces and agree to 0.15 or better. For genus 81 they give 6.06 and 6.52, so there the value is rough.
  For (2, 4, ±) both runs would use the same mesh; an earlier run with fewer modes gave 6.021 and 6.015 on two meshes.
* **No hard case without mirrors.** A real test would need an embedded surface without mirrors whose next eigenvalue is close to 2, for example one that
  is close to several great spheres. I do not have one. So the case "no mirror **and** λ<sub>next</sub> near 2" stays open.
* The mirror test is numerical as well, but the differences in the table are far larger than the changes between meshes (about 0.05 at most).

## 5. What this says about the method

λ<sub>next</sub> is the smallest eigenvalue apart from the coordinates. If the conjecture failed on some Σ, λ<sub>next</sub> itself would be below 2, and so
would min T/W. The measurements show min T/W ≈ 2λ<sub>next</sub> − 2 with a small loss. So numerically **the criterion is almost the same statement
as λ<sub>next</sub> > 2**, slightly stronger. That makes it a sharp test, but it is not an independent route: a bound for min T/W in terms of
λ<sub>next</sub> would be circular. A proof needs a lower bound for T/W that does not start from the eigenvalues, for instance from the geometry of the
two regions, and that uses X = 0. [THICKNESS.md](THICKNESS.md) has a first bound of this kind.

```bash
python3 numerics/chiral_gap.py && python3 numerics/chiral_figures.py
```

Source of the surfaces: J. Choe, M. Soret, *New minimal surfaces in S³ desingularizing the Clifford tori* ([arXiv:1304.3184](https://arxiv.org/abs/1304.3184)).
