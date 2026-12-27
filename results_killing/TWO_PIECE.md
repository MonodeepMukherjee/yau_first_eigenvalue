# Rotations combined with Ros' two-piece property

**Result.** The combination gives two new necessary conditions and a criterion for λ₁ = n, all in Lean. It does **not** prove Yau's
conjecture: computed surfaces with λ₁ between 0.94 and 1.23 satisfy every condition. An earlier note,
[ORDER.md](../results_gluing/ORDER.md), already pointed that way for the two-piece property alone. Adding rotations does not change it.

**Notation.** As in [KILLING_REPORT.md](KILLING_REPORT.md): f is an eigenfunction with λ < n, Z = {f = 0}, u is the normal part of a
rotation. Rotations are assumed to move every nodal domain (u ≢ 0 there). Ros: if Σ is embedded, every great sphere v<sup>⊥</sup>
leaves Σ connected on each side.

## 1. What follows

> **Theorem C (one rotation decides).** f takes both signs on {u = 0}. So if f is constant on {u = 0} for one rotation, λ ≥ n.

By Theorem B, u changes sign on both nodal domains. They are connected, so each contains zeros of u. No two-piece property is needed.
Lean: `both_signs_on_zero_set`, `dim_le_of_const_on_axis`.

> **Theorem D.** If {u > 0} is connected, Z meets {u > 0}. If this holds for all rotations, the bivector x∧ν of the nodal **set** has the
> origin in the interior of its convex hull.

{u > 0} contains points with f > 0 and with f < 0. Lean: `zero_set_meets_side`, `gauss_nodalSet_surrounds`. With Ros' theorem for
one great sphere, Z lies on both sides of that sphere and is pushed to both sides by the rotation: `zero_set_meets_both`.

In all statements Green's identity is a named hypothesis. In Theorem D connectedness is one too.

## 2. The missing hypothesis is false in general

Ros' theorem is about great spheres. For rotations the same statement would close Theorem D, but **it fails on embedded surfaces**:

- On the glued tori of genus 9 a rotation whose u is a coordinate of one Gauss map leaves two large pieces on one side. The second holds
  24.7% of the area of the surface (24.6% and 24.7% on two meshes). A denser sweep (section 5) finds up to three pieces.
- On Lawson's ξ<sub>2,2</sub> a symmetric choice gives three pieces that touch only in points. The second holds 16%.

So Theorem D gives the full conclusion only for rotations whose sides are connected. In the samples these are most of them.

<p align="center"><a href="../visuals_killing/10_cuts_8k.jpg"><img src="../visuals_killing/previews/10_cuts.jpg" width="820"></a></p>

## 3. The test on surfaces with λ₁ < 2

Per surface: 208 great spheres, up to 406 rotations from the Gauss maps, up to 206 general rotations. "Pieces" is the largest number found on
one side. "Depth" is how deep the centre lies in the image of Z for the first eigenfunction; it must be positive if λ₁ < 2 and all sides
are connected. For the embedded surfaces λ₁ = 2, where only the borderline case applies.

| Surface | embedded | λ₁ | pieces, great spheres | pieces, Gauss maps | depth in S³ | depth of x∧ν |
| :-- | :-: | -: | :-: | :-: | -: | -: |
| Clifford torus | yes | 2 | 1 | 1 | 0.04 | 0.01 |
| Lawson ξ(2,1) | yes | 2 | 1 | 1 | 0.06 | 0.16 |
| Lawson ξ(3,1) | yes | 2 | 1 | 1 | 0.04 | 0.03 |
| Lawson ξ(2,2) | yes | 2 | 1 | 3 | 0.05 | 0.37 |
| Lawson ξ(3,2) | yes | 2 | 1 | 1 | 0.06 | 0.03 |
| glued tori, genus 9 | yes | 2 | 1 | 2 | 0.07 | 0.15 |
| out of order, genus 31 | no | 0.940 | 1 | 6 | 0.52 | 0.10 |
| out of order, genus 49 | no | 1.145 | 1 | 56 | 0.65 | 0.10 |
| out of order, genus 81 | no | 1.229 | 1 | 161 | 0.71 | 0.09 |
| Lawson τ(3,1) | no | 0.745 | 3 | 4 | 0.02 | 0.38 |
| Lawson τ(5,3) | no | 0.248 | 5 | 4 | 0.71 | −0.66 |
| Otsuki 2/3 | no | 0.365 | 2 | 3 | −0.64 | 0.21 |

- **The theorem is never violated.** Over 300 random rotations per surface, Z met every connected side. Also no piece of {f ≠ 0} inside a
  half-sphere failed to reach the great sphere.
- **It has content.** On the Otsuki torus and on τ<sub>5,3</sub> the conclusion fails (negative depth). Their sides are not all connected, as
  the theorem requires.
- **It does not decide.** The three surfaces out of order have one piece on each side of every great sphere tried, their zero set
  surrounds the centre in both senses, and λ₁ < 2. Many small extra pieces for rotations on these surfaces do not help, because
  embedded surfaces have extra pieces too.

<p align="center"><a href="../visuals_killing/11_combined_test_8k.png"><img src="../visuals_killing/previews/11_combined_test.jpg" width="820"></a></p>

## 4. Consequence

If the two-piece property really holds for all great spheres on the surfaces out of order (it was sampled, not proved), then **no argument built
only from minimality, Killing identities, nodal domains and Ros' property can prove λ₁ = n**. Embeddedness has to be used through
something these surfaces lack. They do not separate S³ into two sides, so the natural place is the enclosed region: Reilly's formula with
its boundary term, as in [CROSSING.md](../results_gluing/CROSSING.md).

```bash
python3 numerics/killing_two_piece.py && python3 -m unittest tests.test_killing_yau
```

Figures: `python3 numerics/killing_figures.py cuts combined`. Lean:
[`KillingTwoPiece`](../YauFirstEigenvalue/Inequalities/KillingTwoPiece.lean). Ros' theorem (*A two-piece property for compact minimal surfaces
in a three-sphere*, 1995) is cited from memory.

## 5. Denser sweep **[numerics]**

`numerics/two_piece_sweep.py` ([sweep.json](sweep.json)). The out-of-order surfaces get 2250 great spheres: 1500 random, 750 aimed
just above their highest points. The embedded surfaces get 4000 rotations from the span of the Killing fields.

| Surface | embedded | λ₁ | directions | most pieces on one side | directions with more than one piece |
| :-- | :-: | -: | -: | :-: | -: |
| out of order, genus 31 | no | 0.940 | 2250 great spheres | 1 | 0 |
| out of order, genus 49 | no | 1.145 | 2250 great spheres | 1 | 0 |
| out of order, genus 81 | no | 1.229 | 2250 great spheres | 1 | 0 |
| glued tori, genus 9 | yes | 2 | 4000 rotations | 3 | 2 |
| Lawson ξ(2,2) | yes | 2 | 4000 rotations | 2 | 7 |

- **Great spheres:** no extra piece in 6750 directions on the three crossing surfaces, so Ros' property holds in this sample.
  It is still a sample, not a proof.
- **Rotations:** on embedded surfaces, a few directions give two or three pieces on one side. This makes the
  rotation version of Ros' property fail more often than section 2 suggested.
- **Consequence:** nothing changes for the conclusion. The crossing surfaces stay consistent with every test, and the embedded
  surfaces still have no failing case for λ₁ = 2.
