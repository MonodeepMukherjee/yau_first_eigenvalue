# Poincaré attack: spherical manifolds, the Poincaré ball and Riemannian optimization

**Status: Yau's conjecture is not proved.** Each result is marked **[Lean]**, **[paper]** (argument
below, not formalized) or **[numerical]** (floating point, not certified). Not peer reviewed.

![Minimal surfaces in the Poincaré sphere](../visuals_poincare/preview/p1_poincare_cells.jpg)
*8K: [p1_poincare_cells.jpg](../visuals_poincare/p1_poincare_cells.jpg)*

## Summary

"Poincaré" enters in two ways.

1. **The Poincaré homology sphere S³/2I**, a spherical 3-manifold (2I is the binary icosahedral group, of
   order 120). Riemannian optimization finds three embedded minimal surfaces in it, of genus 6, 15 and 20.
   Their first eigenvalues are 92.5, 97.7 and 104.1. Yau's conjecture for their lifts to S³ needs only
   ≥ 2. **[numerical]**
2. **The Poincaré ball**, the space of conformal motions of the sphere. A measure on the sphere is balanced
   exactly when the centre of the ball maximizes an explicit function. **[Lean]**

And one structural fact: if a 2I-invariant minimal surface violated Yau's conjecture, its first eigenvalue
would have multiplicity ≥ 3 or would already appear on the quotient in the Poincaré sphere. The algebra is
**[Lean]**; its application to eigenspaces is **[paper]**.

No counterexample was found. These surfaces are very symmetric, and for such surfaces λ₁ = 2 is already
known (§3), so they are a test of the method and not evidence about surfaces without symmetry.

## 1. Minimal surfaces by Riemannian optimization [numerical]

A finite reflection group W on ℝ⁴ cuts S³ into tetrahedra. Split the four walls into two pairs. A
four-sided patch that separates the two corresponding edges and meets all four walls at right angles
extends by reflection to a closed embedded surface.

* **Search space.** Every vertex moves on a great arc between the two edges, so the constraints hold
  exactly. The only unknown is one angle per vertex.
* **Objective.** The area. Minimal surfaces are *saddles*: moving the patch towards either edge lowers the
  area. So I minimize at fixed mean height, then apply Newton's method with the exact Hessian.
* **Result.** All 13 cases converge, to 12 different surfaces (D4 repeats the B4 surface of genus 17). For
  each one, every start surface that converged (3 to 33 of 33) gave the same saddle, with angles equal to
  about 10⁻¹¹. Each has exactly one direction that lowers the area among W-invariant deformations.

![Gallery](../visuals_poincare/preview/p3_gallery.jpg)
*8K: [p3_gallery.jpg](../visuals_poincare/p3_gallery.jpg)*

| Group | genus in S³ | area | lowest W-invariant eigenvalue | genus in the KPS list |
| :-- | --: | --: | --: | :-- |
| A4 | 6 | 28.616 | 31.07 | yes |
| A4 | 11 | 34.548 | 17.91 | yes |
| A4 | 16 | 36.055 | 25.69 | not found |
| B4 | 17 | 37.601 | 65.01 | yes |
| B4 | 41 | 49.088 | 35.16 | not found |
| B4 | 57 | 50.305 | 45.44 | not found |
| F4 | 73 | 56.096 | 118.27 | yes |
| F4 | 97 | 65.327 | 65.09 | not found |
| F4 | 169 | 67.910 | 102.21 | not found |
| H4 | 601 | 110.784 | 647.27 | yes |
| H4 | 1681 | 148.381 | 386.78 | not found |
| H4 | 2281 | 150.209 | 457.70 | not found |

KPS is the 1988 list of Karcher, Pinkall and Sterling (genus 3, 5, 6, 7, 11, 17, 19, 73, 601). "Not found"
means that a short literature search did not show the genus for this construction. It is **not** a claim
that the surface is new. Genus 17 is in some versions of the list; the survey by Brendle omits it.

![Sweepouts](../visuals_poincare/preview/p5_sweepouts.jpg)
*8K: [p5_sweepouts.png](../visuals_poincare/p5_sweepouts.png)*

## 2. Spectra in the quotients [numerical]

W contains a group Γ that acts freely on S³, so the surface descends to the spherical manifold S³/Γ. For
the group H4, Γ = 2I and S³/Γ is the Poincaré sphere.

| Space | genus there | genus in S³ | λ₁ of the quotient | error estimate | share of the Yang–Yau bound |
| :-- | --: | --: | --: | --: | --: |
| lens space (order 5) | 2 | 6 | 4.670 | 2e-04 | 53% |
| lens space (order 5) | 3 | 11 | 5.159 | 2e-04 | 47% |
| lens space (order 5) | 4 | 16 | 4.724 | 2e-04 | 45% |
| S³/Q₈ | 3 | 17 | 13.451 | 7e-04 | 84% |
| S³/Q₈ | 6 | 41 | 12.135 | 2e-03 | 74% |
| S³/Q₈ | 8 | 57 | 14.311 | 5e-03 | 72% |
| S³/2T | 4 | 73 | 29.829 | 2e-03 | 92% |
| S³/2T | 5 | 97 | 24.304 | 3e-03 | 66% |
| S³/2T | 8 | 169 | 30.584 | 6e-03 | 69% |
| **Poincaré sphere S³/2I** | 6 | 601 | 92.510 | 4e-03 | 85% |
| **Poincaré sphere S³/2I** | 15 | 1681 | 97.711 | 5e-02 | 53% |
| **Poincaré sphere S³/2I** | 20 | 2281 | 104.079 | 3e-02 | 47% |

* The error estimate is the last correction of the h² extrapolation, from grids 16, 32 and 64 per patch.
* The Poincaré sphere itself has first eigenvalue 168: the first 2I-invariant harmonic polynomial has
  degree 12. The computed degrees 12, 20, 24, 30, … agree with Klein's invariants.
* **A side observation.** Yang and Yau proved λ₁ · area ≤ 8π⌊(g+3)/2⌋. The genus-4 surface in S³/2T reaches
  92% of that bound and the genus-6 surface in the Poincaré sphere 85%. Sharper bounds exist for some genera;
  I did not compare with them.

![Quotient spectra](../visuals_poincare/preview/p6_quotient_spectra.jpg)
*8K: [p6_quotient_spectra.png](../visuals_poincare/p6_quotient_spectra.png)*

## 3. Why one patch decides Yau's equality here

On an embedded minimal surface, an eigenfunction with λ < 2 is even under every reflection symmetry
(Lean: `NodalBalance.eigenfunction_reflection_invariant`, with its hypotheses). So below 2 only
W-invariant functions matter, and these live on a single patch. The table in §1 shows that their lowest
eigenvalue is at least 17.9, far above 2. This recovers λ₁ = 2, which Choe and Soret (2009) proved for
surfaces of this kind.

**Check without using the symmetry argument.** On the whole closed surfaces in S³ the lowest nonzero
eigenvalue is 2 with multiplicity 4 (the coordinates), and the next one is at least 4.67.

## 4. Perfect symmetry groups

**Theorem [Lean, `eq_one_of_finrank_le_two`].** An orthogonal representation of a perfect group on a real
space of dimension ≤ 2 is trivial.

*Proof.* The determinant is a homomorphism to a commutative group, so it is 1. Rotations in dimension ≤ 2
commute, so the representation is trivial too. ∎

**Theorem [Lean, `commutator_SL_two_five`].** SL(2,5), which is isomorphic to 2I, is perfect.

**Consequence [paper].** Let Σ ⊂ S³ be a 2I-invariant closed minimal surface. Every eigenvalue of Σ of
multiplicity 1 or 2 is an eigenvalue of Σ/2I in the Poincaré sphere. No reflections are needed. Among the
finite groups that act freely on S³, the perfect ones are 1 and 2I, so this is special to the Poincaré sphere.

## 5. Balancing as optimization on the Poincaré ball

A point a of the unit ball gives a conformal motion of the sphere with factor s_a(x) = (1−|a|²)/|x−a|². For a
probability measure m on the sphere let F(a) = ∫ log s_a dm.

**Theorem [Lean, `balanced_iff_isMax`].** ∫ x dm = 0 if and only if F ≤ 0 = F(0) on the whole ball. It holds
in every real inner product space.

**Theorem [Lean, `ae_antipodal_of_eq`].** If m is balanced and F(a) = 0 for some a ≠ 0, then m lives on the
two points ± a/|a|.

*Proof idea.* With r = |a| and t = ⟨a,x⟩, log s_a = log(1−r²) − log(1+r²−2t) is strictly convex in t on
[−r, r]. Its chord is t · log((1+r)/(1−r))/r, which has mean 0 when m is balanced. ∎

F is, up to sign, the mean Busemann function, and its maximum is the conformal barycentre of Douady and
Earle. That theory is classical; the sharp chord proof and its formalization are the contribution here.

**Meaning for Yau [paper].** If λ < n, Green's identity puts a positive balanced measure on every nodal
domain (`NodalBalance`). So *all* nodal domains of a counterexample have their conformal centre at the
same point, the centre of the ball. This restates the known balancing condition as an optimization
problem. It is necessary, not sufficient.

![Poincaré ball](../visuals_poincare/preview/p4_poincare_ball.jpg)
*8K: [p4_poincare_ball.jpg](../visuals_poincare/p4_poincare_ball.jpg)*

**[numerical]** For all 13 cases I moved the surface by random conformal motions. Riemannian gradient ascent
returned to the right centre with error below 10⁻¹³, in at most 45 steps. The area of the moved surface never
exceeded the original (largest ratio 0.997 over 240 sample points with 0.05 ≤ |a| ≤ 0.9), as the theorem of
Li–Yau and Montiel–Ros requires.

## 6. How the numbers were checked

| Check | Result |
| :-- | :-- |
| Gradient and Hessian against finite differences | agree to about 10⁻⁹ |
| Takahashi: −Δx = 2x in the dual norm, independent of the area code | residual halves with the grid, as linear elements should |
| Euler characteristic of the glued meshes against the formula | equal in all cases |
| Orders of the groups, free action, 2I perfect, invariant degrees | exact |

Two early results were wrong or looked wrong, and are explained:

* The area ratio for H4 first came out above 1. I had sampled 120 of the 14 400 patches. With all patches it
  is below 1.
* On 4 × 4 grids λ₁ was 1.985 (genus 1681) and 1.980 (genus 2281), below 2. On 8 × 8 and 16 × 16 grids it
  becomes 1.99870, 1.99997 and 1.99794, 1.99991: a discretization error. These finer grids use functions
  fixed by a dihedral subgroup of order 10. For genus 601, 1681 and 2281 the full space was used only on the
  4 × 4 grid.

## 7. Limits

* The conjecture stays open for every surface without strong symmetry.
* The surfaces are numerical solutions. No interval arithmetic was used, so existence and embeddedness are
  computed, not proved. Embeddedness of the patch follows from its form as a graph over two edges.
* Not in Lean: the link from surfaces to eigenspace representations, the isomorphism 2I ≅ SL(2,5), and all
  spectra.
* A lower bound for λ₁(Σ/2I) from the ambient gap 168 alone is not known here. The follow-up
  [GAP_REPORT.md](GAP_REPORT.md) shows why Reilly's formula cannot give it, and proves λ₁ ≥ ν − 2 with
  another gap ν.

## 8. Reproduce

```bash
pip install numpy scipy matplotlib pillow pyvista trimesh
python3 numerics/poincare_sphere.py surfaces    # about 2 minutes on 4 cores
python3 numerics/poincare_sphere.py ball        # these two can run at the same time
python3 numerics/poincare_sphere.py whole
python3 numerics/poincare_figures.py            # 8K figures (7680 x 4320) and 3D models
python3 -m unittest tests.test_poincare
bash scripts/verify_headline.sh
```

3D models (GLB with colours, STL for printing): [`models_poincare/`](../models_poincare).

![Genus 601](../visuals_poincare/preview/p2_genus_601.jpg)
*8K: [p2_genus_601.jpg](../visuals_poincare/p2_genus_601.jpg)*

## References

* H. Karcher, U. Pinkall, I. Sterling, [New minimal surfaces in S³](https://projecteuclid.org/journals/journal-of-differential-geometry/volume-28/issue-2/New-minimal-surfaces-in-S3/10.4310/jdg/1214442276.pdf), 1988.
* S. Brendle, [Minimal surfaces in S³: a survey of recent results](https://arxiv.org/abs/1307.6938) (includes Choi–Wang and Choe–Soret).
* J. Choe, M. Soret, First eigenvalue of symmetric minimal surfaces in S³, 2009.
* Y. Zhao, [First eigenvalue of embedded minimal surfaces in S³](https://arxiv.org/abs/2304.06524): λ₁ ≥ 1 + ε(g).
* P. Yang, S.-T. Yau, 1980; P. Li, S.-T. Yau, 1982; S. Montiel, A. Ros, 1986; A. Douady, C. Earle, 1986.
