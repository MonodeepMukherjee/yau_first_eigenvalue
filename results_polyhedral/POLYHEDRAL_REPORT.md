# Polyhedral attack on Yau's first eigenvalue conjecture

**Status: the conjecture is not proved.** The attack gives a new geometric theorem for one symmetric
class (pinching, §3), exact discrete versions (§2, §5), and a proof that the method in its direct form
stops at genus 1 in S³ (§4). Each result is marked **[Lean]**, **[paper]** (argument below, not
formalized) or **[numerical]**. Nothing here is peer reviewed.

![Skew polyhedra](../visuals_polyhedral/v1_skew_polyhedra.png)

## 1. The idea

Let h be the support function of a convex body K ⊂ ℝⁿ⁺² and H = ∇²h + h g ≥ 0. The mixed cofactor S of
n such tensors is a divergence-free stress on Sⁿ⁺¹. The Alexandrov–Fenchel inequality reads

    ∫ S(∇f,∇f) − (tr S) f² ≥ 0   for all f with ∫ (tr S) f = 0.

* If S is a constant times the metric of Σ, concentrated on Σ, this **is** λ₁(Σ) ≥ n.
* If S = σ dΣ with tr σ = n, it gives λ₁(Σ) ≥ n / max σ.
* If K is a polytope, S lives on a net of great arcs with weights ω. Then "balanced" replaces
  "minimal", and Yau's equality becomes "the vertex form M has exactly one negative direction".

The dictionary for polytopes was already in this repository (`ten_models`, model 1). New here are the
bodies for curved Σ, the pinching theorem, the limits of the method and the explicit families.

## 2. Polyhedral Clifford tori

For two convex polygons P, Q in orthogonal planes, conv(P ∪ Q) gives a balanced torus grid.

* **[Lean]** `duoprismNet_gap`: for the regular N × M grid, all N, M ≥ 3 and all radii, the form is ≥ 0
  on functions of mean zero. So the equality holds at every resolution, not only in the limit.
* **[numerical]** 300 random pairs of irregular polygons: always index 1 and nullity 4.
* **[paper]** Two balls of the minimal radii give S = const · metric, hence λ₁ = n for all Clifford
  hypersurfaces.

![Duoprism tori](../visuals_polyhedral/v2_duoprism_tori.png)

## 3. Pinching, two convex shadows, and the polar body

Σⁿ ⊂ Sⁿ⁺¹ is minimal and O(p+1) × O(q+1)-invariant, p, q ≥ 1. Its profile is an arc (x₁, x₂, x₃) with
regular ends along which x₃ changes sign once. Let c₁ = −ν₁/x₁ and c₂ = ν₂/x₂ be the orbit curvatures
and κ = q c₂ − p c₁ the profile curvature.

**Theorem [Lean, `pinched_of_arc`].** −c₂ ≤ κ ≤ c₁ along the whole arc.

*Proof.* f₁ = c₁ − κ and f₂ = c₂ + κ measure how far the two orbit curvatures move:
c₁′ = −(x₁′/x₁) f₁ and c₂′ = −(x₂′/x₂) f₂. They satisfy a linear second-order system that x₃
compares with. A first zero is impossible where x₃ > 0, and the same holds from the other end.

**Theorem [Lean, `convex_shadows`].** Both radii x₁ and x₂ are concave functions of the height x₃.

**Theorem [Lean, `exists_polar_body`].** With w = (c₁ᵖ c₂^q)^(−1/n) there are curves P = (0, P₁, P₂) and
Q = (Q₁, 0, Q₂) with P − Q = wν, whose Hessians are ≥ 0 and whose crease stress is p! q!/n! times the
identity. The proof evaluates the Beta integral.

**Consequence [paper].** K = conv(O·P ∪ O·Q) is convex and Alexandrov–Fenchel gives λ₁(Σ) = n. The
equality itself was already proved here by separation of variables (`isLeast_dim_of_arc`). New are
the pinching, the shadows and the explicit body, and a proof that needs no separation of variables.
The step from the body to λ₁ is not in Lean.

**Rigidity [paper].** If κ = c₁ or κ = −c₂ at an interior point, then one radius is constant and Σ is a
Clifford hypersurface.

**[Lean, `clifford_hypotheses`]** The hypotheses hold for every Clifford hypersurface.
**[numerical]** They also hold for Hsiang's exotic hyperspheres and for S^(p+1) × S^q in low
dimensions; the stress is constant to 3·10⁻¹⁵ for 12 arcs. Pinching held for all start angles below
the Clifford angle, in four symmetry classes, up to the equator.

![Pinching](../visuals_polyhedral/v4_pinching.png)
![Convex shadows](../visuals_polyhedral/v5_convex_shadows.png)
![Polar bodies](../visuals_polyhedral/v3_polar_bodies.png)

## 4. Why this cannot prove the conjecture directly

**Theorem [paper].** Let Σ ⊂ S³ be closed, embedded and minimal. Let K₁, K₂ be convex bodies, with
support functions C³ up to Σ from each side, whose mixed stress near Σ is σ dΣ with σ > 0. Then Σ is a
great sphere or the Clifford torus.

*Proof.* Off Σ the mixed cofactor of H₁, H₂ ≥ 0 vanishes. So one of them is zero, or both have rank one
with a common direction. If one vanishes on an open part of a side, minimality forces A = 0 there and
Σ is a great sphere. Otherwise the tangential parts give symmetric tensors M± of rank ≤ 1 on Σ. As
σ > 0, M⁺ vanishes nowhere, so its kernel is a line field on Σ. Hence χ(Σ) = 0, and Brendle's theorem
gives the Clifford torus. ∎

So for genus ≥ 2 the stress must spread off Σ or degenerate. Any polyhedral proof needs a different
input there.

**A second warning [Lean, `triangleNet_indexOne_iff`].** Take two triangles in orthogonal planes with
weights ω₁, ω₂ and links ω₃. The net is always balanced and has the two-piece property. But
λ₁ = 1 holds only if ω₃² ≥ ω₁ω₂. So "minimal + two-piece property" does not imply the equality for
nets. Convexity of the lift is an extra hypothesis.

![Countermodel](../visuals_polyhedral/v6_countermodel.png)

## 5. Balanced polyhedral surfaces of high genus

Let W be a finite reflection group on ℝ⁴ with unit wall normals nᵢ and Gram matrix G, and u a point
inside the chamber. With dᵢ = ⟨u, nᵢ⟩ and ωᵢ = (G⁻¹d)ᵢ/dᵢ the edge net of conv(Wu) is balanced
**[paper]**. By Alexandrov–Fenchel it has one negative direction, so its first eigenvalue is 1.

Split the four walls into two pairs {i,j} | {k,l}. The faces of mixed type form a closed embedded
surface: they are faces of a convex polytope, and four of them meet around each vertex.

| Group | order | pairs 01 \| 23 | pairs 03 \| 12 |
| :-- | --: | --: | --: |
| A₄ | 120 | genus 6 | genus 11 |
| B₄ | 384 | genus 17 | genus 41 |
| F₄ | 1152 | genus 73 | genus 97 |
| H₄ | 14400 | genus 601 | (not run) |

Also A₄ with pairs 02 | 13: genus 16. **[numerical]** For every genus listed the code checks
closedness, Euler characteristic, balance, index 1 and nullity 4. Degenerate choices of u include
Coxeter's regular skew polyhedra {4,6|3}, {6,4|3}, {4,8|3}, {8,4|3}.

**[Lean, `rootNet_gap`]** The root polytope of type A gives such a net in every dimension, with equality
exactly for the coordinate functions.

These surfaces are balanced as nets. They are **not** minimal surfaces, and by §4 they do not converge
to minimal surfaces of genus ≥ 2 with a uniform stress.

## 6. Isoparametric hypersurfaces: how much one body gives

**[numerical]** The hull of the two focal manifolds gives a rigorous-type lower bound (evaluated in
floating point). The true value is n (Tang–Yan).

| g | (m₁, m₂) | bound | n |
| :-: | :-: | --: | --: |
| 2 | all tested | n | n |
| 3 | (1,1), (2,2), (4,4), (8,8) | 8/3, 28/5, 104/9, 400/17 | 3, 6, 12, 24 |
| 4 | (1,1), (2,2), (3,4), (4,5) | 3.347, 7.224, 13.068, 17.068 | 4, 8, 14, 18 |
| 6 | (1,1), (2,2) | 4.716, 10.492 | 6, 12 |

For g = 3 the values agree with n − m/(2m+1). All are well above Choi–Wang's n/2, but the direct method
is not sharp for g ≥ 3.

![Isoparametric](../visuals_polyhedral/v7_isoparametric.png)

## 7. Limits

* The conjecture stays open for every Σ without strong symmetry.
* Pinching is proved for arcs only. Closed profile curves (Carlotto–Schulz) are not covered.
* Not in Lean: Alexandrov–Fenchel, the step from the body to λ₁, rigidity, §4's first theorem, and the
  general Coxeter construction.
* By Cheng, Lai and Wei, O(k₁) × O(k₂)-invariant minimal embedded hyperspheres are equatorial for
  k₁, k₂ ≥ 4. So the exotic hyperspheres in §3 occur only when one factor is small.

## 8. Related work

* Hodge index of polytopes: [Izmestiev](https://arxiv.org/abs/0704.0349); tropical currents:
  [Babaee–Huh](https://arxiv.org/abs/1502.00299),
  [Adiprasito–Babaee](https://arxiv.org/abs/1711.02045).
* Spectra of skew polyhedra:
  [Ivrissimtzis, Lange, Liu, Peyerimhoff](https://arxiv.org/abs/2410.02494).
* λ₁ for isoparametric hypersurfaces: [Tang–Yan](https://arxiv.org/abs/1201.0666).
* Invariant minimal hyperspheres: [Cheng–Lai–Wei](https://arxiv.org/abs/2612.13567).

A short literature search did not find the pinching theorem, the convex shadows or a use of
Alexandrov–Fenchel for Yau's conjecture. That is not proof that they are new.

## 9. Files and reproduction

* Lean: [`PinchedProfile`](../YauFirstEigenvalue/Inequalities/PinchedProfile.lean),
  [`PolarBody`](../YauFirstEigenvalue/Inequalities/PolarBody.lean),
  [`PolyhedralNets`](../YauFirstEigenvalue/Inequalities/PolyhedralNets.lean).
* Interactive: [`explorer.html`](../visuals_polyhedral/explorer.html) (download and open; offline).
* 3D models: [`models_polyhedral/`](../models_polyhedral), GLB in colour and watertight STL (mm).
* Data: [`polyhedral.json`](polyhedral.json).

```bash
pip install numpy scipy matplotlib pyvista trimesh
python3 numerics/polyhedral_yau.py && python3 -m unittest tests.test_polyhedral
```

```bash
python3 numerics/polyhedral_figures.py    # needs OpenGL; without a display prefix with xvfb-run -a
```
