# Rotations of the sphere against Yau's first eigenvalue conjecture

**Result.** Killing fields give exact identities and one useful theorem, but they do **not** prove the
conjecture. Every identity below is local, so it also holds on minimal surfaces that cross themselves, and those
have λ₁ < 2. An explicit example is checked in Lean. The conjecture stays open.

<p align="center"><a href="../visuals_killing/01_rotation_genus3_8k.jpg"><img src="../visuals_killing/previews/01_rotation_genus3.jpg" width="820"></a><br>
<sub>A rotation of S³ acting on Lawson's surface ξ<sub>3,1</sub>. White: the part along the surface. Colour: the part u across it.</sub></p>

**Notation.** Σⁿ ⊂ Sⁿ⁺¹ is closed and minimal with normal ν, h = −dν. A skew matrix A gives K = Ax, u = ⟨Ax, ν⟩ and the
tangential part Kᵀ. An eigenfunction satisfies −Δf = λf.

## 1. The three proposed routes, checked

| Claim | Verdict | What is true |
| :--- | :--- | :--- |
| Δu + (\|A\|² + n)u = 0 | **Correct** | u lies in the kernel of the Jacobi operator |
| Kᵀ commutes with Δ | **Only if u·h = 0** | [Δ, Kᵀ]f = 2 div(u h(∇f)) for a general rotation |
| Modes k ≥ 1 are raised, so check k = 0 and k = 1 | **Correct for a plane rotation, false for helical ones** | Theorem A; on τ<sub>7,5</sub> the mode k = 8 has λ = 1.736 |
| The flux ∫<sub>Ω</sub>⟨∇f, Kᵀ⟩ = 0 constrains λ | **True but empty** | It holds for every divergence-free field; identity (3) replaces it |
| f with λ < n is orthogonal to all u with weight \|A\|² + n − λ | **Correct, but true for every λ** | It is Green's identity, not an obstruction |
| Counting dimensions leaves no room for f | **False as an argument** | It leaves f on every immersed example tried |
| On ξ<sub>g,1</sub> a rotation is an approximate symmetry, with u at the necks | **True for one rotation of six, in the mean** | Its commutator with Δ grows with g (section 5) |

## 2. Identities

1. **Orthogonality.** ∫ (|A|² + n − λ) u f = 0 for every eigenvalue λ. Lean: `weighted_orthogonality`.
2. **Commutator.** Since K is Killing, the symmetric part of ∇Kᵀ is u h. With the Codazzi equation and H = 0 this gives
   [Δ, Kᵀ]f = 2 div(u h(∇f)). Pairing with eigenfunctions f, g gives (λ<sub>f</sub> − λ<sub>g</sub>) ∫ g Kᵀf = −2 ∫ u h(∇f, ∇g).
   So **∫ u h(∇f, ∇g) = 0 inside each eigenspace**. Lean: `commutator_pairing` (the pairing; the formula for the commutator is
   on paper).
3. **Nodal flux.** Let Ω be a nodal domain with outer normal η. The tensor ∇f⊗∇f − ½(|∇f|² − λf²)g has divergence zero, so
   ½ ∮<sub>∂Ω</sub> |∇f|² ⟨Kᵀ, η⟩ = ∫<sub>Ω</sub> u h(∇f, ∇f). Unlike the plain flux this sees f and the curvature.
4. **Rayleigh quotient.** ∫|∇u|² = ∫(|A|² + n)u² ≥ n∫u². So u never shows λ₁ < n. Lean: `rayleigh_ge`.

<p align="center"><a href="../visuals_killing/09_identities_8k.png"><img src="../visuals_killing/previews/09_identities.jpg" width="720"></a><br>
<sub>Largest relative defect on refined meshes. The flux curve is less regular because it uses four eigenfunctions only.</sub></p>

## 3. Theorem A: a plane rotation protects every mode k ≥ 1

> Let Σⁿ be invariant under the rotation of one coordinate plane. Every eigenfunction φe^{ikθ} with φ invariant and k ≥ 1 has
> **λ ≥ n + k² − 1**. So an eigenfunction with λ < n can be chosen invariant under the rotation.

*Proof.* Let re^{iθ} be the coordinate in that plane. It is an eigenfunction with eigenvalue n, so Δr = (|∇θ|² − n) r with
|∇θ|² = 1/r² ≥ 1. Picone's inequality with r > 0 gives ∫|∇φ|² ≥ ∫(n − |∇θ|²)φ². Hence
∫|∇f|² = ∫(|∇φ|² + k²|∇θ|²φ²) ≥ n∫φ² + (k² − 1)∫|∇θ|²φ². ∎

The proof needs no embeddedness and no ODE, and Σ may have any dimension. The axis r = 0 has codimension 2 in Σ and is removed
by cut-off functions (standard). In Lean (`sector_lower_bound`) the integrated equation for r is a hypothesis.

Two families show what remains, and that both halves matter:

- **Otsuki tori** (plane rotation): 2p − 2 nonzero eigenvalues below 2, all with k = 0.
- **Lawson's τ<sub>m,k</sub>** (helical rotation): in all four immersed cases computed, the invariant functions have λ > 2 and the
  low eigenvalues sit in modes k ≥ 1. The coordinate vanishes inside Σ, so Theorem A does not apply.

<p align="center"><a href="../visuals_killing/07_sectors_8k.png"><img src="../visuals_killing/previews/07_sectors.jpg" width="820"></a></p>

## 4. Theorem B: nodal domains surround the centre under the Gauss maps

> Let λ < n and let Ω be a nodal domain of f. If u ≢ 0 on Ω, then **u changes sign on Ω**. If this holds for all A ≠ 0, the
> bivector x∧ν has 0 in the interior of the convex hull of its image of Ω.

*Proof.* Green's identity gives ∫<sub>Ω</sub>(|A|² + n − λ) f u + ∮<sub>∂Ω</sub>|∇f| u = 0 with positive weights. ∎
Lean: `killing_changes_sign`, `gauss_balanced` (Green's identity is a hypothesis).

In S³ the bivector splits into Lawson's two Gauss maps G₊, G₋ : Σ → S². So neither image of a slow nodal domain fits in a
half-sphere (in the span of the image, if that is only a circle). This is the analogue for rotations of the
[nodal balance](../results_nodal/NODAL_BALANCE_REPORT.md) for coordinates. I found no earlier statement in a short search, which
does not show that it is new.

**A consequence on paper.** Let s = |A|²/2. The metric (1 + s)g has curvature at most 1 (algebra in Lean,
`gauss_metric_curvature_le_one`). By the classical comparison theorem for such metrics, the tool of Barbosa and do Carmo, a *simply
connected* nodal domain with λ ≤ 2 satisfies ∫<sub>Ω</sub>(1 + |A|²/2) > 2π.

<p align="center"><a href="../visuals_killing/04_gauss_images_8k.jpg"><img src="../visuals_killing/previews/04_gauss_images.jpg" width="820"></a></p>

Numerically, on 12 surfaces the centre has depth at least 0.27 for all λ ≤ 2. Some higher eigenfunctions violate the condition, so it
has content. But immersed surfaces with λ₁ < 2 satisfy it.

## 5. Lawson surfaces of high genus

| g | u-share, neck circle | u-share, axis circle | ∫\|∇u\|²/∫u² (neck) | rms of u·\|A\| (neck) | area/π | series |
| -: | -: | -: | -: | -: | -: | -: |
| 3 | 0.168 | 0.924 | 15.1 | 1.17 | 7.265 | 7.307 |
| 4 | 0.128 | 0.960 | 23.4 | 1.32 | 7.426 | 7.446 |
| 6 | 0.088 | 0.985 | 45.4 | 1.56 | 7.600 | 7.604 |
| 8 | 0.065 | 0.993 | 75.7 | 1.76 | 7.690 | 7.692 |
| 10 | 0.050 | 0.997 | 116.3 | 1.95 | 7.747 | 7.748 |

"u-share" is ∫u²/∫|K|². The last column is the expansion 8π(1 − log 2/(2g + 2)) of Charlton, Heller, Heller and Traizet, an
independent check of the meshes. Values are extrapolated from two meshes.

- The rotation **along the circle of necks** becomes tangent, roughly like 1/(2g). At least 98% of ∫u² lies where |A|² > 2.
- The other five do not: their shares tend to values near 1/3 and 1.
- The approximate symmetry **does not help the spectrum**. The commutator is governed by u h, whose size grows. So one cannot
  treat Kᵀ as almost commuting with Δ.

<p align="center"><a href="../visuals_killing/06_necks_8k.png"><img src="../visuals_killing/previews/06_necks.jpg" width="820"></a></p>

## 6. Why these identities cannot prove the conjecture

Take the double cover of the Clifford torus, α ∈ ℝ/4π. It is an immersed minimal torus with |A|² = 2. The function cos(α/2) has
eigenvalue **1/2 < 2** and satisfies every orthogonality relation (Lean: `cover_eigenfunction`, `cover_no_go`, no hypotheses). The
d-fold cover has λ₁ = 2/d², arbitrarily small. Identities (1) to (4) and Theorems A and B are local or hold on every closed surface,
so they pass to all covers.

| Surface | embedded | λ₁ | eigenvalues in (0, 2) | least quotient left by (1) |
| :--- | :-: | -: | -: | -: |
| ξ<sub>1,1</sub>, ξ<sub>2,1</sub>, ξ<sub>3,1</sub>, ξ<sub>4,1</sub>, ξ<sub>2,2</sub>, ξ<sub>3,2</sub> | yes | 1.987 to 2.000 | 0 | same as λ₁ on the mesh |
| τ<sub>3,1</sub> | no | 0.745 | 4 | 0.745 |
| τ<sub>5,3</sub> | no | 0.248 | 10 | 0.248 to 0.552 |
| Otsuki 2/3 | no | 0.365 | 2 | 0.365 |
| Otsuki 3/5 | no | 0.107 | 4 | 0.107 |
| 2-fold, 3-fold cover | no | 0.500, 0.222 | 2, 4 | 0.500, 0.222 |

For ξ<sub>m,k</sub> the exact value is 2 (Choe–Soret); 1.987 is the extrapolated value on ξ<sub>4,1</sub> and shows the discretization
error. "Least quotient" is the smallest Rayleigh quotient of a function that meets the orthogonality relations, over trial λ in [0, 2],
in the span of the computed eigenfunctions. On embedded surfaces the relations never raise it above λ₁.

<p align="center"><a href="../visuals_killing/08_what_is_allowed_8k.png"><img src="../visuals_killing/previews/08_what_is_allowed.jpg" width="820"></a><br>
<a href="../visuals_killing/05_immersed_8k.jpg"><img src="../visuals_killing/previews/05_immersed.jpg" width="820"></a></p>

**What could still work.** Embeddedness has to enter through a global fact, such as the enclosed region (∫<sub>Σ</sub>u = 0 and Reilly's
formula need it). [TWO_PIECE.md](TWO_PIECE.md) combines Theorem B with the other obvious candidate, Ros' two-piece property, and finds
that this is not enough.

## 7. What is proved where

| Statement | Status |
| :--- | :--- |
| Theorems A, B, orthogonality, Rayleigh bound | Lean, with Green's identity or the divergence theorem as named hypotheses |
| No-go example | Lean, no hypotheses |
| Commutator formula, nodal flux | on paper, checked numerically |
| Area bound for simply connected nodal domains | on paper, from a classical comparison theorem |
| Sections 5 and 6, tables | numerical |

## 8. Pictures, models and code

- **8K figures** (7680 × 4320): [`visuals_killing/`](../visuals_killing). Animation: [rotation.mp4](../visuals_killing/rotation.mp4).
- **Interactive**: [`explorer.html`](../visuals_killing/explorer.html) (download and open). Eight surfaces, any rotation, eigenfunctions
  and Gauss maps.
- **3D models**: [`models_killing/`](../models_killing), six coloured GLB files and six STL surfaces. The STL files are surfaces
  without thickness; add a wall before printing.

```bash
python3 numerics/killing_yau.py
```

```bash
python3 -m unittest tests.test_killing_yau
```

Figures: `python3 numerics/killing_figures.py`, after bundling `numerics/killing_explorer`. Models need `trimesh`. Lean:
[`KillingBalance`](../YauFirstEigenvalue/Inequalities/KillingBalance.lean).

## Sources

* S. Charlton, L. Heller, S. Heller, M. Traizet, [Minimal surfaces and alternating multiple zetas](https://arxiv.org/abs/2407.07130)
  (the expansion was taken from search excerpts, not from the full text)
* J. L. Barbosa, M. do Carmo, On the size of a stable minimal surface in R³, Amer. J. Math. 98 (1976) (cited from memory)
* H. B. Lawson, Complete minimal surfaces in S³, Ann. of Math. 92 (1970) (cited from memory)
* Otsuki tori: [ten_models/README.md](../ten_models/README.md); τ<sub>m,k</sub>: [LAWSON_TAU_REPORT.md](../results_lawson_tau/LAWSON_TAU_REPORT.md)
