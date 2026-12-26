# Lawson's surfaces τ<sub>m,k</sub> and Yau's first eigenvalue conjecture

**Status: this does not prove Yau's conjecture.** It answers the question of the conjecture on one
infinite family of minimal tori and Klein bottles in S³, on which both outcomes occur. The embedded
member has λ₁ = 2, as Yau predicts. Every other member crosses itself and has λ₁ < 1. The report then
identifies what makes the difference: a cone angle, with the exact threshold 2π.

![Gallery](../visuals_lawson_tau/t1_gallery.jpg)

To turn the surfaces yourself, download
[`visuals_lawson_tau/explorer.html`](../visuals_lawson_tau/explorer.html) and open it in a browser, or
click on one of the `.stl` files in [`models_lawson_tau/`](../models_lawson_tau).

Every statement carries one of these marks. Nothing here is peer reviewed.

* **[Lean]**: accepted by the Lean kernel, with no `sorry` and no added axiom. The main statements are
  restated in full in [`verify/Headline.lean`](../verify/Headline.lean).
* **[paper]**: the argument is given here but is not formalized.
* **[known]**: taken from the literature.
* **[numerics]**: floating-point computation.

| # | Result | Status |
| :-: | :-- | :-- |
| 1 | λ₁(τ<sub>m,k</sub>) = 2 if and only if τ<sub>m,k</sub> is embedded; otherwise λ₁ < 1 | Lean |
| 2 | Explicit lower and upper bounds that close in on λ₁ ≈ 4K/(m²E) as m grows | Lean |
| 3 | Embedded minimal tori with cone angles 2πα, 2πβ have λ₁ ≥ 2 if and only if α, β ≤ 1 | Lean for λ₁, paper for the geometry |
| 4 | On the immersed tori, every eigenvalue between 0 and 2 breaks the rotational symmetry | Lean |
| 5 | Two exact solutions, −Δf = tanh f and −Δg = tan g | Lean |
| 6 | λ₁ of all 180 surfaces with m ≤ 24, in agreement with the bounds | numerics |

## 1. The surfaces

For coprime integers m ≥ k ≥ 1 Lawson defined

    τ_{m,k}(x, y) = (e^{imx} cos y, e^{ikx} sin y)  ∈  S³ ⊂ ℂ².

* **Ruled.** Every curve x = const is a great circle. It joins a point of the circle z₂ = 0 to a point of
  the circle z₁ = 0. While x runs from 0 to 2π, the first point turns m times and the second k times.
* **Metric.** w² dx² + dy², with w² = m² cos² y + k² sin² y. **[Lean]** `tau_metric`
* **Minimal.** All four coordinates satisfy −Δu = 2u **[Lean]** `mode_cos`, `mode_sin`. By
  Takahashi's theorem this means that the surface is minimal **[known]**. So 2 is always an
  eigenvalue, and Yau's question is whether it is the *first* one.
* **Torus or Klein bottle.** The points (x, y) and (x + π, σy) have the same image, where σy = y + π
  if m and k are odd (a torus), σy = −y if m is even, and σy = π − y if k is even (Klein bottles).
  Away from the two circles z₁ = 0 and z₂ = 0 there are no other double points. **[Lean]** `tau_eq_iff`
* **Embedded only once.** m sheets cross along the circle z₂ = 0 (yellow in all pictures), and k
  sheets along z₁ = 0. So only τ<sub>1,1</sub>, the Clifford torus, is embedded. **[Lean]** `tauEmbedded_iff`

**How to read the ring pictures.** Remove the circle z₁ = 0 from S³. An open solid torus is left:
arg z₁ runs around the ring, and the distance from the yellow circle together with arg z₂ are polar
coordinates in each cross-section. There the surface is a star of m diameters, and each diameter is
half of a great circle x = const. The white edges lie on the removed circle.

The second picture shows all of S³ as a ball. Distance from the centre is distance in S³, and the
boundary sphere of the ball stands for a single point, chosen far away from the surface.

![Inside the sphere](../visuals_lawson_tau/t3_inside_the_sphere.jpg)

## 2. Yau's equality holds exactly for the embedded member

> **Theorem 1 [Lean].** Let m ≥ k ≥ 1 be coprime. Then λ₁(τ<sub>m,k</sub>) = 2 if and only if τ<sub>m,k</sub> is
> embedded. If m > k, then λ₁(τ<sub>m,k</sub>) < 1.
> (`firstEigenvalue_tau_eq_two_iff`, `firstEigenvalue_tau_lt_one`)

The number 1 = n/2 is the Choi–Wang lower bound for *embedded* minimal surfaces in S³. For an unknown
embedded surface λ₁ could a priori lie anywhere between 1 and 2. This family jumps over that window.

In Lean, `firstEigenvalue` is the infimum of all λ > 0 for which there is a C² function φ ≠ 0 on the
closed surface with −Δφ = λφ. No variational principle and no separation of variables is assumed; the
parts that are needed are proved.

*Proof.*

1. **Separation.** The Fourier coefficients in x of an eigenfunction are modes u(y) with
   −(w u′)′ + j² u/w = λ w u and u(σy) = (−1)ʲ u(y). Conversely each such mode gives the eigenfunction
   cos(jx) u(y). (`Eigenfunction.exists_mode`, `Mode.eigenfunction`)
2. **A slow function.** Let m > k and ε = m mod 2. The function cos(εx) cos y lives on the surface and
   has mean zero. Its Rayleigh quotient is 2 − (m² − ε²) P/Q with P = ∫ cos²y / w and Q = ∫ w cos²y.
   By the Cauchy–Schwarz inequality P/Q ≥ 4/(3m² + k²), so the quotient is at most
   2 − 4(m² − ε²)/(3m² + k²), which is less than 1.
3. **A true eigenvalue below it.** Shoot from y = 0 with u = 1, u′ = 0 and increase λ until the solution
   first has a zero in [0, π/2]. That zero lies at π/2, and by Picone's identity this happens for a λ that
   is at most the Rayleigh quotient. By symmetry the solution is a smooth mode of the closed surface.
   (`exists_mode_of_rayleigh`)
4. **The Clifford torus** has w = 1. It is the case α = β = 1 of Theorem 3. ∎

## 3. How small is λ₁?

Let F > 0 with cosh F = m/k, let κ² = 1 − k²/m², and let K, E be the complete elliptic integrals of
modulus κ. Put

    a = ∫₀^{π/2} dy / w = K/m,      b = ∫₀^{π/2} w dy = mE,      c = 4a/b = 4K / (m² E).

> **Theorem 2 [Lean].** For all m > k ≥ 1
>
>     min( max(4/m², c/(1 + 4a²)), tanh F / F )  ≤  λ₁(τ_{m,k})  ≤  c.
>
> If m ≥ 7, then c/(1 + 4a²) ≤ λ₁ ≤ c.
> (`max_le_firstEigenvalue_tau`, `firstEigenvalue_tau_le`, `sharp_le_firstEigenvalue_tau`)

Also a ≤ (π/2) F/√(m² − k²) **[Lean]** `quarterInv_le`, so 4a² is of order log²m / m². Therefore
**[paper]**

    λ₁(τ_{m,k}) = 4K/(m² E) · (1 + O(log² m / m²)),   uniformly in k.

**Where the bounds come from.** The upper bound c is the Rayleigh quotient of cos 2x. One period of
cos 2x is stretched along a path of length about πm, which explains the size 4/m². The lower bound for
the modes j ≥ 2 is Barta's inequality with an explicit positive function. The modes j = 0, 1 need the
two exact solutions of the next section. For small m the quotient from step 2 above is the better upper
bound **[Lean]** `firstEigenvalue_tau_le_rayleigh`.

![First eigenvalue](../visuals_lawson_tau/t5_first_eigenvalue.png)

| surface | type | λ₁ [numerics] | proved bounds, rounded outwards | 2 is the eigenvalue |
| :-- | :-- | --: | :-: | :-: |
| τ<sub>1,1</sub> | torus | 2 | exactly 2 | λ₁ |
| τ<sub>2,1</sub> | Klein bottle | 0.7050 | [0.6575, 0.7244] | λ₄ |
| τ<sub>3,1</sub> | torus | 0.7441 | [0.4444, 0.7817] | λ₅ |
| τ<sub>3,2</sub> | Klein bottle | 0.6321 | [0.4444, 0.6402] | λ₆ |
| τ<sub>4,1</sub> | Klein bottle | 0.5110 | [0.2500, 0.5852] | λ₈ |
| τ<sub>4,3</sub> | Klein bottle | 0.3255 | [0.2500, 0.3266] | λ₁₀ |
| τ<sub>5,2</sub> | Klein bottle | 0.3183 | [0.1735, 0.3281] | λ₁₀ |
| τ<sub>5,3</sub> | torus | 0.2482 | [0.1600, 0.2502] | λ₁₁ |
| τ<sub>7,4</sub> | Klein bottle | 0.1317 | [0.0988, 0.1324] | λ₁₈ |
| τ<sub>24,23</sub> | Klein bottle | 0.0072 | [0.0071, 0.0073] | λ₇₈ |

## 4. Two exact solutions

Let ρ = √(m² − k²)/k and κ = √(m² − k²)/m, and define

    f = arsinh(ρ cos y),        g = arcsin(κ sin y).

> **Proposition [Lean].** For the metric of τ<sub>m,k</sub>, −Δf = tanh f and −Δg = tan g.
> (`hasDerivAt_flux_coshAngle`, `hasDerivAt_flux_sinAngle`)

*Proof.* The weight is w = k cosh f = m cos g. Hence w f′ = −kρ sin y, and
(w f′)′ = −kρ cos y = −k sinh f = −w tanh f. The computation for g is the same. ∎

**Why this helps.** Barta's inequality says: if h > 0 on a domain and −Δh ≥ μh, then no eigenfunction
that vanishes on the boundary has an eigenvalue below μ. Split a mode with j = 0 or 1 into its even and its
odd part under y ↦ −y. Because of the deck map, each part has two zeros in one of the halves {cos y ≥ 0},
{cos y ≤ 0} and {sin y ≥ 0}. The first two are congruent.

* On {cos y > 0}: −Δf/f = tanh f / f ≥ tanh F / F, because f ≤ F and tanh t / t decreases.
* On {sin y > 0}: −Δg/g = tan g / g ≥ 1.

So every nonzero eigenvalue with j ≤ 1 is at least tanh F / F.

f is a function on the whole surface only for even m, and g only for even k; otherwise they are defined
up to sign. The argument uses only the half on which they are positive.

![Exact solutions](../visuals_lawson_tau/t4_exact_solutions.jpg)

The bound tanh F / F has the right order. Let μ be the lowest eigenvalue on the half {cos y > 0} for
functions of y alone that vanish at the edge. Then tanh F / F ≤ μ < 1 **[Lean]** (`Mode.neck_le_of_cos`,
`Mode.neck_lt_one`), and μ decays like 1/log(2m/k) **[numerics]**.

![Neck eigenvalue](../visuals_lawson_tau/t7_neck_eigenvalue.png)

## 5. What decides: crossing sheets are cone angles in disguise

Write z₁ = e<sup>iθ₁</sup> cos y and z₂ = e<sup>iθ₂</sup> sin y with 0 ≤ y ≤ π/2. For α, β > 0 let **S³(α, β)** be the
3-sphere with the metric

    dy² + α² cos² y dθ₁² + β² sin² y dθ₂².

It has constant curvature 1, except along two circles: the total angle is 2πα around z₁ = 0 and 2πβ
around z₂ = 0. S³(1, 1) is the round sphere. Inside it consider

    T_{α,β} = { θ₁ = θ₂  mod π }.

* **T<sub>α,β</sub> is an embedded minimal torus [paper].** The half-turn (y, θ₁, θ₂) ↦ (y, 2x₀ − θ₁, 2x₀ − θ₂)
  is an isometry that preserves T<sub>α,β</sub>. It fixes every point of the geodesic θ₁ = θ₂ = x₀ and reverses
  the normal there. So the mean curvature vector equals its own negative and vanishes.
* **Unrolling [paper].** Let m, k be odd. The map (θ₁, θ₂) ↦ (mθ₁, kθ₂) from S³(m, k) to the round
  sphere is a local isometry away from the two circles, and it carries T<sub>m,k</sub> isometrically onto
  τ<sub>m,k</sub>. In this branched cover the sheets come apart. The price is a cone angle of 2πm.

![Unrolled](../visuals_lawson_tau/t2_unrolled.jpg)

<p align="center"><img src="../visuals_lawson_tau/unroll.gif" width="480"></p>

In the animation the surface is cut along one great circle. The two cut edges belong together, and the
metric of the surface never changes. Only the angle around the removed circle grows, from 2π to 6π.

> **Theorem 3 [Lean].** For all real α, β > 0:
>
> * λ₁(T<sub>α,β</sub>) ≥ 2 if and only if α ≤ 1 and β ≤ 1;
> * λ₁(T<sub>α,β</sub>) = 2 if and only if max(α, β) = 1;
> * if M = max(α, β) ≤ 1 and μ = min(α, β), then λ₁ ≥ min(1 + 1/M², 2 + 2μ²/M²).
>
> (`two_le_firstEigenvalue_cone_iff`, `firstEigenvalue_cone_eq_two_iff`, `le_firstEigenvalue_cone`)

![Cone-angle threshold](../visuals_lawson_tau/t6_cone_angle_threshold.png)

**Meaning.** S³(α, β) has curvature ≥ 1 in the sense of Alexandrov exactly if both cone angles are at
most 2π **[known]**. So on this two-parameter family of embedded minimal tori, Yau's inequality λ₁ ≥ 2
holds exactly when "curvature ≥ 1" survives at the two circles.

*Proof.* If α > 1, the function cos x cos y has a Rayleigh quotient below 2, and a true eigenvalue below
2 follows as in Section 2. For β > 1 use cos x sin y. Now let M ≤ 1 and consider a mode with number j.

* j ≥ 2: since w ≤ M, the eigenvalue is at least j²/M² ≥ 4.
* j = 1: here u(y + π) = −u(y). So the odd part of u vanishes at 0 and π, and the even part at ±π/2.
  Compare with sin y or cos y between these zeros. The comparison gains (1 − M²)/M², so the eigenvalue is at
  least 2 + (1 − M²)/M² = 1 + 1/M².
* j = 0: here u(y + π) = u(y). So the odd part of u vanishes on both circles, and so does the derivative of
  the even part. In the first case compare u with ψ = sin y cos y / w. This is a Jacobi function, −Δψ = (2 + |A|²)ψ with
  |A|² = 2α²β²/w⁴ ≥ 2μ²/M² **[Lean]** `hasDerivAt_jacFlux`, so the eigenvalue is at least 2 + 2μ²/M².
  In the second case compare w u′ with sin y cos y; this gives the larger bound 3 + μ²/M². ∎

**One surface on both sides of the threshold.** Let m > k be odd and coprime. The rotations of the two
circles by multiples of 2π/k and 2π/m map τ<sub>m,k</sub> to itself. The quotient of S³ by this group ℤ<sub>k</sub> × ℤ<sub>m</sub>
is S³(1/k, 1/m), and the quotient of the surface is T<sub>1/k,1/m</sub> **[paper; checked in the tests]**.

| | ambient space | cone angles | surface | λ₁ |
| :-- | :-- | :-: | :-- | :-: |
| unrolled | branched cover S³(m, k) | 2πm, 2πk | embedded | < 1 |
| as Lawson defined it | round S³ | 2π, 2π | m and k sheets cross | the same value < 1 |
| folded | quotient S³/(ℤ<sub>k</sub> × ℤ<sub>m</sub>) | 2π/k, 2π/m | embedded | ≥ 2 |

**Why large angles are harmful [paper].** The torus T<sub>α,β</sub> contains both circles and divides
S³(α, β) into two sides. Along the circles each side is a wedge, with angle πα at one and πβ at the other. So
Yau's inequality holds here exactly as long as no edge is reentrant, that is, has an angle larger than π.
This is also where the known method stops. The Choi–Wang proof of λ₁ ≥ n/2 applies Reilly's formula to a
harmonic function on one side. In a wedge of angle πβ such a function contains in general a term
r<sup>1/β</sup>. For β > 1 its second derivatives are not square integrable, so the formula is not available. The
tori T<sub>m,k</sub> show that this is not a technical matter: they are embedded, and λ₁ < 1 = n/2.

**A second example [paper].** The flat torus y = π/4 in S³(α, β) is embedded and minimal with
λ₁ = 2/max(α, β)². It has the same threshold.

**Klein bottles** unroll as well, in S³(m/2, k) or S³(m, k/2), but two sheets still cross. A Klein bottle
does not embed in S³ **[known]**.

## 6. The low eigenvalues break the symmetry

The shift x ↦ x + 2π/m is the rotation (z₁, z₂) ↦ (z₁, e<sup>2πik/m</sup> z₂) of order m about the yellow circle.

> **Theorem 4 [Lean].** Let m ≥ k be odd. If an eigenvalue λ > 0 of the torus τ<sub>m,k</sub> has an
> eigenfunction that is invariant under this rotation, then λ ≥ 2.
> (`Eigenfunction.two_le_of_invariant`)

*Proof.* The eigenfunction descends to the quotient of the torus by the rotation, which is T<sub>1,k/m</sub>. Its
cone angles are 2π and 2πk/m ≤ 2π. Theorem 3 applies. ∎

So all eigenvalues between 0 and 2 come from functions that tell the sheets apart. After division by the
symmetry Yau's equality is restored: the quotient has λ₁ = 2.

![Symmetric spectrum](../visuals_lawson_tau/t8_symmetric_spectrum.png)

This is special to the tori. The first eigenfunctions of the Klein bottles τ<sub>2,1</sub> and τ<sub>4,1</sub> depend on
y alone and are invariant **[numerics]**.

## 7. What this says about Yau's conjecture

1. **The family agrees with the conjecture, but it is weak evidence for it.** Only one member is embedded,
   and for the Clifford torus λ₁ = 2 was known.
2. **Embeddedness cannot be dropped**, neither from Yau's equality nor from the Choi–Wang bound. No
   positive constant survives, because λ₁(τ<sub>m,k</sub>) → 0.
3. **A proof has to see the angle around every curve.** T<sub>m,k</sub> is embedded and minimal, and its ambient
   space has curvature 1 away from two circles. An argument that uses only these facts would also prove
   λ₁ ≥ 2 for T<sub>m,k</sub>, which is false.
4. **A question.** Is λ₁ ≥ 2 for every closed embedded minimal surface in a 3-sphere of constant curvature
   1 with cone angles ≤ 2π along closed curves? Without such curves this is Yau's conjecture. Theorem 3
   answers it for T<sub>α,β</sub> and shows that 2π cannot be replaced by a larger number. I do not know the
   general answer.

**What is not proved or not formalized.** Yau's conjecture is open. Not in Lean: that the spectrum is
discrete, so that the infimum is attained; Takahashi's theorem; the geometry of S³(α, β); and the
asymptotic formula. The table in Section 3 evaluates proved bounds in floating point.

## 8. What was known before

* The surfaces, their minimality and their topology: Lawson 1970 [1].
* λ₁ ≥ n/2 for embedded minimal hypersurfaces: Choi–Wang 1983 [2].
* λ₁ < 2 for the immersed members. The Clifford torus is the only minimal torus in S³ immersed by first
  eigenfunctions (Montiel–Ros 1986 [3], quoted in [4]). For Klein bottles it follows from the
  classification in [5] and [6].
* λ₁ → 0 also follows from known upper bounds for λ₁ · Area on tori and Klein bottles (see [5]), because
  the area of τ<sub>m,k</sub> is 4πmE.
* The position of the eigenvalue 2 in the spectrum: Penskoi [7]. His formula
  N = 2⌊√(m² + k²)/2⌋ + m + k − 1 agrees with the computation for all 180 surfaces.
* The Clifford torus is the only embedded minimal torus in the round S³: Brendle [8].
* This repository had the numerical observation for 15 tori with m ≤ 12
  ([model 8](../docs/GEOMETRIC_MODELS.md)).

In a short literature search I did not find the explicit two-sided bounds, the inequality λ₁ < 1, or the
cone-angle threshold. Most full texts could not be opened from the build machine, so this is not a claim
that they are new.

* [1] H. B. Lawson, *Complete minimal surfaces in S³*, Ann. of Math. 92 (1970), 335–374
  ([pdf](https://math.jhu.edu/%7Ejs/Math748/lawson.s3.pdf)).
* [2] H. I. Choi, A.-N. Wang, *A first eigenvalue estimate for minimal hypersurfaces*, J. Differential Geom.
  18 (1983), 559–562; see the survey [arXiv:1307.6938](https://arxiv.org/pdf/1307.6938).
* [3] S. Montiel, A. Ros, *Minimal immersions of surfaces by the first eigenfunctions and conformal area*,
  Invent. Math. 83 (1986), 153–166.
* [4] D. Cianci, M. Karpukhin, V. Medvedev, *On branched minimal immersions of surfaces by first
  eigenfunctions*, Ann. Global Anal. Geom. 56 (2019), 667–690,
  [arXiv:1711.05916](https://arxiv.org/pdf/1711.05916).
* [5] D. Jakobson, N. Nadirashvili, I. Polterovich, *Extremal metric for the first eigenvalue on a Klein
  bottle*, [arXiv:math/0311484](https://arxiv.org/pdf/math/0311484).
* [6] A. El Soufi, H. Giacomini, M. Jazar, *A unique extremal metric for the least eigenvalue of the
  Laplacian on the Klein bottle*, Duke Math. J. 135 (2006), 181–202.
* [7] A. V. Penskoi, *Extremal spectral properties of Lawson tau-surfaces and the Lamé equation*, Mosc. Math.
  J. 12 (2012), 173–192, [arXiv:1009.0285](https://arxiv.org/pdf/1009.0285).
* [8] S. Brendle, *Embedded minimal tori in S³ and the Lawson conjecture*, Acta Math. 211 (2013), 177–190,
  [arXiv:1203.6597](https://arxiv.org/pdf/1203.6597).

## 9. Numerical checks

`numerics/lawson_tau.py` solves the mode equations with a Fourier–Galerkin method.

* 180 surfaces (all coprime k ≤ m ≤ 24, 59 of them tori). The bounds of Theorem 2 hold for each. The ratio
  of upper to lower bound is at most 2.46 (at τ<sub>5,1</sub>) and at most 1.15 for m = 24.
* The known eigenvalue 2 is reproduced with an error below 6 · 10⁻¹⁵.
* λ₁ = 2 only for τ<sub>1,1</sub>. The largest value among the others is 0.7441, at τ<sub>3,1</sub>.
* 300 tori T<sub>α,β</sub> with 1/4 ≤ α, β ≤ 4: λ₁ ≥ 2 exactly if both parameters are at most 1.
* [`tests/test_lawson_tau.py`](../tests/test_lawson_tau.py) repeats these checks with random parameters,
  tests both exact solutions by finite differences, compares λ₁ with an independent finite-difference
  solver, and checks unrolling and folding.

## 10. Models, explorer, code

**Interactive explorer:** [`visuals_lawson_tau/explorer.html`](../visuals_lawson_tau/explorer.html), one file
that needs no network. It shows twelve surfaces in three views, coloured by the
first eigenfunction, a coordinate, f, g or the angle x. "Unroll in the branched cover" plays the animation
above for every surface.

**27 model files** in [`models_lawson_tau/`](../models_lawson_tau), for the nine surfaces of the gallery:

| file | content |
| :-- | :-- |
| `tau_m_k_ring.glb` | the ring picture, coloured by the first eigenfunction |
| `tau_m_k_ball.glb` | all of S³ as a ball, cut into ribbons along great circles |
| `tau_m_k_print.stl` | watertight solid for 3D printing, 101 mm wide, 2 mm walls; GitHub shows it in 3D |

**Lean modules** in [`YauFirstEigenvalue/Inequalities/`](../YauFirstEigenvalue/Inequalities):

| module | content |
| :-- | :-- |
| [`LawsonTau`](../YauFirstEigenvalue/Inequalities/LawsonTau.lean) | mode equation, exact solutions, Barta's inequality, first bounds |
| [`LawsonTauImmersion`](../YauFirstEigenvalue/Inequalities/LawsonTauImmersion.lean) | the map τ<sub>m,k</sub>, its metric, its double points |
| [`LawsonTauSharp`](../YauFirstEigenvalue/Inequalities/LawsonTauSharp.lean) | the bounds with c = 4K/(m²E) |
| [`LawsonTauCone`](../YauFirstEigenvalue/Inequalities/LawsonTauCone.lean) | the modes of T<sub>α,β</sub>, comparison with the Jacobi function |
| [`LawsonTauExistence`](../YauFirstEigenvalue/Inequalities/LawsonTauExistence.lean) | existence of low eigenvalues by shooting |
| [`LawsonTauSpectrum`](../YauFirstEigenvalue/Inequalities/LawsonTauSpectrum.lean) | Laplacian, separation of variables, λ₁, Theorems 1–4 |

**Reproduce:**

```bash
bash scripts/verify_headline.sh
```

```bash
python3 numerics/lawson_tau.py && python3 -m unittest tests.test_lawson_tau
```

The figures, the explorer and the models additionally need Node with Playwright, and `trimesh`:

```bash
(cd numerics/lawson_tau_explorer && npm install && npm run bundle) && python3 numerics/lawson_tau_figures.py
```
