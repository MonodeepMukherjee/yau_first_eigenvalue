# Gluing constructions against Yau's first eigenvalue conjecture

**Status: this neither proves nor disproves Yau's conjecture.** It attacks the conjecture where gluing
constructions make a counterexample plausible, and explains why the attack fails. The force balance that a gluing
construction needs is the same equation as λ₁ = 2 for the crossing tori that it starts from.

![Surface of genus 81](../visuals_gluing/previews/01_genus81.jpg)

To turn the surfaces yourself, and to melt them back into the crossing tori, download
[`visuals_gluing/explorer.html`](../visuals_gluing/explorer.html) and open it in a browser.

Every statement carries one of these marks. Nothing here is peer reviewed.

* **[Lean]**: accepted by the Lean kernel, with no `sorry` and no added axiom. The main statements are restated in
  [`verify/Headline.lean`](../verify/Headline.lean).
* **[paper]**: the argument is given here but is not formalized.
* **[known]**: taken from the literature.
* **[numerics]**: floating-point computation, without rigorous error bounds.

| # | Result | Status |
| :-: | :-- | :-- |
| 1 | Half-tori glued along two great circles have λ₁ = 1 + ((2/π) arccos \|S\|)², where S is the mean force | Lean for the separated equations |
| 2 | So λ₁ = 2 if and only if the forces balance; otherwise 1 ≤ λ₁ < 2 | Lean |
| 3 | 16 embedded minimal surfaces of genus 9 to 81 have λ₁ = 2, with multiplicity 4 | numerics |
| 4 | 17 other balanced unions of tori and spheres also have λ₁ = 2 | numerics |
| 5 | The necks of a doubled Clifford torus have radius τ ≈ e^(−m²/4π)/m, far above the size at which λ₁ would drop below 2 | paper, numerics |

## 1. The challenge

Yau conjectured that λ₁ = 2 for every closed embedded minimal surface in S³. The coordinates are always eigenfunctions
with eigenvalue 2, so a counterexample is a surface with some λ₁ < 2. Choi and Wang proved λ₁ ≥ 1. **[known]**

For highly symmetric surfaces there is a standard argument: enough reflections force λ₁ = 2 (Choe–Soret).
Kapouleas and McGrath proved the conjecture for doublings of the equator and of the Clifford torus from their gluing
constructions. **[known]**

The surfaces tested here do not come with reflections built in. Take k Clifford tori that all contain the circles
C = {z₂ = 0} and C′ = {z₁ = 0}. Choe–Soret and Kapouleas–Wiygul replace each circle of intersection by a ring of
tunnels, a bent Karcher–Scherk tower. The result is embedded and minimal, has genus 1 + 4k(k−1)l, and comes in pairs.
**[known]**

> **Correction.** An earlier version called all of them free of mirror symmetry. The genus-9 surface B is in fact Lawson's
> ξ<sub>3,3</sub>, which has mirrors, so its λ₁ = 2 was already known
> ([details](../results_index/INDEX_REPORT.md#6-correction-to-the-gluing-report)). On five others (genus 9 A, both of genus 17
> and both with k = 3, l = 1) a search over the isometries that preserve the two circles found no mirror. The rest were not searched.

As l grows, these surfaces converge to the crossing tori W<sub>k</sub>. If λ₁(W<sub>k</sub>) were below 2, then for
large l the smooth surfaces would be expected to be counterexamples. So the first test is λ₁(W<sub>k</sub>).

![From tori to surfaces](../visuals_gluing/previews/04_tori_to_surfaces.jpg)

## 2. Theorem: force balance is Yau's equality

Cut each torus along both circles. The pieces are half-tori H<sub>φ</sub> = {θ₂ = θ₁ + φ}, flat annuli
[0, π/2] × S¹. Glue any number of them, with angles φ<sub>a</sub> and weights w<sub>a</sub> > 0, along C and C′.

The *mean force* is S = Σ w<sub>a</sub> e^(iφ<sub>a</sub>) / Σ w<sub>a</sub>. It is the average of the directions in
which the sheets leave the circle. A gluing construction needs S = 0: sheets that pull to one side cannot be
desingularized into a minimal surface.

> **Theorem 1 [Lean].** The least positive eigenvalue of the glued surface is
>
>     λ₁ = 1 + ( (2/π) arccos |S| )².
>
> So 1 ≤ λ₁ ≤ 2, and λ₁ = 2 if and only if S = 0.

![Force balance](../visuals_gluing/previews/07_force_balance.jpg)

**How to read it.**

* Pencils of half-tori fill the whole window [1, 2] between the Choi–Wang bound and Yau's value. A singular surface
  can violate Yau's equality by any amount.
* Exactly the ones with λ₁ < 2 have a force left over. They cannot be smoothed into minimal surfaces, so they
  give no counterexample.
* The k Clifford tori are balanced (`lamOne_clifford`), so λ₁(W<sub>k</sub>) = 2.

**Proof.** In the sector e^(ijx) the eigenvalue equation is u<sub>a</sub>″ = (j² − λ)u<sub>a</sub> on [0, π/2]. All
u<sub>a</sub> take one value A at C, the values B e^(ijφ<sub>a</sub>) at C′, and the derivatives satisfy Kirchhoff's
law at both circles. Let c be the solution with c(0) = 1, c′(0) = 0. Averaging over the sheets gives

    B S_j = A c(π/2),    A S̄_j = B c(π/2),    S_j = Σ w_a e^{ijφ_a} / Σ w_a.

A nonzero solution with λ < 4 therefore needs |S<sub>j</sub>| = |c(π/2)|.

* j = 0: S₀ = 1, but |c(π/2)| < 1 for 0 < λ < 4.
* |j| ≥ 2: |S<sub>j</sub>| ≤ 1, but c(π/2) > 1 for λ < 4.
* |j| = 1: c(π/2) = cos(π√(λ−1)/2) for λ ≥ 1, which gives the formula. Such a solution exists.

**What Lean checks.** Module
[`HalfTorusPencil`](../YauFirstEigenvalue/Inequalities/HalfTorusPencil.lean), theorems `isLeast_pencil`,
`pencil_eq_two_iff`, `one_le_pencil`, `lamOne_clifford`. They are statements about the system of ordinary differential
equations above. Two steps are on paper only: that separating variables gives all eigenfunctions of the glued surface,
and that S is the force of the gluing construction.

**Independent check [numerics].** A discretization that does not use the formula agrees with it to 2·10⁻⁸ on 60 random
unions with random weights.

## 3. The smooth surfaces

Theorem 1 is about the limit. For finite l the surfaces have to be computed. 8kl geodesic arcs through the two
circles cut each surface into 8k²l congruent four-sided pieces. One piece, with linear boundary conditions, determines
everything. Newton's method solves the minimal surface equation on it, with a residual below 10⁻¹⁰.

| tori k | l | genus | surfaces | area / 2π² | λ₁ (four times) | next eigenvalue A, B |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| 2 | 1 | 9 | A, B | 1.710, 1.733 | 2.0000 | 4.630, 4.202 |
| 2 | 2 | 17 | A, B | 1.885 | 2.0000 | 4.025, 4.025 |
| 2 | 3 | 25 | A, B | 1.925 | 2.0000 | 4.008, 4.008 |
| 3 | 1 | 25 | A, B | 2.395, 2.404 | 2.0000 | 4.531, 4.386 |
| 2 | 4 | 33 | A, B | 1.944 | 2.0000 | 4.004, 4.004 |
| 3 | 2 | 49 | A, B | 2.730 | 2.0000 | 4.043, 4.043 |
| 4 | 1 | 49 | A, B | 3.073, 3.077 | 2.0003 | 4.499, 4.453 |
| 5 | 1 | 81 | A, B | 3.746, 3.747 | 2.0011 | 4.476, 4.465 |

![Spectra](../visuals_gluing/previews/08_spectra.jpg)

* **No counterexample [numerics].** Nothing lies between 0 and 2, and 2 has multiplicity exactly 4: only the
  coordinates.
* **It is not close.** The next eigenvalue is above 4 in every case. For k = 2 it decreases to 4 as l grows, which is
  the next eigenvalue of W₂.
* **Accuracy.** The values are extrapolated from two meshes. The deviations 0.0003 and 0.0011 for k = 4, 5 are mesh
  errors, because 2 is known to be an eigenvalue exactly.
* **Checks.** The meshes are closed and orientable and have the genus of the theorem. A search of nearest vertices
  found no other sheet close by, which is consistent with embeddedness.

![Gallery](../visuals_gluing/previews/05_gallery.jpg)

**Large l is safe [paper, partly Lean].** W<sub>k</sub> has λ₁ = 2 with multiplicity 4, and then nothing until 4. For
sequences that converge to W<sub>k</sub> like Karcher–Scherk towers this forces λ₁ = 2 for all l ≥ l₀(k). The proof and its
assumptions are in [HIGH_GENUS.md](HIGH_GENUS.md).

![Eigenfunctions](../visuals_gluing/previews/06_eigenfunctions.jpg)

**Morse index [numerics].** The two surfaces of genus 9 have index 26 and 27 and nullity 6, all of it from rotations of
S³. For comparison, Lawson's surface of genus 9 has index 2·9 + 3 = 21 (Kapouleas–Wiygul). At higher genus the small
eigenvalues of the Jacobi operator were not resolved well enough to report.

## 4. Other unions

| Union | k | λ₁ | next eigenvalue |
| :-- | :-: | :-: | :-- |
| k Clifford tori through C and C′ | 1–6 | 2 | 4 |
| the torus \|z₁\| = \|z₂\| and k such tori | 1–5 | 2 | 4 |
| the torus \|z₁\| = \|z₂\| and k great spheres through C | 1–6 | 2 | 2.715, 3.803, 4.006, 3.803, 3.612, 3.452 |

All are balanced and all have λ₁ = 2 with multiplicity 4. **[numerics]** The closest call is the Clifford torus with
one great sphere, where the next eigenvalue is 2.715.

## 5. Necks: a correction to the source text

Doubling joins two parallel copies of a surface by small catenoidal necks. The text that prompted this report states
that balancing gives τ log(1/τ) ~ 1/m² for the neck radius τ. **For the Clifford torus with m × m necks this is
not the balance law.** The derivation:

* Two sheets at distance φ on either side of the torus pull towards it, because |A|² + 2 = 4. The total force is
  4φ·2π², the area of the torus being 2π².
* Each of the m² necks pulls back with force 2πτ, so 2πτm² = 8π²φ, or **φ = τm²/(4π)**.
* A catenoid of waist τ has height φ ≈ τ log(1/(mτ)) at the distance 1/m where the next neck takes over.

The factor τ cancels. What remains is

    log(1/(mτ)) ≈ m²/(4π),     that is     τ ≈ e^(−m²/4π) / m.

The necks are exponentially thin, not polynomially. **[paper, at the level of matched asymptotics]** In the numerical
solution m²/log(1/(mτ)) is 14.16 at m = 10 and 12.92 at m = 20, on the way to 4π = 12.57. The quantity
τ log(1/τ)·m² tends to 0; it is 2.5·10⁻¹¹ at m = 20.

![Necks](../visuals_gluing/previews/09_necks.jpg)

**What this means for Yau.** The dangerous function on a doubling is +1 on one sheet and −1 on the other. The thinner
the necks, the smaller its eigenvalue. In the same model, the eigenvalue at the balanced waist is |A|² + 2 = 4. It would
drop to 2 only at τ ≈ m·τ<sub>balanced</sub>². For m = 10 that is 3.0·10⁻⁸, while balance gives 8.6·10⁻⁵. So balance
protects doublings too. This agrees with the theorem of Kapouleas and McGrath. Computed doublings and any number of sheets
are treated in [STACKS.md](STACKS.md).

## 6. What was learned

1. The most plausible place for a gluing counterexample, unbalanced or barely balanced unions, is closed for unions of
   half-tori: λ₁ < 2 and "can be glued" exclude each other, by Theorem 1.
2. In every computed case the same balance that makes the surface exist keeps λ₁ at 2.
3. A proof for all embedded surfaces would need this link without a limiting configuration. That is open.

## 7. Limits

* Theorem 1 covers unions of half-tori through two fixed circles, not every balanced union.
* The surfaces in section 3 are numerical. They are not certified by interval arithmetic.
* The search of the literature was short. I did not find λ₁ of the Choe–Soret surfaces or the formula of Theorem 1, but
  I make no claim of novelty.

## 8. Files

* [`visuals_gluing/`](../visuals_gluing): nine figures of 7680 × 4320 pixels, an animation (`gluing.mp4`,
  `gluing.gif`) and the explorer.
* [`models_gluing/`](../models_gluing): eight surfaces, each as a coloured `.glb` and as an `.stl` 100 mm wide. All
  meshes are watertight. The innermost tunnels are small, so scale up before printing.
* [`results_gluing/gluing.json`](gluing.json): all numbers.

```bash
python3 numerics/gluing_yau.py
```

```bash
python3 -m unittest tests.test_gluing_yau
```

```bash
(cd numerics/gluing_explorer && npm install && npm run bundle) && python3 numerics/gluing_figures.py
```

## Sources

* J. Choe, M. Soret, [New minimal surfaces in S³ desingularizing the Clifford tori](https://arxiv.org/abs/1304.3184)
* N. Kapouleas, D. Wiygul, [Minimal surfaces in the three-sphere by desingularizing intersecting Clifford tori](https://arxiv.org/abs/1701.05658)
* N. Kapouleas, P. McGrath, [New minimal surface doublings of the Clifford torus and contributions to questions of Yau](https://arxiv.org/abs/2411.00613)
* N. Kapouleas, [survey of doubling and desingularization](https://arxiv.org/abs/1012.5788)
* S. Brendle, [Minimal surfaces in S³: a survey of recent results](https://arxiv.org/abs/1307.6938)
