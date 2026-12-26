# Where embeddedness enters Reilly's formula

**Status: this does not prove Yau's conjecture.** It derives the one term that a self-crossing adds to Reilly's formula, and
runs the two region-based criteria of this repository on the out-of-order surfaces of [UNORDERED.md](UNORDERED.md). Both reject
them, because of that term. The derivation uses only standard tools. A short search did not find the formula; see section 5.

> **Correction.** An earlier version guessed the edge terms and fixed the coefficient 2 by a test. They are now derived. It
> also applied the identity to "an eigenfunction u = Sφ". That is wrong for surfaces with crossings: Sφ has one value at a crossing
> point, and u can have two. The right choice is the density φ = u. No number changes, and the conclusion becomes simpler.

## 1. The formula

Let Σⁿ ⊂ Sⁿ⁺¹ be closed, immersed and minimal, crossing itself transversally except on a set that is negligible in
dimension n − 1. (For n = 2: except at finitely many points. Two different minimal sheets that touch do so at isolated points.)
For a smooth density φ on Σ let f solve −Δf = μf off Σ with the jump φ of the normal derivative, and let Sφ = f|<sub>Σ</sub>. For μ = 0 let
∫φ = 0. Write W = ∫ φ Sφ, F = ∫ f², and T = ∫ |∇²f + (μ/(n+1)) f g|² ≥ 0.

> 2⟨−Δ<sub>Σ</sub> Sφ, φ⟩ − nW = T + nμ(1 − μ/(n+1))F + **2X**,  X = Σ ∫<sub>γ</sub> φ<sub>A</sub> φ<sub>B</sub> sin θ.

γ is the set in which two sheets A, B cross at the angle θ; the sum runs over all pairs of sheets. For embedded Σ, X = 0, and this is
the identity of the [Hessian attack](../results_hessian/HESSIAN_ATTACK_REPORT.md).

### Derivation

f is the sum of the potentials of the sheets. Each is smooth up to its sheet from both sides, so f is smooth up to the
boundary in each region of Sⁿ⁺¹ \ Σ.

**(a) Reilly's formula with edges.** Let Ω be a region with outward normal ν. Bochner's formula and the divergence theorem give

    ∫_Ω (Δf)² − |∇²f|² − n|∇f|² = ∫_∂Ω Δf f_ν − ∇²f(∇f, ν).

On a face, Δf = Δ_Σ f + f_νν, because the face is minimal, and ∇²f(∇f, ν) = f_ν f_νν + ⟨∇_Σ f, ∇_Σ f_ν⟩ − A(∇_Σ f, ∇_Σ f). Integrating
⟨∇_Σ f, ∇_Σ f_ν⟩ by parts on the face leaves a term on its edges. With η the outward conormal of the face:

    ∫_Ω … = Σ_faces ∫ 2 f_ν Δ_Σ f + A(∇_Σ f, ∇_Σ f)  −  Σ_faces ∫_edges f_ν f_η.

**(b) Faces.** Each face borders two regions with opposite normals. The A-terms cancel. The two f_ν add up to φ. The faces
give −2P', where P' = ∫ φ (−Δ_Σ f) is computed away from γ.

**(c) Kinks.** Near γ, f = smooth − ½φ<sub>A</sub>|d<sub>A</sub>| − ½φ<sub>B</sub>|d<sub>B</sub>| to first order, with d the signed distances. Along A the function
|d<sub>B</sub>| has a kink with slopes ± sin θ, so −Δ_Σ f on A contains the point mass φ<sub>B</sub> sin θ on γ. The same holds with A and B exchanged.
So ⟨−Δ_Σ Sφ, φ⟩ = P' + 2X.

**(d) Edges.** Four regions meet at γ. In the normal plane let g be the smooth part of ∇f. At the end σ = ±1 of A, on the
side ε = ±1 of A:

    f_ν = −ε (g_n − ½ ε φ_A + ½ σ φ_B cos θ),      f_η = −σ (g_t − ½ σ φ_B sin θ).

In the sum of f_ν f_η over ε, σ only the product of ½ ε φ<sub>A</sub> and ½ σ φ<sub>B</sub> sin θ survives, four times: φ<sub>A</sub>φ<sub>B</sub> sin θ. **[Lean]**
`edge_sum`. With the faces of B the edges give −2X. If more sheets pass through γ, only products ε·σ survive, so
the terms still add up over pairs.

**(e) Sum.** ∫ (Δf)² − |∇²f|² − n|∇f|² = −2P' − 2X = −2⟨−Δ_Σ Sφ, φ⟩ + 2X. Insert ∫|∇f|² = W + μF, (Δf)² = μ²f² and
|∇²f|² = |trace-free part|² + μ²f²/(n+1). **[Lean]** `reilly_crossing`. ∎

Near the exceptional points all derivatives of f that occur are bounded, so cutting out small balls changes nothing in the limit.

### Exact tests **[numerics]**

Two great spheres at the angle α. All terms are low-dimensional integrals. The residual is the left side minus the right side.

| densities | μ | α | W | T | X | residual |
| :-- | :-: | :-: | :-: | :-: | :-: | :-: |
| 1, −1 | 0 | 90° | 4.566371 | 3.433629 | −6.283185 | 0.000000 |
| 1, −1 | 0 | 60° | 4.091996 | 2.698805 | −5.441398 | 0.000000 |
| x₃, −x₃ | 0 | 90° | 0.984880 | 8.252945 | −3.141593 | 0.000000 |
| x₃, x₃ | 0 | 90° | 5.594856 | 4.906527 | 3.141593 | 0.000000 |
| x₃, −2x₃ | 0 | 34.4° | 2.966326 | 13.028158 | −3.547753 | 0.000000 |
| x₃, −x₃ | −2 | 57.3° | 0.826562 | 7.097883 | −2.643559 | 0.000000 |
| x₃, 0.4x₃ | 1.5 | 40.1° | 5.295005 | 4.281753 | 0.809548 | 0.000000 |

## 2. Consequences

Let u be an eigenfunction, −Δ_Σ u = λu, λ > 0. Take **φ = u** and μ = 0. S is symmetric, so ⟨−Δ_Σ Su, u⟩ = λ⟨Su, u⟩, and

> (2λ − n) W = T + 2X,  X = Σ ∫<sub>γ</sub> u<sub>A</sub> u<sub>B</sub> sin θ.

W is the energy ∫|∇f|². It is positive unless the values of u on sheets that coincide cancel, as on multiple covers.
**[Lean, from the identity]** [`CrossingTerm`](../YauFirstEigenvalue/Inequalities/CrossingTerm.lean):

* `half_add_le`: **λ ≥ n/2 + X/W**, the bound of Choi and Wang with a correction for crossings.
* `half_le`: if X ≥ 0, then λ ≥ n/2. This holds in particular if u takes equal values wherever two sheets meet.
* `crossing_neg`: if λ < n/2, then X < 0. **An eigenfunction below the Choi–Wang bound has opposite signs on crossing sheets, on
  average.**

*Test.* **[numerics]** On the tori τ<sub>m,k</sub> with (m, k) = (3,1), (5,1), (5,3), (7,1), (7,3), (7,5), (9,1), (9,7) there are 29 eigenfunctions
cos(jx)φ(y) with 0 < λ < 1. X is negative for all of them, as it must be.

## 3. The out-of-order surfaces **[numerics]**

Resonant case μ = 3, computed in the span of the first 80 eigenfunctions, on two meshes each.

| | genus 31 | genus 49 | embedded surfaces |
| :-- | :-: | :-: | :-: |
| λ₁ | 0.940 | 1.144 | 2 |
| Hessian criterion κ<sub>res</sub> > 2 | **−2.18, fails** | **0.29, fails** | holds for most, fails for ξ<sub>1,k</sub>, k ≥ 17 |
| Dirichlet-to-Neumann criterion c* > 0 | **−0.027, fails** | **−0.007, fails** | holds |
| min T/W, the crossing term left out | 5.5 | 5.2 | equals κ<sub>res</sub> |

* **Both criteria reject these surfaces**, unlike the two-piece property ([ORDER.md](ORDER.md)). For c* that had to happen: c* > 0
  is equivalent to λ₁ = 2 with only the coordinates.
* **The crossing term does all the work.** The Hessian term alone is at least 5.2 W, far above the 2W that would give
  λ₁ = 2. Only the negative X brings it below.
* So this method uses embeddedness in exactly one place: X = 0.

*Checks.* With the first eigenfunction as the density, φ = u, X is −0.275 and −0.268 for genus 31 on two meshes, −0.117 and −0.115 for genus 49. T was
also measured for genus 31 without the identity, from ∇²f at 1500 random points of S³. Leaving out a layer of 0.05 and 0.03 around the
surface gives 0.28 and 0.40 (± 0.02), rising towards the predicted 0.53 as the layer shrinks. This is a rough check. It agrees
with the coefficient 2 and not with 4, which would need T ≈ 1.07.

## 4. What it means for a proof

A proof along this line has to show T ≥ 2W for eigenfunctions of embedded surfaces. The out-of-order surfaces do not stand in the
way, because there the missing piece is X and not T. The obstacle is the known one: for *general* densities T ≥ 2W is false on
ξ<sub>1,k</sub> with large k, although λ₁ = 2 there. The next idea has to use that u is an eigenfunction.
[EVEN_GAP.md](../results_hessian/EVEN_GAP.md) does this for surfaces with mirrors.

```bash
python3 numerics/crossing_yau.py
```

```bash
python3 numerics/crossing_yau.py exact
```

## 5. Is this known?

I searched for Reilly's formula on domains with edges and for Choi–Wang bounds on immersed surfaces. I could read summaries and
excerpts only, not the full papers.

* **Reilly's formula on domains with edges is established.** It is used for capillary surfaces, for example by Jia, Wang, Xia and
  Zhang in wedges ([arXiv:2209.13839](https://arxiv.org/abs/2209.13839)). Step (a) should be regarded as known.
* **I found no version of the two-sided identity with a crossing term**, and no bound λ ≥ n/2 + X/W for immersed surfaces. The sources
  I found on Choi and Wang's bound treat embedded hypersurfaces, for example Duncan, Sire and Spruck
  ([arXiv:2308.12235](https://arxiv.org/abs/2308.12235)) and Zhao ([arXiv:2304.06524](https://arxiv.org/abs/2304.06524)), who also keep the
  Hessian term.

The derivation is short, so it may well be known to specialists. This is not a claim of novelty.

Source of the bound: H. Choi, A. Wang, [*A first eigenvalue estimate for minimal hypersurfaces*](https://projecteuclid.org/journals/journal-of-differential-geometry/volume-18/issue-3/A-first-eigenvalue-estimate-for-minimal-hypersurfaces/10.4310/jdg/1214437788.full),
J. Differential Geom. 18 (1983).
