# Where embeddedness enters Reilly's formula

**Status: this does not prove Yau's conjecture.** It runs the two region-based criteria of this repository on the out-of-order
surfaces of [UNORDERED.md](UNORDERED.md). Both reject them. It also isolates the one term that a self-crossing adds to the
method, and that term is what makes the rejection possible. Not peer reviewed; I did not search the literature for the formula.

## 1. The crossing term

Let Σ ⊂ S³ be closed and minimal, possibly crossing itself. For a density φ on Σ let f solve −Δf = μf off Σ with the jump φ of the
normal derivative, and let Sφ = f|<sub>Σ</sub>. Write W = ∫ φ Sφ, F = ∫ f², and T = ∫ |∇²f + (μ/3) f g|² ≥ 0.

> 2⟨−Δ<sub>Σ</sub> Sφ, φ⟩ − 2W = T + 2μ(1 − μ/3)F + **2X**,  X = ∫<sub>γ</sub> φ<sub>A</sub> φ<sub>B</sub> sin θ,

where γ is the curve in which two sheets A, B cross at the angle θ. For embedded Σ there is no γ, and this is the identity of the
[Hessian attack](../results_hessian/HESSIAN_ATTACK_REPORT.md).

*Why.* **[paper, sketch]** Near γ, f has a kink of size φ<sub>B</sub> across B. Along A this is a kink of size φ<sub>B</sub> sin θ, so
−Δ<sub>Σ</sub>f contains φ<sub>B</sub> sin θ times the length measure of γ. Both sheets together contribute 4X on the left. The regions between
the sheets have edges along γ, and Reilly's formula has a term on each edge; these add up to 2X on the same side. What
remains is 2X. I fixed the edge contribution by the exact test below, not by an independent derivation.

*Exact test.* **[numerics]** φ = ±1 on two great spheres at the angle α, with μ = 0. All terms are one- or two-dimensional integrals.

| α | W | T | X = −2π sin α | −2W − T − 2X |
| :-: | :-: | :-: | :-: | :-: |
| 90° | 4.566371 | 3.433629 | −6.283185 | 0.000000 |
| 60° | 4.091996 | 2.698805 | −5.441398 | 0.000000 |
| 28.6° | 2.530672 | 0.963295 | −3.012320 | 0.000000 |

## 2. Consequences **[Lean, with the identity as a hypothesis]**

For an eigenfunction u = Sφ with μ = 0 or 3 the identity reads (2λ − 2)W = T + 2X.
[`CrossingTerm`](../YauFirstEigenvalue/Inequalities/CrossingTerm.lean):

* `half_add_le`: λ ≥ 1 + X/W. This is the bound of Choi and Wang with a correction for crossings.
* `crossing_neg`: an eigenvalue below 1 needs X < 0. The eigenfunction's density must have opposite signs on crossing sheets, on average.
* `lt_iff`: λ < 2 exactly if T + 2X < 2W.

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

*Checks.* X for the first eigenfunction as density is −0.275 and −0.268 for genus 31 on two meshes, −0.117 and −0.115 for genus 49. T was
also measured for genus 31 without the identity, from ∇²f at 1500 random points of S³. Leaving out a layer of 0.05 and 0.03 around the
surface gives 0.28 and 0.40 (± 0.02), rising towards the predicted 0.53 as the layer shrinks. This is a rough check. It agrees
with the coefficient 2 and not with 4, which would need T ≈ 1.07.

## 4. What it means for a proof

A proof along this line has to show T ≥ 2W for eigenfunctions of embedded surfaces. The out-of-order surfaces do not stand in the
way, because there the missing piece is X and not T. The obstacle is the known one: for *general* densities T ≥ 2W is false on
ξ<sub>1,k</sub> with large k, although λ₁ = 2 there. The next idea has to use that u is an eigenfunction.

```bash
python3 numerics/crossing_yau.py
```

Source: H. Choi, A. Wang, *A first eigenvalue estimate for minimal hypersurfaces*, J. Differential Geom. 18 (1983).
