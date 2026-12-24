# Ten attacks on the hypotheses of Yau's conjecture

**Status: no counterexample to the conjecture, and no proof.** Each attack changes one hypothesis
and computes λ₁, to see which hypotheses a proof has to use. The examples are classical and no
novelty is claimed. Values come from
[`numerics/relaxed_hypotheses.py`](../numerics/relaxed_hypotheses.py).

| # | Change | Example | λ₁ against its target | Verdict |
| :-: | :-- | :-- | :-- | :-- |
| 1 | codimension > 1 | torus in S²³ from the lattice points with \|ξ\|² = 25 | 0.08 < 2 | **fails**, embedded and minimal |
| 2 | immersed, not embedded | m-fold cover of the Clifford torus | 2/m² < 2 | **fails** |
| 3 | not minimal | S¹(a) × S¹(b) ⊂ S³, a ≠ b | 1/max(a², b²) < 2 | **fails**, embedded |
| 4 | ambient ℂPᵐ, target Ric = 2m+2 | minimal geodesic sphere, tan²r = 2m−1 | 4m ≥ 2m+2 (m = 2, 3, 6) | holds |
| 5 | ambient Sᵖ(a) × S^q(b) Einstein, target Ric | equator in the first factor | equals Ric (p = 3, 4, 7) | holds, sharp |
| 6 | singular points allowed | suspension of minimal Σⁿ⁻¹ ⊂ Sⁿ | min(n, α(α+n−1)), α(α+n−2) = λ₁(Σ) | reduces to dimension n−1 |
| 7 | boundary allowed, Neumann | cap of the great S², radius θ > 90° | below 2 (1.59 at 120°) | **fails** |
| 8 | self-shrinkers, drift Laplacian, target ½ | S^k(√(2k)) × ℝ^{n−k} | ½ | holds, sharp |
| 9 | products in higher codimension | scaled Σ₁ × Σ₂ | n only if each λ₁(Σᵢ) = dim Σᵢ | inherits failures |
| 10 | one-sided hypersurface | ℝP² ⊂ ℝP³ | 6 ≥ 2 | holds |

## What this says about a proof

Embeddedness (2), minimality (3), closedness (7) and codimension one (1) are each needed: dropping
any one of them gives λ₁ below the target. In particular an argument that uses only Takahashi's
identity Δx = −nx and the injectivity of x cannot work, by attack 1.

Attack 6 says that among hypersurfaces with two singular points, a counterexample in dimension
n−1 gives one in dimension n.

## Lean

[`CodimensionWitness`](../YauFirstEigenvalue/Inequalities/CodimensionWitness.lean) checks the
arithmetic of attack 1: equal lengths, isotropy, that the frequencies separate points, and
2/25 < 2. Takahashi's theorem and the torus spectrum are not formalized. The other nine rows are
closed-form or numerical and are not formalized.

## Reproduce

```bash
python3 numerics/relaxed_hypotheses.py
```
