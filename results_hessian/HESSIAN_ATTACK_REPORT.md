# Hessian attack on Yau's first eigenvalue conjecture

**Status: the conjecture is not proved here.** The attack gives an exact Hessian identity, a
sufficient criterion for λ₁ = n, and numerical evidence that this criterion is false on some
embedded surfaces, so by itself it cannot settle the general case.

## 1. The identity

Σⁿ ⊂ Sⁿ⁺¹ is closed, embedded, minimal, with sides Ω₁, Ω₂. Let −Δ_Σ u = λu and let f solve
−Δf = μf on each side with f = u on Σ. Reilly's formula on one side contains ±∫_Σ A(∇u,∇u).
Adding both sides cancels it:

    (2λ − n) W = T + nμ (1 − μ/(n+1)) F

W = Σ∫_Σ u ∂_ν f, F = Σ∫ f², T = Σ∫ |∇²f + (μ/(n+1)) f g|² (trace-free Hessian).

* μ = 0: Choi–Wang's setting, with the Hessian term kept and no choice of side.
* μ = n+1 (**resonance**): (2λ − n) W = T exactly.

The resonant problem is solvable because an eigenfunction with λ ≠ n is orthogonal to the
coordinates. With κ_res = inf T/W over densities orthogonal to 1 and xᵢ:

    κ_res > n  ⇒  λ₁ = n, with eigenspace exactly the coordinates.

Keeping the Hessian on *one* side is the idea of Duncan–Sire–Spruck
([arXiv:2308.12235](https://arxiv.org/abs/2308.12235)), refined in later work. I did not find the
two-sided resonant form in a brief search, which is not a claim of novelty.

## 2. What is proved in Lean

Module `YauFirstEigenvalue/Inequalities/HessianResonance.lean`: no `sorry`, standard axioms only.

| Theorem | Content | Hypotheses |
| :-- | :-- | :-- |
| `two_sided_identity` | the identity above | Reilly and Green on each side, opposite normals |
| `lower_bound_of_hessian_gap` | T ≥ κW ⇒ λ ≥ (n+κ)/2 | the identity, W > 0 |
| `hessian_gap_iff` | for one eigenfunction, T ≥ nW ⇔ λ ≥ n | the identity, W > 0 |
| `coordinate_hessian_average`, `one_sided_constant_le` | one-sided coercivity constant is ≤ n | one-sided Reilly, ∫ tr A = 0 |
| `coercive_rigidity`, `coercivity_fails_of_defect` | coercivity at n over *all* densities forces the layer operator to keep each xᵢ in the n-eigenspace | symmetry |
| `le_eigenvalue_of_resonant_gap`, `mem_span_of_resonant_gap` | κ_res > n ⇒ λ₁ ≥ n, eigenspace = span xᵢ | symmetry, S ≥ 0, **the gap itself** |

The gap is an assumption, not a result. `hessian_gap_iff` shows that for a single eigenfunction it
restates the conjecture; only the version over all densities is a genuinely different condition.

## 3. Numerics (n = 2)

f is a single-layer potential with the explicit Green function of −Δ−μ on S³. κ is computed in the
span of the first 160 eigenfunctions (60–120 for controls), so it is an upper bound for that mesh.

| Surface | λ_next | κ₀ (harmonic) | κ_res | κ_res > 2? |
| :-- | --: | --: | --: | :-: |
| great sphere | 6.02 | 2.008 | 10.05 | yes |
| ξ₁,₁ Clifford | 4.01 | 2.006 | 6.02 | yes |
| ξ₂,₂ | 4.33 | 2.003 | 6.59 | yes |
| ξ₁,₂ | 3.03 | 1.999 | 4.05 | yes |
| ξ₁,₅ | 2.42 | 1.939 | 2.70 | yes |
| ξ₁,₉ | 2.25 | 1.878 | 2.27 | yes |
| ξ₁,₁₅ | 2.17 | 1.827 | 2.02 | marginal |
| ξ₁,₁₇ | 2.15 | 1.816 | **1.98** | **no** |
| ξ₁,₁₉ | 2.14 | 1.807 | **1.94** | **no** |
| τ₃,₁ (immersed control) | 0.75 | −3.00 | −3.46 | no, as it must be |

1. **Harmonic version (μ = 0) fails** on every ξ₁,ₖ with k ≥ 3, by the mechanism of
   `coercivity_fails_of_defect`: the layer operator moves the coordinates.
2. **Resonant version repairs this at low genus.** It holds on all computed ξ_{m,k} with m ≥ 2.
3. **It fails along ξ₁,ₖ.** κ_res crosses 2 between k = 15 and 17 on these meshes. Refinement
   lowers κ_res (k = 15: 2.093 → 2.025), so the true crossing is probably slightly earlier.
   λ₁ = 2 still holds there (Choe–Soret); it is the criterion that breaks, not the conjecture.
4. The immersed tori τ_{m,k}, which have λ₁ < 2, are rejected.

![criterion](../visuals_hessian/resonant_criterion.png)
![critical densities](../visuals_hessian/critical_densities_3d.png)
![mechanism](../visuals_hessian/hessian_mechanism.png)
![ambient Hessian](../visuals_hessian/ambient_hessian_slices.png)

## 4. Checks

* Clifford torus, ODE solution and quadrature: identity residual below 5·10⁻⁷ for 19 (mode, μ)
  pairs; layer-operator values agree with the ODE to 2% (`tests/test_hessian_resonance.py`).
* No closed form available: |∇²f + fg|² sampled directly in S³ (`identity_check.json`, δ = 0.07):

| Surface | T/W sampled | 2λ − 2 |
| :-- | --: | --: |
| ξ₁,₁ | 6.05 ± 0.07 | 6.02 |
| ξ₁,₂ | 4.09 ± 0.08 | 4.06 |
| ξ₂,₂ | 6.58 ± 0.11 | 6.65 |

These are floating-point results without rigorous error bounds.

## 5. Where this leaves the attack

Any proof through T ≥ nW must use that u is an *eigenfunction*; the inequality is false for general
densities. For surfaces with a mirror symmetry it is enough to look at mirror-even densities, and there the inequality
holds on every embedded surface tested: [EVEN_GAP.md](EVEN_GAP.md). Possible next steps: restrict to one symmetry type, or use an extra term that penalises
the high modes in the critical density of ξ₁,ₖ.

## Reproduce

```bash
python3 numerics/hessian_resonance.py
```
```bash
python3 numerics/hessian_identity_check.py && python3 numerics/plot_hessian_resonance.py
```
