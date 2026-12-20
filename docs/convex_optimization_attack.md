# Convex-optimization attack on Yau's first eigenvalue conjecture

Script: `numerics/convex_optimization_yau_attack.py` · Data: `benchmarks/convex_optimization_yau_results.json` · Figures: `visualizations/convex_optimization/`

**Status: numerical consistency checks. This does not prove the conjecture.**

| Attack | Method | Result |
|---|---|---|
| A | Maximize λ₁ over the radius of S^k(r)×S^{n−k}(s), for n ≤ 30 and every k | The argmax matches the minimal radius r²=k/n to within 4.8e-5 (the grid's resolution). The maximum value is exactly n. |
| B | SDP certificate on the Clifford torus (FEM, 196 vertices): max t with K−tM+s·qqᵀ ⪰ 0 | λ₁(SDP)=2.0000000001 and λ₁(FEM)=2.0000000000, against a target of n=2. |
| C | SDP that maximizes λ₁ over edge-weight densities (mean 1, ρ∈[0.2,5]) | λ₁ rises from 2.0 to 2.8. These weights are only a surrogate: they do not keep a conformal metric with fixed area, so the gain is **not** a counterexample. |
| D | Rayleigh–Ritz with ambient polynomials (degree ≤3) on minimal S^k×S^{n−k}⊂S^{n+1}, n ≤ 12, plus a held-out Monte-Carlo check | Every (n,k) agrees with λ₁=n to within 2.5% (held-out check). The in-sample Monte-Carlo Ritz estimate is biased low, by up to 6.5%. |

Figures: `A_product_family_maxmin.png`, `BC_clifford_sdp.png`, `B_spectrum.png`, `D_rayleigh_ritz_heatmap.png`, `D_S3xS3_eigenmap.png` (S³×S³⊂S⁷ embedded by its first eigenfunctions).
