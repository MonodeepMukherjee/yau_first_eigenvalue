# Hyperbolic-hypersurface attack (numerical, not a proof)

Script: `scripts/attacks/hyperbolic_hypersurface_attack.py` → `results/hyperbolic_attack.json`,
figures in `visualizations/hyperbolic/` (450 DPI).

## Findings
- **Clifford family** `S^k(√(k/n)) × S^{n-k}(√((n-k)/n))` ⊂ S^{n+1}: λ₁ = n exactly for all
  2 ≤ n ≤ 40 and every k. This is consistent with Yau's conjecture; it is not new evidence.
- **Equidistant hypersurfaces in H^{n+1}** (principal curvatures tanh t) have Ric < 0. So
  Lichnerowicz- and Reilly-type lower bounds get *worse* on the hyperbolic side.
- **Verdict:** the hyperbolic picture does **not** close the gap between Choi–Wang (λ₁ ≥ n/2)
  and Yau (λ₁ = n). This is a negative result, recorded so it is not tried again.

## Figures
clifford_torus_eigenmode · hopf_hypersphere · poincare_geodesics · hyperboloid_equidistants ·
spectral_bounds
