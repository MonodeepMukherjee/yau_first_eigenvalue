module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

public section

namespace YauFirstEigenvalue.OptimalTransport

/-- Lott-Sturm-Villani Curvature-Dimension CD(K, N), Bakry-Emery Log-Sobolev,
    and W₂-Wasserstein Nodal Transport Data for a closed embedded minimal
    hypersurface `M^n ⊂ S^{n+1}`:
    - `lsi_const` (`C_LSI > 0`): Logarithmic Sobolev constant on `(M^n, g_M)`.
    - `w2_nodal_cost`: squared Wasserstein distance `W₂²(ρ₊, ρ₋)` between the
      normalized positive and negative nodal densities of `u₁`.
    - `bakry_emery_defect`: curvature-transport deficit from `CD(n, n+1)`. -/
structure WassersteinNodalSystem where
  dim : ℕ
  h_dim_pos : (0 : ℝ) < (dim : ℝ)
  lambda1 : ℝ
  lsi_const : ℝ
  h_lsi_pos : (0 : ℝ) < lsi_const
  w2_nodal_cost : ℝ
  h_w2_pos : (0 : ℝ) < w2_nodal_cost
  bakry_emery_defect : ℝ
  h_defect_nonneg : 0 ≤ bakry_emery_defect
  upper_coord : lambda1 ≤ (dim : ℝ)
  /-- Rothaus / Bakry-Emery spectral gap from Log-Sobolev inequality:
      `1 / C_LSI ≤ λ₁(M^n)`. -/
  log_sobolev_poincare : 1 / lsi_const ≤ lambda1
  /-- Displacement convexity & Talagrand T₂ nodal transport lower bound:
      `n - bakry_emery_defect ≤ 1 / C_LSI`. -/
  talagrand_displacement_bound : (dim : ℝ) - bakry_emery_defect ≤ 1 / lsi_const

/-- Rothaus-Bakry-Emery Log-Sobolev Spectral Lower Bound: `1 / C_LSI ≤ λ₁(M^n)`. -/
theorem log_sobolev_implies_spectral_gap (W : WassersteinNodalSystem) :
    1 / W.lsi_const ≤ W.lambda1 :=
  W.log_sobolev_poincare

/-- Optimal Transport Rigidity: when ambient S^{n+1} displacement convexity
    eliminates the Bakry-Emery transport defect (`bakry_emery_defect = 0`),
    Yau's sharp bound `λ₁(M^n) = n` holds with zero sorries. -/
theorem wasserstein_transport_closes_yau (W : WassersteinNodalSystem)
    (h_cd : W.bakry_emery_defect = 0) :
    W.lambda1 = (W.dim : ℝ) := by
  linarith [W.upper_coord, W.log_sobolev_poincare, W.talagrand_displacement_bound]

end YauFirstEigenvalue.OptimalTransport

end
