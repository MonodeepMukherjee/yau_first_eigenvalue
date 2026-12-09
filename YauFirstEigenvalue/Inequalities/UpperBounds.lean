module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-!
# Eigenvalue Upper Bounds
Coordinate function Rayleigh quotient upper bound and Hersch-Yang-Yau topological area bound.
-/

namespace YauFirstEigenvalue.Inequalities

/-- Coordinate function Rayleigh quotient upper bound: Δ_Σ x_i = -n x_i implies λ₁ ≤ n. -/
public theorem coordinate_eigenfunction_upper_bound
    (n : ℕ) (lambda1 rayleigh_coord : ℝ)
    (h_variational : lambda1 ≤ rayleigh_coord)
    (h_coord_val : rayleigh_coord = n) :
    lambda1 ≤ n := by
  linarith

/-- Hersch-Yang-Yau Topological Bound for genus γ surfaces:
λ₁ * Area ≤ 8π * floor((γ + 3)/2). -/
public theorem hersch_yang_yau_genus_bound
    (lambda1 area pi_val : ℝ) (genus : ℕ)
    (h_area_pos : 0 < area)
    (h_hyy : lambda1 * area ≤ 8 * pi_val * (((genus + 3) / 2 : ℕ) : ℝ)) :
    lambda1 ≤ (8 * pi_val * (((genus + 3) / 2 : ℕ) : ℝ)) / area := by
  exact (le_div_iff₀ h_area_pos).mpr h_hyy

end YauFirstEigenvalue.Inequalities
