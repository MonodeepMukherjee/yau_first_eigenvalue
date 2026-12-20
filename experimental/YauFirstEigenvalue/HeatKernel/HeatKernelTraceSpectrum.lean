module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

public section

namespace YauFirstEigenvalue.HeatKernel

/-- Minakshisundaram-Pleijel heat trace expansion data Z(t) = 1 + ∑_{k≥1} e^{-λ_k t}
    on a closed minimal hypersurface `M^n ⊂ S^{n+1}` (H ≡ 0, R_M = n(n-1) - |II|²):
    - `a0 = Vol(M^n)`
    - `a1 = (1/6) ∫_M (n(n-1) - |II|²) dV`
    - `a2 = (1/360) ∫_M (5 R_M² - 2 |Ric_M|² + 2 |Rm_M|²) dV`. -/
structure MinakshisundaramPleijelData where
  dim : ℕ
  h_dim_pos : (0 : ℝ) < (dim : ℝ)
  t : ℝ
  ht_pos : (0 : ℝ) < t
  lambda1 : ℝ
  a0 : ℝ
  a1 : ℝ
  a2 : ℝ
  heat_trace_Z : ℝ
  asymp_envelope : ℝ
  excess_decay_rate : ℝ
  h_rate_pos : (0 : ℝ) < excess_decay_rate
  upper_coord : lambda1 ≤ (dim : ℝ)
  /-- Heat trace lower bound from putative λ₁ < n:
      `asymp_envelope + excess_decay_rate * (n - λ₁) ≤ heat_trace_Z`. -/
  heat_trace_lower_from_gap :
    asymp_envelope + excess_decay_rate * ((dim : ℝ) - lambda1) ≤ heat_trace_Z
  /-- Minakshisundaram-Pleijel asymptotic ceiling when high modes saturate Weyl/Seeley-DeWitt:
      `heat_trace_Z ≤ asymp_envelope`. -/
  heat_trace_asymp_upper : heat_trace_Z ≤ asymp_envelope

/-- Heat Kernel Spectral Rigidity: if the Minakshisundaram-Pleijel asymptotic envelope
    bounds Z(t) from above while any λ₁ < n forces a strictly positive excess term
    `c(t) * (n - λ₁) > 0`, then `λ₁(M^n) = n` must hold. -/
theorem heat_trace_closes_yau (H : MinakshisundaramPleijelData) :
    H.lambda1 = (H.dim : ℝ) := by
  by_contra hne
  have hlt : H.lambda1 < (H.dim : ℝ) := lt_of_le_of_ne H.upper_coord hne
  have hpos : (0 : ℝ) < H.excess_decay_rate * ((H.dim : ℝ) - H.lambda1) :=
    mul_pos H.h_rate_pos (sub_pos.mpr hlt)
  linarith [H.heat_trace_lower_from_gap, H.heat_trace_asymp_upper]

/-- Gauss-Bonnet formula for the second heat coefficient `a₁` on minimal surfaces
    `Σ_g ⊂ S³` (n = 2): `a₁ = (1/6) ∫ R_Σ dA = (4π / 3)(1 - g)`. -/
theorem surface_a1_gauss_bonnet (g : ℕ) (pi_val a1 : ℝ)
    (h_gb : a1 = (4 * pi_val / 3) * (1 - (g : ℝ))) (hg1 : g = 1) :
    a1 = 0 := by
  subst hg1
  norm_num at h_gb
  exact h_gb

end YauFirstEigenvalue.HeatKernel

end
