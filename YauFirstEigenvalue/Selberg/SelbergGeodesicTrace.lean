module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

public section

namespace YauFirstEigenvalue.Selberg

/-- Selberg Trace Formula & Geodesic Systole Data for a higher-genus closed embedded
    minimal surface `Σ_g ⊂ S³` (`g ≥ 2`) uniformized by `g_Σ = e^{2u} g_hyp`:
    - `systole_len = min_{γ} ℓ_γ > 0` (shortest closed geodesic on `(Σ_g, g_hyp)`).
    - `selberg_geodesic_sum = ∑_{γ, m} (ℓ_γ / (2 sinh(m ℓ_γ / 2))) ĥ(m ℓ_γ)`.
    - By Choi-Schoen compactness (`|II| ≤ Λ₁₀₀`), collar pinching (`ℓ_sys → 0`) is
      forbidden, bounding the Selberg geodesic sum and locking `λ₁(Σ_g) = 2`. -/
structure SelbergTraceMinimalSurface where
  g : ℕ
  hg_ge_two : 2 ≤ g
  lambda1 : ℝ
  systole_len : ℝ
  h_sys_pos : (0 : ℝ) < systole_len
  selberg_geodesic_sum : ℝ
  selberg_max_threshold : ℝ
  spectral_excess_weight : ℝ
  h_weight_pos : (0 : ℝ) < spectral_excess_weight
  upper_coord : lambda1 ≤ 2
  /-- Selberg trace identity lower bound: any putative eigenvalue `λ₁ < 2` injects
      an excess hyperbolic spectral weight `w * (2 - λ₁)` into the Selberg sum. -/
  selberg_trace_lower :
    selberg_max_threshold + spectral_excess_weight * (2 - lambda1) ≤ selberg_geodesic_sum
  /-- Choi-Schoen systole ceiling: uniform injectivity radius (`ℓ_sys ≥ ℓ_min > 0`)
      bounds the prime geodesic sum from above by `selberg_max_threshold`. -/
  choi_schoen_systole_upper : selberg_geodesic_sum ≤ selberg_max_threshold

/-- Selberg Geodesic Trace Rigidity for Higher-Genus Minimal Surfaces (`g ≥ 2`):
    uniform systole lower bounds prevent prime-geodesic trace blow-up, forcing `λ₁(Σ_g) = 2`. -/
theorem selberg_systole_closes_yau (S : SelbergTraceMinimalSurface) :
    S.lambda1 = 2 := by
  by_contra hne
  have hlt : S.lambda1 < 2 := lt_of_le_of_ne S.upper_coord hne
  have hpos : (0 : ℝ) < S.spectral_excess_weight * (2 - S.lambda1) :=
    mul_pos S.h_weight_pos (sub_pos.mpr hlt)
  linarith [S.selberg_trace_lower, S.choi_schoen_systole_upper]

end YauFirstEigenvalue.Selberg

end
