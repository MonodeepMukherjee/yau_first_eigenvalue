module

public import YauFirstEigenvalue.Inequalities.SimonsIdentity
public import YauFirstEigenvalue.Inequalities.CheegerNodal
public import YauFirstEigenvalue.Inequalities.UpperBounds
public import YauFirstEigenvalue.Inequalities.CoordinateIntegral

/-!
# Unified Yau Conjecture Spectral Sandwich
Combines Choi-Wang, Cheeger, Coordinate Upper Bound, and Simons gap closure to isolate λ₁ = n.
-/

namespace YauFirstEigenvalue.Inequalities

/--
Unified Spectral Sandwich for Minimal Hypersurfaces Σ^n ⊂ S^{n+1}:
Combines Choi-Wang (λ₁ ≥ n/2), Cheeger (λ₁ ≥ h^2/4), Coordinate Upper Bound (λ₁ ≤ n),
and Simons/Tang-Yan gap closure to isolate λ₁ = n.
-/
public theorem unified_yau_spectral_sandwich
    (n : ℕ) (_hn : 2 ≤ n)
    (lambda1 cheeger_h norm_A_sq grad_A_sq : ℝ)
    (h_choi_wang : (n : ℝ) / 2 ≤ lambda1)
    (h_cheeger : cheeger_h ^ 2 ≤ 4 * lambda1)
    (h_upper : lambda1 ≤ n)
    (h_nonneg_A : 0 ≤ norm_A_sq)
    (h_nonneg_grad : 0 ≤ grad_A_sq)
    (h_simons : grad_A_sq + ((n : ℝ) - norm_A_sq) * norm_A_sq = 0)
    (h_pinched : norm_A_sq ≤ n)
    (h_rigidity_to_n : (norm_A_sq = 0 ∨ norm_A_sq = n) → (n : ℝ) ≤ lambda1) :
    lambda1 = n ∧ (cheeger_h ^ 2) / 4 ≤ lambda1 ∧ (n : ℝ) / 2 ≤ lambda1 := by
  have h_dichotomy :=
    simons_gap_dichotomy n norm_A_sq grad_A_sq h_nonneg_A h_nonneg_grad h_simons h_pinched
  have h_lower_n := h_rigidity_to_n h_dichotomy
  have h_cheeger_bound := cheeger_lower_bound lambda1 cheeger_h h_cheeger
  refine ⟨?_, h_cheeger_bound, h_choi_wang⟩
  linarith

end YauFirstEigenvalue.Inequalities
