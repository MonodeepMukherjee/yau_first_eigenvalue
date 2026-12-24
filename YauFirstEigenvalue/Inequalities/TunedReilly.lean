module

public import YauFirstEigenvalue.Inequalities.HessianResonance
public import Mathlib.Tactic

/-!
# The two-sided Reilly identity at a free parameter `μ`

`HessianResonance.two_sided_identity` reads `(2λ - n) W = T + n μ (1 - μ/(n+1)) F` with `T ≥ 0`.
Dropping only `T` gives `λ ≥ n/2 + n μ (1 - μ/(n+1)) F / (2W)`, with no choice of side. For
`0 < μ < n + 1` the correction is positive. It is not a uniform gain: `F / W` depends on `u` and on
the geometry, and the correction vanishes at `μ = n + 1` when `F / W` stays bounded.
See `results_ten/TEN_ATTACKS_REPORT.md`, attack 10.
-/

@[expose] public section

namespace YauFirstEigenvalue.TunedReilly

/-- The quantitative bound left after discarding the trace-free Hessian energy `T`. -/
theorem tuned_lower_bound (n lam μ W T F : ℝ) (hW : 0 < W) (hT : 0 ≤ T)
    (hid : (2 * lam - n) * W = T + n * μ * (1 - μ / (n + 1)) * F) :
    n / 2 + n * μ * (1 - μ / (n + 1)) * F / (2 * W) ≤ lam := by
  have h : n * μ * (1 - μ / (n + 1)) * F / W ≤ 2 * lam - n := by
    rw [div_le_iff₀ hW]
    linarith
  have e : n * μ * (1 - μ / (n + 1)) * F / (2 * W)
      = n * μ * (1 - μ / (n + 1)) * F / W / 2 := by ring
  rw [e]
  linarith

/-- Hence `λ > n/2` as soon as some `0 < μ < n + 1` has `F > 0`. -/
theorem half_dim_lt (n lam μ W T F : ℝ) (hn : 0 < n) (hμ : 0 < μ) (hμn : μ < n + 1)
    (hF : 0 < F) (hW : 0 < W) (hT : 0 ≤ T)
    (hid : (2 * lam - n) * W = T + n * μ * (1 - μ / (n + 1)) * F) : n / 2 < lam := by
  have hgap : 0 < 1 - μ / (n + 1) := by
    rw [sub_pos, div_lt_one (by linarith)]
    exact hμn
  have hpos : 0 < n * μ * (1 - μ / (n + 1)) * F / (2 * W) := by positivity
  linarith [tuned_lower_bound n lam μ W T F hW hT hid]

end YauFirstEigenvalue.TunedReilly
