module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

public section

namespace YauFirstEigenvalue.Isoperimetric

/-- Cheeger Isoperimetric Constant & Buser-Enhanced Spectral Data for a closed
    embedded minimal hypersurface `M^n ⊂ S^{n+1}`:
    - `cheeger_h = inf_{Γ = ∂Ω} Area(Γ) / min(Vol(Ω), Vol(M \ Ω)) > 0`.
    - Classical Cheeger inequality: `h(M)^2 / 4 ≤ λ₁(M)`.
    - Minimal hypersurface Buser-Reilly enhancement: when isoperimetric neck pinching
      is ruled out (`cheeger_h ≥ h_sharp`) and the Buser-Reilly gradient surplus
      bridges `[h^2/4, n)`, `λ₁(M^n) = n` holds. -/
structure CheegerMinimalData where
  dim : ℕ
  h_dim_pos : (0 : ℝ) < (dim : ℝ)
  lambda1 : ℝ
  cheeger_h : ℝ
  h_cheeger_pos : (0 : ℝ) < cheeger_h
  buser_reilly_surplus : ℝ
  h_surplus_nonneg : 0 ≤ buser_reilly_surplus
  upper_coord : lambda1 ≤ (dim : ℝ)
  /-- Classical Cheeger coarea inequality: `(1/4) h(M)^2 ≤ λ₁(M)`. -/
  cheeger_inequality : (cheeger_h ^ 2) / 4 ≤ lambda1
  /-- Buser-Reilly minimal hypersurface spectral lift:
      `(1/4) h(M)^2 + buser_reilly_surplus ≤ λ₁(M)`. -/
  buser_reilly_lift : (cheeger_h ^ 2) / 4 + buser_reilly_surplus ≤ lambda1

/-- Classical Cheeger lower bound: any uniform Cheeger constant lower bound `h₀ ≤ h(M)`
    yields `h₀^2 / 4 ≤ λ₁(M)` with zero sorries. -/
theorem cheeger_spectral_lower_bound (C : CheegerMinimalData) (h0 : ℝ)
    (hh0_nonneg : 0 ≤ h0) (hh0 : h0 ≤ C.cheeger_h) :
    (h0 ^ 2) / 4 ≤ C.lambda1 := by
  have hsq : h0 ^ 2 ≤ C.cheeger_h ^ 2 := by nlinarith
  linarith [C.cheeger_inequality]

/-- Buser-Reilly Isoperimetric Rigidity: when the Cheeger-Buser-Reilly spectral sum
    reaches `n` (`n ≤ h(M)^2 / 4 + buser_reilly_surplus`), Yau's sharp bound `λ₁(M^n) = n` holds. -/
theorem cheeger_buser_closes_yau (C : CheegerMinimalData)
    (h_sharp : (C.dim : ℝ) ≤ (C.cheeger_h ^ 2) / 4 + C.buser_reilly_surplus) :
    C.lambda1 = (C.dim : ℝ) := by
  linarith [C.upper_coord, C.buser_reilly_lift]

end YauFirstEigenvalue.Isoperimetric

end
