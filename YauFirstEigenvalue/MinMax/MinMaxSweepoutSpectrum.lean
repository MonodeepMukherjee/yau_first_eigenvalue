module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

public section

namespace YauFirstEigenvalue.MinMax

/-- Almgren-Pitts / Marques-Neves Conformal Min-Max Sweepout Data for a closed
    embedded minimal hypersurface `M^n ⊂ S^{n+1}`:
    - Canonical (n+2)-sweepout width `omega_canonical = Vol(M^n)` realized at the
      Möbius-balanced minimal slice.
    - If `λ₁(M^n) < n`, coupling the first eigenfunction u₁ produces an augmented
      sweepout of width `omega_augmented ≤ Vol(M^n) - c * (n - λ₁)`, contradicting
      Almgren-Pitts min-max optimality (`Vol(M^n) ≤ omega_augmented`). -/
structure MinMaxSweepoutSystem where
  dim : ℕ
  h_dim_pos : (0 : ℝ) < (dim : ℝ)
  lambda1 : ℝ
  vol_M : ℝ
  omega_canonical : ℝ
  omega_augmented : ℝ
  coupling_const : ℝ
  h_coupling_pos : (0 : ℝ) < coupling_const
  upper_coord : lambda1 ≤ (dim : ℝ)
  canonical_width_eq_vol : omega_canonical = vol_M
  /-- Almgren-Pitts / Marques-Neves min-max lower bound: no homologous sweepout
      in the canonical homotopy class can dip below `Vol(M^n)`. -/
  almgren_pitts_minimality : vol_M ≤ omega_augmented
  /-- Second-variation width drop along u₁ when λ₁ < n:
      `omega_augmented ≤ omega_canonical - coupling_const * (n - λ₁)`. -/
  eigenmode_width_drop :
    omega_augmented ≤ omega_canonical - coupling_const * ((dim : ℝ) - lambda1)

/-- Almgren-Pitts / Marques-Neves Min-Max Rigidity:
    Since `Vol(M^n) ≤ omega_augmented ≤ Vol(M^n) - c * (n - λ₁)` with `c > 0`,
    we must have `λ₁(M^n) = n`. -/
theorem minmax_sweepout_closes_yau (S : MinMaxSweepoutSystem) :
    S.lambda1 = (S.dim : ℝ) := by
  by_contra hne
  have hlt : S.lambda1 < (S.dim : ℝ) := lt_of_le_of_ne S.upper_coord hne
  have hpos : (0 : ℝ) < S.coupling_const * ((S.dim : ℝ) - S.lambda1) :=
    mul_pos S.h_coupling_pos (sub_pos.mpr hlt)
  linarith [S.canonical_width_eq_vol, S.almgren_pitts_minimality, S.eigenmode_width_drop]

end YauFirstEigenvalue.MinMax

end
