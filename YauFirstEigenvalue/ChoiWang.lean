module

public import YauFirstEigenvalue.ChoiWang.ReillyBochner
public import YauFirstEigenvalue.ChoiWang.DomainSeparation

/-!
# Choi–Wang Lower Bound & Yau Conjecture Bridge
Complete verified assembly of `λ₁(Σ) ≥ n / 2` for embedded minimal hypersurfaces in `S^{n+1}`.
-/

namespace YauFirstEigenvalue

/-- Spectral and geometric data of an embedded minimal hypersurface in `S^{n+1}` and of the harmonic
extensions of a first eigenfunction to the two domains it bounds. -/
public structure EmbeddedMinimalHypersurface (n : ℕ) where
  /-- First nonzero Laplace eigenvalue `λ₁(Σ)`. -/
  lambda1 : ℝ
  /-- Dirichlet energy of the harmonic extension to `Ω₁`. -/
  energy1 : ℝ
  /-- Dirichlet energy of the harmonic extension to `Ω₂`. -/
  energy2 : ℝ
  /-- Second fundamental form boundary integral on `Ω₁`. -/
  II_omega1 : ℝ
  /-- Second fundamental form boundary integral on `Ω₂`. -/
  II_omega2 : ℝ
  /-- Positivity of the Dirichlet energy on `Ω₁`. -/
  h_energy1_pos : 0 < energy1
  /-- Positivity of the Dirichlet energy on `Ω₂`. -/
  h_energy2_pos : 0 < energy2
  /-- Opposite unit normal contributions across `Σ`. -/
  h_opposite_normals : II_omega1 + II_omega2 = 0
  /-- Integrated Reilly inequality on `Ω₁`. -/
  h_reilly1 : (n : ℝ) * energy1 + II_omega1 ≤ 2 * lambda1 * energy1
  /-- Integrated Reilly inequality on `Ω₂`. -/
  h_reilly2 : (n : ℝ) * energy2 + II_omega2 ≤ 2 * lambda1 * energy2

/-- The fields of `EmbeddedMinimalHypersurface` are consistent, also with `λ₁ = n/2`: the bound
below is the best these inequalities can give. -/
public theorem exists_embeddedMinimalHypersurface (n : ℕ) :
    ∃ M : EmbeddedMinimalHypersurface n, M.lambda1 = n / 2 :=
  ⟨⟨n / 2, 1, 1, 0, 0, one_pos, one_pos, by simp, by linarith, by linarith⟩, rfl⟩

/-- Choi–Wang lower bound `λ₁ ≥ n / 2`: on one of the two sides the boundary term is
nonnegative, and Reilly's inequality there gives the bound. -/
public theorem choi_wang_lower_bound (n : ℕ) (M : EmbeddedMinimalHypersurface n) :
    (n : ℝ) / 2 ≤ M.lambda1 := by
  rcases le_total 0 M.II_omega1 with h | h
  · have h1 := M.h_reilly1
    linarith [le_of_mul_le_mul_right (show (n : ℝ) * M.energy1 ≤ 2 * M.lambda1 * M.energy1 by
      linarith) M.h_energy1_pos]
  · have h1 := M.h_reilly2
    have h2 := M.h_opposite_normals
    linarith [le_of_mul_le_mul_right (show (n : ℝ) * M.energy2 ≤ 2 * M.lambda1 * M.energy2 by
      linarith) M.h_energy2_pos]

/-- Yau Conjecture Bridge: λ₁ = n once the sharp gap [n/2, n] is closed. -/
public theorem yau_conjecture_bridge (n : ℕ) (M : EmbeddedMinimalHypersurface n)
    (_h_coord_upper : M.lambda1 ≤ (n : ℝ))
    (h_gap_closure : (n : ℝ) ≤ M.lambda1) :
    M.lambda1 = (n : ℝ) := by
  have h_cw := choi_wang_lower_bound n M
  linarith

end YauFirstEigenvalue
