module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Reilly formula coupled with the SO(n+2) spectrum (algebraic skeleton)

The analytic inputs are recorded as real numbers with their sign constraints.
Each theorem is conditional: it shows that the listed hypotheses force
`λ₁ = n`. It does **not** prove Yau's conjecture; the hypotheses
(the Reilly defect identity and the k ≥ 2 Casimir barrier) are the open part.
-/

namespace YauFirstEigenvalue.Spectral

/-- Data for a first eigenfunction `u` (normalised `∫ u² = 1`) on `Σⁿ ⊂ Sⁿ⁺¹`,
its harmonic extension `û` to `Ω₊`, and the k = 1 / k ≥ 2 energy split. -/
structure ReillySOData (n : ℕ) where
  lambda1 : ℝ
  gradSq : ℝ          -- ∫_Σ |∇u|² = λ₁
  hessSq : ℝ          -- ∫_Ω |Hess û|²
  secondFF : ℝ        -- ∫_Σ II(∇u, ∇u) (sign fixed by choosing Ω₊)
  w1 : ℝ              -- energy fraction in the k = 1 SO(n+2) sector
  wHigh : ℝ           -- energy fraction in the k ≥ 2 sectors
  h_grad : gradSq = lambda1
  h_choi_wang : (n : ℝ) / 2 ≤ lambda1
  h_upper : lambda1 ≤ n
  h_hess : 0 ≤ hessSq
  h_ii : 0 ≤ secondFF
  h_w : w1 + wHigh = 1
  h_w1 : 0 ≤ w1
  h_wHigh : 0 ≤ wHigh

/-- Defect identity (hypothesis form): `(n - λ₁)·λ₁ = -(∫|Hess û|² + ∫ II(∇u,∇u)) + C·wHigh`
with Casimir excess `C`. -/
def DefectIdentity {n : ℕ} (D : ReillySOData n) (C : ℝ) : Prop :=
  ((n : ℝ) - D.lambda1) * D.lambda1 = -(D.hessSq + D.secondFF) + C * D.wHigh

/-- If the k ≥ 2 sectors carry no energy, the defect identity closes the gap. -/
theorem reilly_so_equivariant_closes_yau_gap {n : ℕ} (hn : 0 < n)
    (D : ReillySOData n) (C : ℝ) (hid : DefectIdentity D C) (hk : D.wHigh = 0) :
    D.lambda1 = n := by
  unfold DefectIdentity at hid
  have hpos : 0 < D.lambda1 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    linarith [D.h_choi_wang]
  rw [hk, mul_zero, add_zero] at hid
  have h1 : ((n : ℝ) - D.lambda1) * D.lambda1 ≤ 0 := by linarith [D.h_hess, D.h_ii]
  have h2 : 0 ≤ ((n : ℝ) - D.lambda1) * D.lambda1 :=
    mul_nonneg (by linarith [D.h_upper]) hpos.le
  have h3 : ((n : ℝ) - D.lambda1) * D.lambda1 = 0 := le_antisymm h1 h2
  rcases mul_eq_zero.mp h3 with h | h
  · linarith
  · linarith

/-- Casimir barrier: if the k ≥ 2 contribution is dominated by the Hessian and
second-fundamental-form terms, then `λ₁ ≥ n`, hence `λ₁ = n`. -/
theorem casimir_k2_barrier_implies_lambda1_eq_n {n : ℕ} (hn : 0 < n)
    (D : ReillySOData n) (C : ℝ) (hid : DefectIdentity D C)
    (hbar : C * D.wHigh ≤ D.hessSq + D.secondFF) :
    D.lambda1 = n := by
  unfold DefectIdentity at hid
  have hpos : 0 < D.lambda1 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    linarith [D.h_choi_wang]
  have h1 : ((n : ℝ) - D.lambda1) * D.lambda1 ≤ 0 := by linarith
  have h2 : 0 ≤ ((n : ℝ) - D.lambda1) * D.lambda1 :=
    mul_nonneg (by linarith [D.h_upper]) hpos.le
  rcases mul_eq_zero.mp (le_antisymm h1 h2) with h | h
  · linarith
  · linarith

/-- Consistency on Clifford hypersurfaces `Sᵏ × Sⁿ⁻ᵏ`: coordinates are first
eigenfunctions (λ₁ = n), û is linear (Hess û = 0), II-term and k ≥ 2 weight vanish. -/
theorem clifford_consistent (n : ℕ) (hn : 0 < n) (C : ℝ) :
    ∃ D : ReillySOData n, DefectIdentity D C ∧ D.lambda1 = n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let D : ReillySOData n :=
    { lambda1 := n, gradSq := n, hessSq := 0, secondFF := 0, w1 := 1, wHigh := 0
      h_grad := rfl
      h_choi_wang := by linarith
      h_upper := le_refl _
      h_hess := le_refl _
      h_ii := le_refl _
      h_w := by norm_num
      h_w1 := by norm_num
      h_wHigh := le_refl _ }
  refine ⟨D, ?_, rfl⟩
  change ((n : ℝ) - n) * n = -(0 + 0) + C * 0
  simp

end YauFirstEigenvalue.Spectral
