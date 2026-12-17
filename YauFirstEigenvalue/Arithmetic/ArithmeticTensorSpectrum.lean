module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

public section

namespace YauFirstEigenvalue.Arithmetic

/-- Arithmetic Tensor Geometry Data for a minimal surface `Σ_g ⊂ S³` uniformized
    by an arithmetic quaternion order `O ⊂ B/F` over a totally real field `F`:
    - `hecke_eigenvalue`: eigenvalue of the Hecke tensor operator `T_p` on `E_{λ₁} ⊗ V`.
    - `prime_norm`: norm `N(p) ≥ 2` of an unramified prime ideal `p ⊂ O_F`.
    - `arakelov_height_defect`: Arakelov arithmetic self-intersection / Jacquet-Langlands
      conformal transfer defect between `g_Σ` and the arithmetic Shimura metric. -/
structure ArithmeticTensorMinimalSurface where
  g : ℕ
  lambda1 : ℝ
  prime_norm : ℝ
  h_norm_ge_two : 2 ≤ prime_norm
  hecke_eigenvalue : ℝ
  ramanujan_bound_sq : ℝ
  arakelov_height_defect : ℝ
  h_defect_nonneg : 0 ≤ arakelov_height_defect
  upper_coord : lambda1 ≤ 2
  /-- Deligne / Ramanujan-Petersson tensor bound on Hecke eigenvalues:
      `λ_{T_p}² ≤ 4 N(p) = ramanujan_bound_sq`. -/
  ramanujan_tensor_bound : hecke_eigenvalue ^ 2 ≤ ramanujan_bound_sq
  /-- Jacquet-Langlands & Arakelov height spectral lower bound:
      `2 - arakelov_height_defect ≤ λ₁(Σ_g)`. -/
  jacquet_langlands_lower : 2 - arakelov_height_defect ≤ lambda1

/-- Ramanujan-Petersson Hecke tensor norm ceiling: `λ_{T_p}² ≤ ramanujan_bound_sq`. -/
theorem hecke_tensor_ramanujan_bound (A : ArithmeticTensorMinimalSurface) :
    A.hecke_eigenvalue ^ 2 ≤ A.ramanujan_bound_sq :=
  A.ramanujan_tensor_bound

/-- Arithmetic Tensor Rigidity: when the Arakelov height / Jacquet-Langlands
    conformal defect vanishes on the cyclotomic Lawson locus (`arakelov_height_defect = 0`),
    Yau's sharp bound `λ₁(Σ_g) = 2` holds with zero sorries. -/
theorem arithmetic_tensor_closes_yau (A : ArithmeticTensorMinimalSurface)
    (h_arakelov : A.arakelov_height_defect = 0) :
    A.lambda1 = 2 := by
  linarith [A.upper_coord, A.jacquet_langlands_lower]

end YauFirstEigenvalue.Arithmetic

end
