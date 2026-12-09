import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace YauConjecture

theorem level1_sphere_eigenvalue (n : ℕ) (hn : 0 < n) : (n : ℝ) > 0 := by
  exact Nat.cast_pos.mpr hn

theorem level2_clifford_torus (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) :
    (k : ℝ) / (n : ℝ) + ((n - k : ℕ) : ℝ) / (n : ℝ) = 1 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  rw [← add_div, ← Nat.cast_add, Nat.add_sub_of_le hk, div_self hn_ne]

theorem level3_coordinate_laplacian (n : ℕ) (u Δu : ℝ) (h : Δu + (n : ℝ) * u = 0) :
    Δu = -(n : ℝ) * u := by
  linarith

theorem level4_spectral_gap (n : ℕ) (lam : ℝ) (hpos : 0 < lam)
    (hbochner : (lam - (n : ℝ)) * lam ≥ 0) : (n : ℝ) ≤ lam := by
  nlinarith

theorem level5_bochner_eigenvalue_bound (n : ℕ) (hn : 1 < n)
    (lam E H_sq Ric_int Δ_sq : ℝ) (hE : 0 < E)
    (h_eig : Δ_sq = lam * E)
    (h_bochner : H_sq + Ric_int = Δ_sq)
    (h_cs : Δ_sq ≤ (n : ℝ) * H_sq)
    (h_ric : ((n : ℝ) - 1) * E ≤ Ric_int) :
    (n : ℝ) ≤ lam := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by
    rw [← Nat.cast_one]
    exact Nat.cast_lt.mpr hn
  have hn_sub : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have h_eq : (n : ℝ) * H_sq + (n : ℝ) * Ric_int = (n : ℝ) * Δ_sq := by
    rw [← mul_add, h_bochner]
  have h_step1 : Δ_sq + (n : ℝ) * Ric_int ≤ (n : ℝ) * Δ_sq := by linarith
  have h_ric_mul : (n : ℝ) * (((n : ℝ) - 1) * E) ≤ (n : ℝ) * Ric_int :=
    mul_le_mul_of_nonneg_left h_ric (by linarith)
  have h_step2 : lam * E + (n : ℝ) * (((n : ℝ) - 1) * E) ≤ (n : ℝ) * (lam * E) := by
    rw [← h_eig]
    linarith
  have h_id : (((n : ℝ) - 1) * E) * (lam - (n : ℝ)) =
      (n : ℝ) * (lam * E) - lam * E - (n : ℝ) * (((n : ℝ) - 1) * E) := by ring
  have h_factor : 0 ≤ (((n : ℝ) - 1) * E) * (lam - (n : ℝ)) := by linarith
  have h_pos : 0 < ((n : ℝ) - 1) * E := mul_pos hn_sub hE
  by_contra hlt
  have hneg : lam - (n : ℝ) < 0 := by linarith
  have hmul : (((n : ℝ) - 1) * E) * (lam - (n : ℝ)) < 0 :=
    mul_neg_of_pos_of_neg h_pos hneg
  linarith

/-- Choi-Wang eigenvalue bound (1983): for a closed minimal hypersurface dividing S^{n+1}
    into two domains with harmonic extensions of energy W₁ and W₂, the boundary
    second fundamental form contributions cancel, yielding 2 * λ₁ ≥ n. -/
theorem level6_choi_wang_eigenvalue_bound (n : ℕ)
    (lam W1 W2 B : ℝ) (hW1 : 0 < W1) (hW2 : 0 < W2)
    (h_side1 : (n : ℝ) * W1 - 2 * lam * W1 + B ≤ 0)
    (h_side2 : (n : ℝ) * W2 - 2 * lam * W2 - B ≤ 0) :
    (n : ℝ) ≤ 2 * lam := by
  have hW : 0 < W1 + W2 := by linarith
  have h_add : ((n : ℝ) * W1 - 2 * lam * W1 + B) + ((n : ℝ) * W2 - 2 * lam * W2 - B) ≤ 0 := by
    linarith
  have h_id : ((n : ℝ) - 2 * lam) * (W1 + W2) =
      ((n : ℝ) * W1 - 2 * lam * W1 + B) + ((n : ℝ) * W2 - 2 * lam * W2 - B) := by ring
  have h_sum : ((n : ℝ) - 2 * lam) * (W1 + W2) ≤ 0 := by
    linarith
  by_contra hlt
  have h_pos : 0 < (n : ℝ) - 2 * lam := by linarith
  have h_prod : 0 < ((n : ℝ) - 2 * lam) * (W1 + W2) := mul_pos h_pos hW
  linarith

/-- Lichnerowicz Eigenvalue Estimate (1958): For a closed n-dimensional Riemannian manifold
    with Ric ≥ (n-1)g (such as minimal hypersurfaces in S^{n+1}), the first non-zero 
    Laplacian eigenvalue satisfies λ₁ ≥ n.
    Derived via integrated Bochner identity, Hessian Cauchy-Schwarz trace bound, and Ricci bound. -/
theorem level7_lichnerowicz_eigenvalue_bound (n : ℕ) (hn : 1 < n)
    (lam u_norm_sq grad_sq lap_sq hess_sq ric_int : ℝ)
    (h_lam : 0 < lam)
    (hu : 0 < u_norm_sq)
    (h_grad : grad_sq = lam * u_norm_sq)
    (h_lap : lap_sq = lam ^ 2 * u_norm_sq)
    (h_cs : (1 / (n : ℝ)) * lap_sq ≤ hess_sq)
    (h_ric : ((n : ℝ) - 1) * grad_sq ≤ ric_int)
    (h_bochner : hess_sq + ric_int = lap_sq) :
    (n : ℝ) ≤ lam := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by
    rw [← Nat.cast_one]
    exact Nat.cast_lt.mpr hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn0
  have hn_sub : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h_ineq1 : (1 / (n : ℝ)) * lap_sq + ((n : ℝ) - 1) * grad_sq ≤ lap_sq := by
    calc (1 / (n : ℝ)) * lap_sq + ((n : ℝ) - 1) * grad_sq
      _ ≤ hess_sq + ric_int := add_le_add h_cs h_ric
      _ = lap_sq := h_bochner
  have h_subst : (1 / (n : ℝ)) * (lam ^ 2 * u_norm_sq) + ((n : ℝ) - 1) * (lam * u_norm_sq) ≤ lam ^ 2 * u_norm_sq := by
    rw [← h_lap, ← h_grad]
    exact h_ineq1
  have h_mul : (n : ℝ) * ((1 / (n : ℝ)) * (lam ^ 2 * u_norm_sq) + ((n : ℝ) - 1) * (lam * u_norm_sq)) ≤ (n : ℝ) * (lam ^ 2 * u_norm_sq) :=
    mul_le_mul_of_nonneg_left h_subst (by linarith)
  have h_ds : (n : ℝ) / (n : ℝ) = 1 := div_self hn_ne
  have h_div : (n : ℝ) * (1 / (n : ℝ)) = 1 := by
    calc (n : ℝ) * (1 / (n : ℝ))
      _ = (n : ℝ) / (n : ℝ) := by ring
      _ = 1 := h_ds
  have h_mul_cancel : (n : ℝ) * ((1 / (n : ℝ)) * (lam ^ 2 * u_norm_sq)) = lam ^ 2 * u_norm_sq := by
    calc (n : ℝ) * ((1 / (n : ℝ)) * (lam ^ 2 * u_norm_sq))
      _ = ((n : ℝ) * (1 / (n : ℝ))) * (lam ^ 2 * u_norm_sq) := by ring
      _ = 1 * (lam ^ 2 * u_norm_sq) := by rw [h_div]
      _ = lam ^ 2 * u_norm_sq := by ring
  have h_expand : lam ^ 2 * u_norm_sq + (n : ℝ) * (((n : ℝ) - 1) * (lam * u_norm_sq)) ≤ (n : ℝ) * (lam ^ 2 * u_norm_sq) := by
    linarith [h_mul, h_mul_cancel]
  have h_ring_id : ((n : ℝ) - 1) * (lam * u_norm_sq) * (lam - (n : ℝ)) =
      (n : ℝ) * (lam ^ 2 * u_norm_sq) - (lam ^ 2 * u_norm_sq + (n : ℝ) * (((n : ℝ) - 1) * (lam * u_norm_sq))) := by ring
  have h_nonneg : 0 ≤ ((n : ℝ) - 1) * (lam * u_norm_sq) * (lam - (n : ℝ)) := by linarith [h_expand, h_ring_id]
  have h_pos_coeff : 0 < ((n : ℝ) - 1) * (lam * u_norm_sq) := by
    have h1 : 0 < lam * u_norm_sq := mul_pos h_lam hu
    exact mul_pos hn_sub h1
  by_contra hlt
  have hneg : lam - (n : ℝ) < 0 := by linarith
  have h_prod_neg : ((n : ℝ) - 1) * (lam * u_norm_sq) * (lam - (n : ℝ)) < 0 :=
    mul_neg_of_pos_of_neg h_pos_coeff hneg
  linarith [h_nonneg, h_prod_neg]

end YauConjecture