import Mathlib.Data.Real.Basic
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

end YauConjecture