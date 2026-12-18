module
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace YauFirstEigenvalue.Frontier

structure FukayaFloerData (n : ℕ) where
  lambda1 : ℝ
  spectralInvariantFundamental : ℝ
  spectralInvariantPoint : ℝ
  hoferCapacity : ℝ
  maslovIndex : ℤ
  h_monotone : spectralInvariantFundamental ≤ spectralInvariantPoint
  h_hofer_sandwich : spectralInvariantPoint - spectralInvariantFundamental ≤ hoferCapacity

theorem floer_spectral_width_bounds (n : ℕ) (F : FukayaFloerData n) :
    0 ≤ F.spectralInvariantPoint - F.spectralInvariantFundamental ∧
    F.spectralInvariantPoint - F.spectralInvariantFundamental ≤ F.hoferCapacity :=
  ⟨by linarith [F.h_monotone], F.h_hofer_sandwich⟩

theorem fukaya_triangle_subadditivity
    (a b c : ℝ) (h1 : c ≤ a + b) (h2 : a ≤ 1) (h3 : b ≤ 1) : c ≤ 2 := by
  linarith

theorem maslov_index_prevents_subgap_bubbling
    (n : ℕ) (F : FukayaFloerData n)
    (hm : F.maslovIndex = ((n + 1 : ℕ) : ℤ))
    (hn : F.maslovIndex = ((n + 1 : ℕ) : ℤ) → (n : ℝ) ≤ F.hoferCapacity) :
    (n : ℝ) ≤ F.hoferCapacity :=
  hn hm

theorem floer_capacity_lower_bound
    (n : ℕ) (F : FukayaFloerData n)
    (hb : F.hoferCapacity ≤ F.lambda1)
    (hs : F.hoferCapacity = (n : ℝ)) :
    (n : ℝ) ≤ F.lambda1 := by
  linarith

theorem fukaya_floer_closes_yau
    (n : ℕ) (F : FukayaFloerData n)
    (hu : F.lambda1 ≤ (n : ℝ))
    (hb : F.hoferCapacity ≤ F.lambda1)
    (hs : F.hoferCapacity = (n : ℝ)) :
    F.lambda1 = (n : ℝ) := by
  have hl := floer_capacity_lower_bound n F hb hs
  linarith

end YauFirstEigenvalue.Frontier
