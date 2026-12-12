import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace YauBenchIsoNormA

/-- Odd g (m₁ = m₂ = m, n = g m): minimality forces X = cot(gθ) = 0, so |A|² = (g-1) n. -/
theorem normA_sq_odd (g m : ℝ) :
    m * (g ^ 2 * (1 + (0 : ℝ) ^ 2) - g) = (g - 1) * (g * m) := by
  ring

/-- Even g = 2h (n = h (m₁ + m₂)): minimality forces m₁ X² = m₂, so |A|² = (g-1) n. -/
theorem normA_sq_even (h m₁ m₂ X : ℝ) (hX : X ≠ 0) (hm : m₁ * X ^ 2 = m₂) :
    m₁ * (h ^ 2 * (1 + X ^ 2) - h) + m₂ * (h ^ 2 * (1 + 1 / X ^ 2) - h) =
      (2 * h - 1) * (h * (m₁ + m₂)) := by
  have hX2 : X ^ 2 ≠ 0 := pow_ne_zero 2 hX
  rw [← hm]
  field_simp
  ring

/-- Special case g = 1 (n = m): |A|² = 0. -/
theorem normA_sq_g1 (m : ℝ) :
    m * ((1 : ℝ) ^ 2 * (1 + (0 : ℝ) ^ 2) - 1) = 0 := by
  ring

/-- Special case g = 2 (h = 1, n = m₁ + m₂): |A|² = n. -/
theorem normA_sq_g2 (m₁ m₂ X : ℝ) (hX : X ≠ 0) (hm : m₁ * X ^ 2 = m₂) :
    m₁ * X ^ 2 + m₂ * (1 / X ^ 2) = m₁ + m₂ := by
  have h := normA_sq_even 1 m₁ m₂ X hX hm
  calc m₁ * X ^ 2 + m₂ * (1 / X ^ 2)
      = m₁ * ((1 : ℝ) ^ 2 * (1 + X ^ 2) - 1) + m₂ * ((1 : ℝ) ^ 2 * (1 + 1 / X ^ 2) - 1) := by ring
    _ = (2 * (1 : ℝ) - 1) * (1 * (m₁ + m₂)) := h
    _ = m₁ + m₂ := by ring

/-- Even g = 2h: zero mean curvature (m₁ X - m₂ / X = 0) implies the balance condition
m₁ X² = m₂, and hence |A|² = (g - 1) n. -/
theorem normA_sq_even_of_mean_curvature_zero (h m₁ m₂ X : ℝ) (hX : X ≠ 0)
    (hH : m₁ * X - m₂ / X = 0) :
    m₁ * (h ^ 2 * (1 + X ^ 2) - h) + m₂ * (h ^ 2 * (1 + 1 / X ^ 2) - h) =
      (2 * h - 1) * (h * (m₁ + m₂)) := by
  have h1 : m₁ * X = m₂ / X := sub_eq_zero.mp hH
  have hm : m₁ * X ^ 2 = m₂ := by
    calc m₁ * X ^ 2
        = (m₁ * X) * X := by ring
      _ = (m₂ / X) * X := by rw [h1]
      _ = m₂ := div_mul_cancel₀ m₂ hX
  exact normA_sq_even h m₁ m₂ X hX hm

/-- Even g = 2h: exact deviation of |A|² from (g - 1) n for any X ≠ 0 in terms of
the mean curvature factor (m₁ X - m₂ / X). -/
theorem normA_sq_even_deviation (h m₁ m₂ X : ℝ) (hX : X ≠ 0) :
    m₁ * (h ^ 2 * (1 + X ^ 2) - h) + m₂ * (h ^ 2 * (1 + 1 / X ^ 2) - h) =
      (2 * h - 1) * (h * (m₁ + m₂)) + h ^ 2 * (m₁ * X - m₂ / X) * (X - 1 / X) := by
  have hX2 : X ^ 2 ≠ 0 := pow_ne_zero 2 hX
  field_simp
  ring

end YauBenchIsoNormA