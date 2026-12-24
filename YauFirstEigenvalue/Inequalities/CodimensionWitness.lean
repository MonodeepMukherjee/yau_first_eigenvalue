module

public import Mathlib.Tactic

/-!
# Codimension one is needed in Yau's conjecture

Take the twelve integer points `ξ` with `|ξ|² = 25` and the map of the torus into `S²³ ⊂ ℂ¹²`,
`p ↦ (exp(i ⟨ξ, p⟩) / √12)`. The second moment of the `ξ` is `25/2` times the identity, so the
induced metric is `25/2` times the flat one. The mode `exp(i ⟨k, p⟩)` then has eigenvalue
`|k|² / (25/2)`. The coordinates (`k = ξ`) have eigenvalue `2 = n`, so the torus is minimal by
Takahashi's theorem, while `k = (1, 0)` has eigenvalue `2/25 < 2`. The `ξ` generate `ℤ²`, so the
map is an embedding of `ℝ² / 2πℤ²`.

The arithmetic is checked here. Takahashi's theorem and the torus spectrum are classical and are
not formalized.
-/

@[expose] public section

namespace YauFirstEigenvalue.CodimensionWitness

/-- The twelve integer points on the circle of radius `5`. -/
def points : List (ℤ × ℤ) :=
  [(5, 0), (-5, 0), (0, 5), (0, -5), (3, 4), (3, -4), (-3, 4), (-3, -4),
    (4, 3), (4, -3), (-4, 3), (-4, -3)]

/-- All frequencies have the same length, so all coordinates have the same eigenvalue. -/
theorem norm_points : ∀ ξ ∈ points, ξ.1 ^ 2 + ξ.2 ^ 2 = 25 := by decide

/-- Isotropy: the induced metric is `(25/2) (ds² + dt²)`. -/
theorem second_moment :
    2 * (points.map fun ξ => ξ.1 * ξ.1).sum = 25 * 12 ∧
      2 * (points.map fun ξ => ξ.2 * ξ.2).sum = 25 * 12 ∧
      (points.map fun ξ => ξ.1 * ξ.2).sum = 0 := by decide

/-- The frequencies generate the whole lattice, hence the map separates points of the torus:
if every `⟨ξ, (s, t)⟩` is an integer multiple of `T`, so are `s` and `t`. -/
theorem separates (T s t : ℝ)
    (h : ∀ ξ ∈ points, ∃ m : ℤ, (ξ.1 : ℝ) * s + (ξ.2 : ℝ) * t = m * T) :
    (∃ a : ℤ, s = a * T) ∧ ∃ b : ℤ, t = b * T := by
  obtain ⟨a, ha⟩ := h (5, 0) (by decide)
  obtain ⟨b, hb⟩ := h (4, 3) (by decide)
  obtain ⟨c, hc⟩ := h (3, 4) (by decide)
  obtain ⟨d, hd⟩ := h (0, 5) (by decide)
  push_cast at ha hb hc hd
  refine ⟨⟨3 * a - 8 * b + 6 * c, ?_⟩, ⟨3 * d - 8 * c + 6 * b, ?_⟩⟩
  · push_cast
    linear_combination 3 * ha - 8 * hb + 6 * hc
  · push_cast
    linear_combination 3 * hd - 8 * hc + 6 * hb

/-- The coordinates have eigenvalue `n = 2`, and the mode `(1, 0)` lies strictly below it. -/
theorem first_mode_below_dim :
    (∀ ξ ∈ points, ((ξ.1 : ℚ) ^ 2 + (ξ.2 : ℚ) ^ 2) / (25 / 2) = 2) ∧
      ((1 : ℚ) ^ 2 + 0 ^ 2) / (25 / 2) < 2 := by
  refine ⟨fun ξ hξ => ?_, by norm_num⟩
  have h : ((ξ.1 : ℚ) ^ 2 + (ξ.2 : ℚ) ^ 2) = 25 := by exact_mod_cast norm_points ξ hξ
  rw [h]
  norm_num

end YauFirstEigenvalue.CodimensionWitness
