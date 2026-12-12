module

public import Mathlib.Tactic
public import YauFirstEigenvalue.Inequalities.SimonsIdentity
public import YauFirstEigenvalue.Inequalities.SpectralSandwich

/-!
# Isoparametric hypersurfaces in `Sⁿ⁺¹` and Yau's first eigenvalue conjecture

An isoparametric hypersurface `M ⊂ Sⁿ⁺¹` has `g` distinct constant principal curvatures,
`g ∈ {1, 2, 3, 4, 6}` (Münzner), with multiplicities `m₁, m₂` alternating around the circle of
principal angles, and `m₁ = m₂` when `g` is odd. Every such family contains exactly one minimal
hypersurface. Tang–Yan (J. Differential Geom. 2013) proved Yau's conjecture `λ₁ = n` for
the minimal one.

This module has three parts. Each docstring says what is proved and what is taken as a model.

* **(a) Dimension and `|A|²`, proved unconditionally from the model.**
  We prove `2n = g (m₁ + m₂)`. The principal curvatures are `cot(θ + jπ/g)`, `j = 0, …, g-1`.
  Their first and second power sums are written in the classical way through
  `X = cot(h θ)`, where `h = g/2` for even `g` and `h = g` for odd `g`.
  Those two cotangent sums are the model. From it we prove that the minimal one has
  `|A|² = (g-1) n` and that `g = 1, 2` give Simons' values `|A|² ∈ {0, n}`.
  For `g = 2` and `g = 4` we check the model itself by rational identities in
  `t = cot θ`. These use only the cotangent addition formula.
* **(b) Cartan–Münzner algebra, proved unconditionally.**
  The real-number algebra behind `|∇F|² = g² r^{2g-2}`, `ΔF = c r^{g-2}`, `c = g²(m₂-m₁)/2`.
  It covers the restriction to the sphere, the mean curvature of the level sets
  `{F = t}`, and the minimal level `t* = (m₂-m₁)/(m₁+m₂)`. We prove `c = 0 ↔ m₁ = m₂`,
  which gives `c = 0` for odd `g`, and `t* = 0 ↔ m₁ = m₂` for even `g`. The polar-coordinate
  decompositions of `ΔF` and `|∇F|²` are taken as named hypotheses. For `g = 2` the polynomial
  `F = |x|² - |y|²` is checked outright, with hand-computed partial derivatives.
* **(c) A conditional reduction, not a proof of Tang–Yan.**
  `isoparametric_lambda1_eq_n_conditional` derives `λ₁ = n` from scalar integral hypotheses:
  a coordinate eigenfunction `Δx + n x = 0`, Green's symmetry, the Bochner and Gauss
  identities, and the Tang–Yan gradient-alignment bound. The orthogonality step is
  derived from Green's symmetry, not assumed. `alignment_bound_not_redundant` shows that
  without the alignment bound the other hypotheses allow `λ₁ < n`. So the hypotheses do not
  contain the conclusion; the alignment bound carries the deep analytic content of Tang–Yan.
-/

@[expose] public section

namespace YauFirstEigenvalue.Isoparametric

/-! ## (a) Münzner data, dimension and `|A|²` -/

/-- Münzner data of an isoparametric family in `Sⁿ⁺¹`: the number `g ∈ {1,2,3,4,6}` of distinct
principal curvatures and the multiplicities `m₁, m₂ ≥ 1`, with `m₁ = m₂` for odd `g`. -/
structure MunznerData where
  g : ℕ
  m₁ : ℕ
  m₂ : ℕ
  hg : g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 6
  hm₁ : 1 ≤ m₁
  hm₂ : 1 ≤ m₂
  hodd : g % 2 = 1 → m₁ = m₂

namespace MunznerData

variable (D : MunznerData)

/-- Dimension `n` of the isoparametric hypersurface: `n = g (m₁ + m₂) / 2`. -/
def dim : ℕ := D.g * (D.m₁ + D.m₂) / 2

/-- `g (m₁ + m₂)` is even, so the division in `dim` is exact: `2 n = g (m₁ + m₂)`. -/
theorem two_dim : 2 * D.dim = D.g * (D.m₁ + D.m₂) := by
  unfold dim
  have h : 2 ∣ D.g * (D.m₁ + D.m₂) := by
    rcases D.hg with h | h | h | h | h
    · have := D.hodd (by simp [h]); rw [this]; exact ⟨D.m₂, by rw [h]; ring⟩
    · exact ⟨D.m₁ + D.m₂, by rw [h]⟩
    · have := D.hodd (by simp [h]); rw [this]; exact ⟨3 * D.m₂, by rw [h]; ring⟩
    · exact ⟨2 * (D.m₁ + D.m₂), by rw [h]; ring⟩
    · exact ⟨3 * (D.m₁ + D.m₂), by rw [h]; ring⟩
  exact Nat.mul_div_cancel' h

/-- Real form of Münzner's dimension formula: `n = (g/2)(m₁ + m₂)`. -/
theorem dim_real : (D.dim : ℝ) = (D.g : ℝ) / 2 * ((D.m₁ : ℝ) + D.m₂) := by
  have h := congrArg (fun k : ℕ => (k : ℝ)) D.two_dim
  push_cast at h
  linarith

theorem g_pos : 0 < D.g := by rcases D.hg with h | h | h | h | h <;> omega

theorem dim_pos : 0 < D.dim := by
  have h2 := D.two_dim
  have hp : 0 < D.g * (D.m₁ + D.m₂) := Nat.mul_pos D.g_pos (by have := D.hm₁; omega)
  rcases Nat.eq_zero_or_pos D.dim with h | h
  · rw [h] at h2; linarith
  · exact h

/-- For odd `g` (so `m₁ = m₂ = m`) the dimension is `n = g m`. -/
theorem dim_odd (h : D.g % 2 = 1) : D.dim = D.g * D.m₁ := by
  have h2 := D.two_dim; rw [← D.hodd h] at h2; linarith

/-- First power sum `Σ κⱼ mⱼ` (the unnormalized mean curvature), with `X = cot(h θ)`.
For odd `g`: `g` terms of multiplicity `m₁`, sum `m₁ · g · X`.
For even `g = 2h`: the even and odd indices give `h X` and `-h / X`. -/
noncomputable def curvSum (X : ℝ) : ℝ :=
  if D.g % 2 = 1 then (D.m₁ : ℝ) * D.g * X
  else (D.g / 2 : ℝ) * ((D.m₁ : ℝ) * X - (D.m₂ : ℝ) / X)

/-- Second power sum `|A|² = Σ mⱼ κⱼ²`. The classical identity used is
`Σᵢ cot²(θ + iπ/h) = h² (1 + cot²(hθ)) - h`. -/
noncomputable def curvSqSum (X : ℝ) : ℝ :=
  if D.g % 2 = 1 then (D.m₁ : ℝ) * ((D.g : ℝ) ^ 2 * (1 + X ^ 2) - D.g)
  else
    let h : ℝ := D.g / 2
    (D.m₁ : ℝ) * (h ^ 2 * (1 + X ^ 2) - h) + (D.m₂ : ℝ) * (h ^ 2 * (1 + 1 / X ^ 2) - h)

/-- **`|A|² = (g - 1) n` for the minimal isoparametric hypersurface.** The proof is real algebra
from the cotangent power-sum model. Minimality `curvSum X = 0` forces `X = 0` for odd `g`, and
`m₁ X² = m₂` for even `g`. -/
theorem normA_sq_of_minimal (X : ℝ) (hreg : D.g % 2 = 0 → X ≠ 0)
    (hmin : D.curvSum X = 0) :
    D.curvSqSum X = ((D.g : ℝ) - 1) * D.dim := by
  have hn := D.dim_real
  have hm₁ : (0 : ℝ) < D.m₁ := by exact_mod_cast D.hm₁
  have hm₂ : (0 : ℝ) < D.m₂ := by exact_mod_cast D.hm₂
  have hg : (0 : ℝ) < D.g := by exact_mod_cast D.g_pos
  unfold curvSum at hmin
  unfold curvSqSum
  split_ifs at hmin ⊢ with hodd
  · have hX : X = 0 := by
      rcases mul_eq_zero.mp hmin with h | h
      · rcases mul_eq_zero.mp h with h | h <;> linarith
      · exact h
    have hm : (D.m₂ : ℝ) = D.m₁ := by exact_mod_cast (D.hodd hodd).symm
    rw [hX, hn, hm]; ring
  · have hX : X ≠ 0 := hreg (by omega)
    have hrel : (D.m₁ : ℝ) * X ^ 2 = D.m₂ := by
      have h1 : (D.m₁ : ℝ) * X - D.m₂ / X = 0 := by
        rcases mul_eq_zero.mp hmin with h | h
        · linarith
        · exact h
      field_simp at h1; linarith
    simp only
    rw [hn]
    field_simp
    have : (D.m₂ : ℝ) = D.m₁ * X ^ 2 := hrel.symm
    rw [this]; ring

/-- The minimal level exists in the model: for odd `g` take `X = 0`, for even `g` take
`X = √(m₂/m₁)`. -/
theorem exists_minimal_level : ∃ X : ℝ, D.curvSum X = 0 := by
  unfold curvSum
  by_cases hodd : D.g % 2 = 1
  · exact ⟨0, by simp [hodd]⟩
  · have hm₁ : (0 : ℝ) < D.m₁ := by exact_mod_cast D.hm₁
    have hm₂ : (0 : ℝ) < D.m₂ := by exact_mod_cast D.hm₂
    refine ⟨Real.sqrt (D.m₂ / D.m₁), ?_⟩
    have hs : Real.sqrt (D.m₂ / D.m₁) ^ 2 = D.m₂ / D.m₁ := Real.sq_sqrt (by positivity)
    have hpos : 0 < Real.sqrt (D.m₂ / D.m₁) := Real.sqrt_pos.mpr (by positivity)
    simp only [hodd, ite_false]
    have : (D.m₁ : ℝ) * Real.sqrt (D.m₂ / D.m₁) - D.m₂ / Real.sqrt (D.m₂ / D.m₁) = 0 := by
      field_simp
      rw [hs]; field_simp; ring
    rw [this, mul_zero]

/-- `g = 1` recovers the totally geodesic equator: `|A|² = 0`. -/
theorem normA_sq_g1 (hg : D.g = 1) (X : ℝ) (hreg : D.g % 2 = 0 → X ≠ 0)
    (hmin : D.curvSum X = 0) : D.curvSqSum X = 0 := by
  rw [D.normA_sq_of_minimal X hreg hmin, hg]; simp

/-- `g = 2` recovers the Clifford hypersurfaces: `|A|² = n`. -/
theorem normA_sq_g2 (hg : D.g = 2) (X : ℝ) (hreg : D.g % 2 = 0 → X ≠ 0)
    (hmin : D.curvSum X = 0) :
    D.curvSqSum X = D.dim := by
  rw [D.normA_sq_of_minimal X hreg hmin, hg]; norm_num

/-- **Connection to Simons' gap.** For `g ≤ 2` the minimal isoparametric hypersurface is
parallel (`∇A = 0`), and the integrated Simons identity holds with `|∇A|² = 0`. The dichotomy
`|A|² ∈ {0, n}` from `simons_gap_dichotomy` is then recovered with no extra hypothesis. -/
theorem simons_gap_low_g (hg : D.g ≤ 2) (X : ℝ) (hreg : D.g % 2 = 0 → X ≠ 0)
    (hmin : D.curvSum X = 0) :
    D.curvSqSum X = 0 ∨ D.curvSqSum X = D.dim := by
  have hA := D.normA_sq_of_minimal X hreg hmin
  have hcases : D.g = 1 ∨ D.g = 2 := by rcases D.hg with h | h | h | h | h <;> omega
  have hn : (0 : ℝ) ≤ D.dim := by positivity
  apply Inequalities.simons_gap_dichotomy D.dim (D.curvSqSum X) 0
  · rw [hA]; rcases hcases with h | h <;> (rw [h]; norm_num)
  · exact le_refl 0
  · rw [hA]; rcases hcases with h | h <;> (rw [h]; norm_num)
  · rw [hA]; rcases hcases with h | h <;> (rw [h]; norm_num)

/-- For `g ≥ 3`, `|A|² = (g-1) n ≥ 2n > n`. So the minimal isoparametric hypersurfaces with
`g ≥ 3` lie outside the pinching range `|A|² ≤ n` of Simons' gap theorem. -/
theorem not_simons_pinched (hg : 3 ≤ D.g) (X : ℝ) (hreg : D.g % 2 = 0 → X ≠ 0)
    (hmin : D.curvSum X = 0) :
    (D.dim : ℝ) < D.curvSqSum X := by
  rw [D.normA_sq_of_minimal X hreg hmin]
  have hn : (0 : ℝ) < D.dim := by exact_mod_cast D.dim_pos
  have hg' : (3 : ℝ) ≤ D.g := by exact_mod_cast hg
  nlinarith

end MunznerData

/-! ### Checks of the cotangent model by the addition formula

With `t = cot θ`, the addition formula gives `cot(θ + π/2) = -1/t`,
`cot(θ + π/4) = (t-1)/(t+1)` and `cot(θ + 3π/4) = (t+1)/(1-t)`. We check that the power sums
of the actual principal curvatures equal the model's, with `X = cot(2θ) = (t²-1)/(2t)` when
`g = 4`. -/

/-- `g = 2`: curvatures `t` (multiplicity `m₁`) and `-1/t` (multiplicity `m₂`); here `X = t`. -/
theorem g2_cot_model (m₁ m₂ t : ℝ) (ht : t ≠ 0) :
    m₁ * t + m₂ * (-1 / t) = 1 * (m₁ * t - m₂ / t) ∧
    m₁ * t ^ 2 + m₂ * (-1 / t) ^ 2 =
      m₁ * (1 ^ 2 * (1 + t ^ 2) - 1) + m₂ * (1 ^ 2 * (1 + 1 / t ^ 2) - 1) := by
  constructor
  · ring
  · field_simp; ring

/-- `g = 4`: curvatures `t, -1/t` (multiplicity `m₁`) and `u, -1/u` (multiplicity `m₂`),
where `u = cot(θ + π/4) = (t-1)/(t+1)`, `-1/u = cot(θ + 3π/4)` and `X = cot 2θ = (t²-1)/(2t)`. -/
theorem g4_cot_model (m₁ m₂ t : ℝ) (ht : t ≠ 0) (ht1 : t - 1 ≠ 0) (ht2 : t + 1 ≠ 0) :
    let u := (t - 1) / (t + 1)
    let X := (t ^ 2 - 1) / (2 * t)
    m₁ * (t + -1 / t) + m₂ * (u + -1 / u) = 2 * (m₁ * X - m₂ / X) ∧
    m₁ * (t ^ 2 + (-1 / t) ^ 2) + m₂ * (u ^ 2 + (-1 / u) ^ 2) =
      m₁ * (2 ^ 2 * (1 + X ^ 2) - 2) + m₂ * (2 ^ 2 * (1 + 1 / X ^ 2) - 2) := by
  intro u X
  have hX : t ^ 2 - 1 ≠ 0 := by
    have : t ^ 2 - 1 = (t - 1) * (t + 1) := by ring
    rw [this]; exact mul_ne_zero ht1 ht2
  constructor
  · simp only [u, X]; field_simp; ring
  · simp only [u, X]; field_simp; ring

/-! ### `g = 3` and `g = 6`

With `t = cot θ` and `c = cot(π/3)` (`c² = 1/3`), the addition formula gives
`cot(θ + π/3) = (tc - 1)/(t + c)` and `cot(θ + 2π/3) = (tc + 1)/(c - t)`. The triple-angle
formula is `cot 3θ = (t³ - 3t)/(3t² - 1)`. For `g = 6` the second family of curvatures is
`cot(θ + π/6 + kπ/3)`, the `g = 3` family at `w = cot(θ + π/6) = (td - 1)/(t + d)`, `d = cot(π/6)`,
`d² = 3`. `triple_shift` shows `cot 3(θ + π/6) = -1/cot 3θ`. -/

/-- The two shifted cotangents: sum `8t/(1 - 3t²)`, product `(t² - 3)/(1 - 3t²)`. -/
theorem g3_pair (t c : ℝ) (hc : c ^ 2 = 1 / 3) (h1 : t + c ≠ 0) (h2 : c - t ≠ 0) :
    (t * c - 1) / (t + c) + (t * c + 1) / (c - t) = 8 * t / (1 - 3 * t ^ 2) ∧
    (t * c - 1) / (t + c) * ((t * c + 1) / (c - t)) = (t ^ 2 - 3) / (1 - 3 * t ^ 2) := by
  have hct : c ^ 2 - t ^ 2 ≠ 0 := by
    have : c ^ 2 - t ^ 2 = (c - t) * (t + c) := by ring
    rw [this]; exact mul_ne_zero h2 h1
  have h3 : 1 - 3 * t ^ 2 ≠ 0 := by
    intro h; apply hct; linear_combination (1 / 3 : ℝ) * h + hc
  have hct' : (1 / 3 : ℝ) - t ^ 2 ≠ 0 := by rw [← hc]; exact hct
  have hs : (t * c - 1) / (t + c) + (t * c + 1) / (c - t) =
      2 * t * (c ^ 2 + 1) / (c ^ 2 - t ^ 2) := by
    field_simp; ring
  have hp : (t * c - 1) / (t + c) * ((t * c + 1) / (c - t)) =
      (t ^ 2 * c ^ 2 - 1) / (c ^ 2 - t ^ 2) := by
    field_simp; ring
  rw [hs, hp, hc]
  constructor
  · rw [div_eq_div_iff hct' h3]; ring
  · rw [div_eq_div_iff hct' h3]; ring

/-- **`g = 3` cotangent model, checked.** The curvatures `cot(θ + kπ/3)`, `k = 0, 1, 2`, each of
multiplicity `m`, have power sums `m · 3X` and `m (9(1 + X²) - 3)` with `X = cot 3θ`. These are
`curvSum` and `curvSqSum` for `g = 3`. -/
theorem g3_cot_model (m t c : ℝ) (hc : c ^ 2 = 1 / 3) (h1 : t + c ≠ 0) (h2 : c - t ≠ 0)
    (h3 : 3 * t ^ 2 - 1 ≠ 0) :
    m * (t + (t * c - 1) / (t + c) + (t * c + 1) / (c - t)) =
      m * 3 * ((t ^ 3 - 3 * t) / (3 * t ^ 2 - 1)) ∧
    m * (t ^ 2 + ((t * c - 1) / (t + c)) ^ 2 + ((t * c + 1) / (c - t)) ^ 2) =
      m * ((3 : ℝ) ^ 2 * (1 + ((t ^ 3 - 3 * t) / (3 * t ^ 2 - 1)) ^ 2) - 3) := by
  obtain ⟨hs, hp⟩ := g3_pair t c hc h1 h2
  have h3' : 1 - 3 * t ^ 2 ≠ 0 := by intro h; apply h3; linear_combination -h
  set u := (t * c - 1) / (t + c)
  set v := (t * c + 1) / (c - t)
  rw [show 3 * t ^ 2 - 1 = -(1 - 3 * t ^ 2) by ring]
  set s := 1 - 3 * t ^ 2 with hs_def
  constructor
  · rw [show t + u + v = t + (u + v) by ring, hs]
    field_simp
    rw [hs_def]
    ring
  · rw [show t ^ 2 + u ^ 2 + v ^ 2 = t ^ 2 + ((u + v) ^ 2 - 2 * (u * v)) by ring, hs, hp]
    field_simp
    rw [hs_def]
    ring

/-- **`cot 3(θ + π/6) = -1 / cot 3θ`**, as a rational identity in `t = cot θ` and `d = cot(π/6)`,
`d² = 3`. The cleared numerator is `d (1 + t²)³ (d² - 3)`. -/
theorem triple_shift (t d : ℝ) (hd : d ^ 2 = 3) (hb : t + d ≠ 0)
    (hab : 3 * (t * d - 1) ^ 2 - (t + d) ^ 2 ≠ 0) (hX : t ^ 3 - 3 * t ≠ 0)
    (_h31 : 3 * t ^ 2 - 1 ≠ 0) :
    (((t * d - 1) / (t + d)) ^ 3 - 3 * ((t * d - 1) / (t + d))) /
        (3 * ((t * d - 1) / (t + d)) ^ 2 - 1) =
      -1 / ((t ^ 3 - 3 * t) / (3 * t ^ 2 - 1)) := by
  have hpoly : ((t * d - 1) ^ 3 - 3 * (t * d - 1) * (t + d) ^ 2) * (t ^ 3 - 3 * t)
      + (3 * (t * d - 1) ^ 2 - (t + d) ^ 2) * (t + d) * (3 * t ^ 2 - 1) = 0 := by
    linear_combination (d * (1 + t ^ 2) ^ 3) * hd
  set a := t * d - 1 with ha
  set b := t + d with hb_def
  have e1 : (a / b) ^ 3 - 3 * (a / b) = (a ^ 3 - 3 * a * b ^ 2) / b ^ 3 := by
    rw [eq_div_iff (pow_ne_zero 3 hb)]
    field_simp
  have e2 : 3 * (a / b) ^ 2 - 1 = (3 * a ^ 2 - b ^ 2) / b ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hb)]
    field_simp
  rw [e1, e2]
  set A := a ^ 3 - 3 * a * b ^ 2
  set B := 3 * a ^ 2 - b ^ 2
  set T := t ^ 3 - 3 * t
  set S := 3 * t ^ 2 - 1
  have L : A / b ^ 3 / (B / b ^ 2) = A / (b * B) := by
    rw [div_div_div_eq, div_eq_div_iff (mul_ne_zero (pow_ne_zero 3 hb) hab)
      (mul_ne_zero hb hab)]
    ring
  have R : -1 / (T / S) = -S / T := by
    rw [div_div_eq_mul_div]; ring
  rw [L, R, div_eq_div_iff (mul_ne_zero hb hab) hX]
  linear_combination hpoly

/-- **`g = 6` cotangent model, checked.** Curvatures `cot(θ + kπ/3)` (multiplicity `m₁`) and
`cot(θ + π/6 + kπ/3)` (multiplicity `m₂`), `k = 0, 1, 2`. With `X = cot 3θ` and the shift
identity `hY` (proved in `triple_shift`), the power sums are `3(m₁X - m₂/X)` and
`m₁(9(1+X²) - 3) + m₂(9(1+1/X²) - 3)`: `curvSum`, `curvSqSum` for `g = 6`, `h = 3`. -/
theorem g6_cot_model (m₁ m₂ t c w : ℝ) (hc : c ^ 2 = 1 / 3)
    (h1 : t + c ≠ 0) (h2 : c - t ≠ 0) (h3 : 3 * t ^ 2 - 1 ≠ 0)
    (h1' : w + c ≠ 0) (h2' : c - w ≠ 0) (h3' : 3 * w ^ 2 - 1 ≠ 0)
    (hY : (w ^ 3 - 3 * w) / (3 * w ^ 2 - 1) = -1 / ((t ^ 3 - 3 * t) / (3 * t ^ 2 - 1))) :
    m₁ * (t + (t * c - 1) / (t + c) + (t * c + 1) / (c - t)) +
        m₂ * (w + (w * c - 1) / (w + c) + (w * c + 1) / (c - w)) =
      (6 / 2 : ℝ) * (m₁ * ((t ^ 3 - 3 * t) / (3 * t ^ 2 - 1)) -
        m₂ / ((t ^ 3 - 3 * t) / (3 * t ^ 2 - 1))) ∧
    m₁ * (t ^ 2 + ((t * c - 1) / (t + c)) ^ 2 + ((t * c + 1) / (c - t)) ^ 2) +
        m₂ * (w ^ 2 + ((w * c - 1) / (w + c)) ^ 2 + ((w * c + 1) / (c - w)) ^ 2) =
      m₁ * ((3 : ℝ) ^ 2 * (1 + ((t ^ 3 - 3 * t) / (3 * t ^ 2 - 1)) ^ 2) - 3) +
        m₂ * ((3 : ℝ) ^ 2 * (1 + 1 / ((t ^ 3 - 3 * t) / (3 * t ^ 2 - 1)) ^ 2) - 3) := by
  obtain ⟨a1, a2⟩ := g3_cot_model m₁ t c hc h1 h2 h3
  obtain ⟨b1, b2⟩ := g3_cot_model m₂ w c hc h1' h2' h3'
  rw [a1, b1, a2, b2, hY]
  constructor
  · ring
  · simp only [div_pow, neg_one_sq]

/-- `g = 6` with the shift identity discharged: `c = d/3`, `w = (td - 1)/(t + d)`, `d² = 3`. -/
theorem g6_cot_model_explicit (m₁ m₂ t d : ℝ) (hd : d ^ 2 = 3)
    (h1 : t + d / 3 ≠ 0) (h2 : d / 3 - t ≠ 0) (h3 : 3 * t ^ 2 - 1 ≠ 0) (hX : t ^ 3 - 3 * t ≠ 0)
    (hb : t + d ≠ 0) (hab : 3 * (t * d - 1) ^ 2 - (t + d) ^ 2 ≠ 0)
    (h1' : (t * d - 1) / (t + d) + d / 3 ≠ 0) (h2' : d / 3 - (t * d - 1) / (t + d) ≠ 0) :
    let c := d / 3
    let w := (t * d - 1) / (t + d)
    let X := (t ^ 3 - 3 * t) / (3 * t ^ 2 - 1)
    m₁ * (t + (t * c - 1) / (t + c) + (t * c + 1) / (c - t)) +
        m₂ * (w + (w * c - 1) / (w + c) + (w * c + 1) / (c - w)) =
      (6 / 2 : ℝ) * (m₁ * X - m₂ / X) ∧
    m₁ * (t ^ 2 + ((t * c - 1) / (t + c)) ^ 2 + ((t * c + 1) / (c - t)) ^ 2) +
        m₂ * (w ^ 2 + ((w * c - 1) / (w + c)) ^ 2 + ((w * c + 1) / (c - w)) ^ 2) =
      m₁ * ((3 : ℝ) ^ 2 * (1 + X ^ 2) - 3) + m₂ * ((3 : ℝ) ^ 2 * (1 + 1 / X ^ 2) - 3) := by
  intro c w X
  have hc : c ^ 2 = 1 / 3 := by simp only [c]; rw [div_pow, hd]; norm_num
  have h3' : 3 * w ^ 2 - 1 ≠ 0 := by
    simp only [w]
    rw [show 3 * ((t * d - 1) / (t + d)) ^ 2 - 1 =
        (3 * (t * d - 1) ^ 2 - (t + d) ^ 2) / (t + d) ^ 2 by field_simp]
    exact div_ne_zero hab (pow_ne_zero _ hb)
  exact g6_cot_model m₁ m₂ t c w hc h1 h2 h3 h1' h2' h3' (triple_shift t d hd hb hab hX h3)

/-! ## (b) Cartan–Münzner algebra -/

/-- The Cartan–Münzner constant `c = g² (m₂ - m₁) / 2` in `ΔF = c r^{g-2}`. -/
noncomputable def cmConst (g m₁ m₂ : ℝ) : ℝ := g ^ 2 * (m₂ - m₁) / 2

/-- Homogeneity: if `∇F` is homogeneous of degree `g-1` and `|∇F|² = g²` on the unit sphere,
then `|∇F|²(r x) = g² r^{2g-2}`. -/
theorem cm_grad_homogeneous (g : ℕ) (hg : 1 ≤ g) (r G1 : ℝ) (hG1 : G1 = (g : ℝ) ^ 2) :
    (r ^ (g - 1)) ^ 2 * G1 = (g : ℝ) ^ 2 * r ^ (2 * g - 2) := by
  rw [hG1, ← pow_mul]
  have : (g - 1) * 2 = 2 * g - 2 := by omega
  rw [this]; ring

/-- Homogeneity: if `ΔF` is homogeneous of degree `g-2` and equals `c` on the unit sphere, then
`ΔF(r x) = c r^{g-2}`. -/
theorem cm_lap_homogeneous (g : ℕ) (r c L1 : ℝ) (hL1 : L1 = c) :
    r ^ (g - 2) * L1 = c * r ^ (g - 2) := by rw [hL1]; ring

/-- **Restriction of the Cartan–Münzner equations to `Sⁿ⁺¹`.** Let `f = F|_S` and `N = n + 2`.
For `F` homogeneous of degree `g`, polar coordinates give, at radius `1`:
`ΔF = Δ_S f + g (g + n) f` and `|∇F|² = |∇_S f|² + g² f²`. These two are hypotheses.
Then `|∇_S f|² = g² (1 - f²)` and `Δ_S f = c - g (g + n) f`. -/
theorem cm_sphere_restriction (g n f c lapR gradR lapS gradS : ℝ)
    (h_polar_lap : lapR = lapS + g * (g + n) * f)
    (h_polar_grad : gradR = gradS + g ^ 2 * f ^ 2)
    (h_cm_grad : gradR = g ^ 2) (h_cm_lap : lapR = c) :
    gradS = g ^ 2 * (1 - f ^ 2) ∧ lapS = c - g * (g + n) * f := by
  constructor <;> nlinarith

/-- **Mean curvature of the level sets `{f = t}`.** The level-set mean curvature is
`H = (Δ_S f - Hess f(∇f, ∇f)/|∇f|²) / |∇f|`, and `Hess f(∇f, ∇f) = ½ ⟨∇|∇f|², ∇f⟩ = -g² t |∇f|²`.
With the restricted Cartan–Münzner equations this gives
`H = (c - g n t) / |∇f|`. -/
theorem cm_level_mean_curvature (g n t c lapS gradS hessGrad : ℝ)
    (hg : 0 < g) (ht : t ^ 2 < 1)
    (h_grad : gradS = g ^ 2 * (1 - t ^ 2))
    (h_lap : lapS = c - g * (g + n) * t)
    (h_hess : hessGrad = -(g ^ 2 * t * gradS)) :
    (lapS - hessGrad / gradS) / Real.sqrt gradS = (c - g * n * t) / Real.sqrt gradS := by
  have hpos : 0 < gradS := by rw [h_grad]; exact mul_pos (by positivity) (by linarith)
  congr 1
  rw [h_hess, h_lap, h_grad]
  field_simp
  ring

/-- **Minimal level set.** In the model, the level `{f = t}` is minimal (`H = 0`) iff
`t = c / (g n)`. -/
theorem cm_minimal_level_iff (g n t c gradS : ℝ) (hg : 0 < g) (hn : 0 < n) (hgrad : 0 < gradS) :
    (c - g * n * t) / Real.sqrt gradS = 0 ↔ t = c / (g * n) := by
  have hs : 0 < Real.sqrt gradS := Real.sqrt_pos.mpr hgrad
  rw [div_eq_zero_iff, eq_div_iff (by positivity)]
  constructor
  · rintro (h | h)
    · linarith
    · linarith
  · intro h; left; linarith

namespace MunznerData

variable (D : MunznerData)

/-- The Cartan–Münzner constant of `D`. -/
noncomputable def c : ℝ := cmConst D.g D.m₁ D.m₂

/-- **`c = 0 ↔ m₁ = m₂`.** -/
theorem c_eq_zero_iff : D.c = 0 ↔ D.m₁ = D.m₂ := by
  have hg : (0 : ℝ) < D.g := by exact_mod_cast D.g_pos
  unfold c cmConst
  constructor
  · intro h
    have : ((D.m₂ : ℝ) - D.m₁) = 0 := by
      have hg2 : (D.g : ℝ) ^ 2 ≠ 0 := by positivity
      have h' : (D.g : ℝ) ^ 2 * ((D.m₂ : ℝ) - D.m₁) = 0 := by linarith
      rcases mul_eq_zero.mp h' with h | h
      · exact absurd h hg2
      · linarith
    exact_mod_cast (by linarith : (D.m₁ : ℝ) = D.m₂)
  · intro h; rw [h]; ring

/-- **Odd `g`:** Münzner's `m₁ = m₂` gives `c = 0`, so `F` is harmonic and the minimal level is
`f = 0`. -/
theorem c_eq_zero_of_odd (h : D.g % 2 = 1) : D.c = 0 := D.c_eq_zero_iff.mpr (D.hodd h)

/-- The minimal level `t* = c / (g n)` equals `(m₂ - m₁)/(m₁ + m₂)`. -/
theorem minimal_level_eq :
    D.c / (D.g * D.dim) = ((D.m₂ : ℝ) - D.m₁) / ((D.m₁ : ℝ) + D.m₂) := by
  have hg : (0 : ℝ) < D.g := by exact_mod_cast D.g_pos
  have hm : (0 : ℝ) < (D.m₁ : ℝ) + D.m₂ := by
    have : (1 : ℝ) ≤ D.m₁ := by exact_mod_cast D.hm₁
    positivity
  unfold c cmConst
  rw [D.dim_real]
  field_simp

/-- The minimal level lies strictly inside `(-1, 1)`, so it is a regular level, not a focal
submanifold. -/
theorem minimal_level_regular : (D.c / (D.g * D.dim)) ^ 2 < 1 := by
  rw [D.minimal_level_eq]
  have h1 : (1 : ℝ) ≤ D.m₁ := by exact_mod_cast D.hm₁
  have h2 : (1 : ℝ) ≤ D.m₂ := by exact_mod_cast D.hm₂
  rw [div_pow, div_lt_one (by positivity)]
  nlinarith

/-- **Even `g`:** the minimal hypersurface is the middle level `f = 0` iff `m₁ = m₂`. Otherwise
it is the level `t* = (m₂ - m₁)/(m₁ + m₂)`. -/
theorem minimal_level_zero_iff : D.c / (D.g * D.dim) = 0 ↔ D.m₁ = D.m₂ := by
  have hg : (0 : ℝ) < D.g := by exact_mod_cast D.g_pos
  have hn : (0 : ℝ) < D.dim := by exact_mod_cast D.dim_pos
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact D.c_eq_zero_iff.mp h
    · nlinarith
  · intro h; left; exact D.c_eq_zero_iff.mpr h

/-- **The minimal level set.** Combining `cm_sphere_restriction`, `cm_level_mean_curvature` and
`cm_minimal_level_iff`: the level `{f = t}` of the Cartan–Münzner polynomial of `D` is minimal iff
`t = (m₂ - m₁)/(m₁ + m₂)`. The polar-coordinate identities are hypotheses. -/
theorem minimal_level_set (t lapR gradR lapS gradS hessGrad : ℝ) (ht : t ^ 2 < 1)
    (h_polar_lap : lapR = lapS + D.g * (D.g + D.dim) * t)
    (h_polar_grad : gradR = gradS + (D.g : ℝ) ^ 2 * t ^ 2)
    (h_cm_grad : gradR = (D.g : ℝ) ^ 2) (h_cm_lap : lapR = D.c)
    (h_hess : hessGrad = -((D.g : ℝ) ^ 2 * t * gradS)) :
    (lapS - hessGrad / gradS) / Real.sqrt gradS = 0 ↔
      t = ((D.m₂ : ℝ) - D.m₁) / ((D.m₁ : ℝ) + D.m₂) := by
  have hg : (0 : ℝ) < D.g := by exact_mod_cast D.g_pos
  have hn : (0 : ℝ) < D.dim := by exact_mod_cast D.dim_pos
  obtain ⟨hgS, hlS⟩ :=
    cm_sphere_restriction D.g D.dim t D.c lapR gradR lapS gradS
      h_polar_lap h_polar_grad h_cm_grad h_cm_lap
  have hgpos : 0 < gradS := by rw [hgS]; exact mul_pos (by positivity) (by linarith)
  rw [cm_level_mean_curvature D.g D.dim t D.c lapS gradS hessGrad hg ht hgS hlS h_hess,
    cm_minimal_level_iff D.g D.dim t D.c gradS hg hn hgpos, D.minimal_level_eq]

end MunznerData

/-- **`g = 2` Cartan–Münzner polynomial, checked outright.** Take `F(x, y) = |x|² - |y|²` on
`ℝ^{a} × ℝ^{b}`. The partial derivatives are computed by hand: `∂F/∂xᵢ = 2xᵢ`,
`∂F/∂yⱼ = -2yⱼ`, `∂²F/∂xᵢ² = 2`, `∂²F/∂yⱼ² = -2`. Then `|∇F|² = 4 r²` and `ΔF = 2(a - b)`.
With `a = m₂ + 1` and `b = m₁ + 1` this is `ΔF = g²(m₂ - m₁)/2` for `g = 2`, and
`a + b = n + 2`. -/
theorem cm_g2_explicit (a b : ℕ) (x : Fin a → ℝ) (y : Fin b → ℝ) :
    (∑ i, (2 * x i) ^ 2) + (∑ j, (-2 * y j) ^ 2) =
        (2 : ℝ) ^ 2 * ((∑ i, x i ^ 2) + ∑ j, y j ^ 2) ∧
      (∑ _i : Fin a, (2 : ℝ)) + (∑ _j : Fin b, (-2 : ℝ)) = 2 * ((a : ℝ) - b) := by
  constructor
  · rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> (apply Finset.sum_congr rfl; intro _ _; ring)
  · simp; ring

theorem cm_g2_const (m₁ m₂ : ℕ) :
    2 * (((m₂ + 1 : ℕ) : ℝ) - ((m₁ + 1 : ℕ) : ℝ)) = cmConst 2 m₁ m₂ := by
  unfold cmConst; push_cast; ring

/-- **`g = 1` (totally geodesic equator).** `F = ⟨a, x⟩` with `|a| = 1` has `|∇F|² = |a|² = 1`
and `ΔF = 0 = cmConst 1 m m`. -/
theorem cm_g1 (m : ℝ) (normA_sq : ℝ) (h : normA_sq = 1) :
    normA_sq = (1 : ℝ) ^ 2 ∧ cmConst 1 m m = 0 := by
  unfold cmConst; constructor <;> simp [h]

/-! ## (c) Conditional reduction: `λ₁ = n` from Tang–Yan-type hypotheses -/

/-- Scalar integral data on a closed minimal hypersurface `Σⁿ ⊂ Sⁿ⁺¹`.
* `u` is an eigenfunction for the candidate first eigenvalue `lam`: `Δu + lam u = 0`.
* `x` is a coordinate function: `Δx + n x = 0`.

Fields: `uSq = ∫u²`, `gradSq = ∫|∇u|²`, `hessSq = ∫|∇²u|²`, `ricInt = ∫Ric(∇u, ∇u)`,
`alignQ = ∫|A(∇u)|²`, `ux = ∫u x`, `lapUx = ∫(Δu) x`, `uLapX = ∫u (Δx)`, `xSq = ∫x²`,
`xGradSq = ∫|∇x|²`. -/
structure SpectralData where
  lam : ℝ
  uSq : ℝ
  gradSq : ℝ
  hessSq : ℝ
  ricInt : ℝ
  alignQ : ℝ
  ux : ℝ
  lapUx : ℝ
  uLapX : ℝ
  xSq : ℝ
  xGradSq : ℝ

/-- The standard identities. None of them involves the Tang–Yan estimate. -/
structure StandardHypotheses (n : ℕ) (S : SpectralData) : Prop where
  /-- `n ≥ 2`. -/
  hn : 2 ≤ n
  /-- The first eigenvalue is positive and `u ≢ 0`. -/
  lam_pos : 0 < S.lam
  u_pos : 0 < S.uSq
  /-- `∫|∇u|² = lam ∫u²` (integration by parts for `Δu = -lam u`). -/
  eig_u : S.gradSq = S.lam * S.uSq
  /-- `∫(Δu) x = -lam ∫u x`. -/
  lap_u : S.lapUx = -S.lam * S.ux
  /-- `∫u (Δx) = -n ∫u x` (the coordinate eigenfunction `Δx + n x = 0`). -/
  lap_x : S.uLapX = -(n : ℝ) * S.ux
  /-- Green's symmetry `∫(Δu) x = ∫u (Δx)`. -/
  green : S.lapUx = S.uLapX
  /-- The coordinate function is nonzero, and `∫|∇x|² = n ∫x²`. -/
  x_pos : 0 < S.xSq
  x_eig : S.xGradSq = (n : ℝ) * S.xSq
  /-- `lam` is the minimum of the Rayleigh quotient over functions with mean zero. `x` has mean
  zero on a minimal `Σ`. -/
  rayleigh_min : S.lam * S.xSq ≤ S.xGradSq
  /-- Integrated Bochner: `∫|∇²u|² + ∫Ric(∇u, ∇u) = ∫(Δu)² = lam² ∫u²`. -/
  bochner : S.hessSq + S.ricInt = S.lam ^ 2 * S.uSq
  /-- Gauss equation for minimal `Σ ⊂ Sⁿ⁺¹`: `Ric(v, v) = (n-1)|v|² - |A v|²`, integrated. -/
  gauss : S.ricInt = ((n : ℝ) - 1) * S.gradSq - S.alignQ

/-- **Tang–Yan gradient-alignment bound (hypothesis).** For an eigenfunction orthogonal to the
coordinate functions, the curvature term `∫|A(∇u)|²` is controlled by the trace-free Hessian:
`∫|A∇u|² ≤ ∫|∇²u|² - (1/n) ∫(Δu)²`. For isoparametric `Σ` this is where Tang–Yan use the
foliation by focal submanifolds. It is assumed here, not proved. -/
structure TangYanAlignment (n : ℕ) (S : SpectralData) : Prop where
  alignment : S.ux = 0 → S.alignQ ≤ S.hessSq - S.lam ^ 2 * S.uSq / n

/-- Tang–Yan orthogonality, **derived** from the standard identities: an eigenfunction with
`lam ≠ n` is `L²`-orthogonal to every coordinate function. -/
theorem tangYan_orthogonality (n : ℕ) (S : SpectralData) (H : StandardHypotheses n S)
    (hne : S.lam ≠ n) : S.ux = 0 := by
  have h : (S.lam - n) * S.ux = 0 := by
    have := H.green; rw [H.lap_u, H.lap_x] at this; linarith
  rcases mul_eq_zero.mp h with h | h
  · exact absurd (by linarith) hne
  · exact h

/-- Coordinate upper bound `lam ≤ n`, from the coordinate eigenfunction `Δx + n x = 0`. -/
theorem coordinate_upper (n : ℕ) (S : SpectralData) (H : StandardHypotheses n S) :
    S.lam ≤ n := by
  have h := H.rayleigh_min; rw [H.x_eig] at h
  by_contra hlt; push Not at hlt
  have : 0 < (S.lam - n) * S.xSq := mul_pos (by linarith) H.x_pos
  nlinarith

/-- **Conditional reduction (not a proof of Tang–Yan).** Assume the standard identities
(`StandardHypotheses`) and the Tang–Yan gradient-alignment bound (`TangYanAlignment`). Then
`λ₁ ≥ n`, and so `λ₁ = n`.

Proof outline: if `lam ≠ n`, Green's symmetry makes `u` orthogonal to the coordinate
eigenfunction. The alignment bound with Bochner and Gauss then gives
`(1 - 1/n) lam² ∫u² ≥ (n-1) lam ∫u²`, which is `lam ≥ n`. The coordinate function gives
`lam ≤ n`.

The deep input is `TangYanAlignment`. `alignment_bound_not_redundant` shows the conclusion
fails without it. -/
theorem isoparametric_lambda1_eq_n_conditional (n : ℕ) (S : SpectralData)
    (H : StandardHypotheses n S) (TY : TangYanAlignment n S) : S.lam = n := by
  have hup := coordinate_upper n S H
  by_cases hne : S.lam = n
  · exact hne
  exfalso
  have hux := tangYan_orthogonality n S H hne
  have hal := TY.alignment hux
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast H.hn
  have hlt : S.lam < n := lt_of_le_of_ne hup hne
  have hb := H.bochner
  rw [H.gauss, H.eig_u] at hb
  have hnpos : (0 : ℝ) < n := by linarith
  -- From `hal` and `hb`: lam² U (1 - 1/n) ≥ (n - 1) lam U.
  have key : ((n : ℝ) - 1) * S.lam * S.uSq * (S.lam - n) ≥ 0 := by
    have h1 : S.lam ^ 2 * S.uSq / n ≤ S.hessSq - S.alignQ := by linarith
    have h2 : S.hessSq - S.alignQ = S.lam ^ 2 * S.uSq - ((n : ℝ) - 1) * (S.lam * S.uSq) := by
      linarith
    rw [h2, div_le_iff₀ hnpos] at h1
    nlinarith
  have hneg : ((n : ℝ) - 1) * S.lam * S.uSq * (S.lam - n) < 0 := by
    apply mul_neg_of_pos_of_neg _ (by linarith)
    have := H.lam_pos; have := H.u_pos
    have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    positivity
  linarith

/-- **The alignment hypothesis is not redundant.** There is scalar data that satisfies every
standard identity with `n = 2` and `lam = 1 < n`. So the standard hypotheses alone do not imply
`λ₁ ≥ n`, and `isoparametric_lambda1_eq_n_conditional` does not assume its conclusion. -/
theorem alignment_bound_not_redundant :
    ∃ S : SpectralData, StandardHypotheses 2 S ∧ S.lam < 2 ∧ 0 ≤ S.hessSq ∧ 0 ≤ S.alignQ ∧
      ¬ TangYanAlignment 2 S := by
  refine ⟨⟨1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 2⟩, ?_, by norm_num, le_refl _, le_refl _, ?_⟩
  · refine ⟨le_refl _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · rintro ⟨h⟩; have := h rfl; norm_num at this

/-- **Isoparametric spectral sandwich for `g ≤ 2`.** For the minimal hypersurface in the
family `D`, the Simons hypotheses of `unified_yau_spectral_sandwich` are now proved, not
assumed: `|∇A|² = 0`, `|A|² ∈ {0, n}` and `|A|² ≤ n`. The step "gap ⇒ `λ₁ ≥ n`" comes from the
conditional reduction above. -/
theorem isoparametric_spectral_sandwich_low_g (D : MunznerData) (hg : D.g ≤ 2) (X : ℝ)
    (hreg : D.g % 2 = 0 → X ≠ 0) (hmin : D.curvSum X = 0) (S : SpectralData)
    (H : StandardHypotheses D.dim S)
    (TY : TangYanAlignment D.dim S) (cheeger_h : ℝ)
    (h_choi_wang : (D.dim : ℝ) / 2 ≤ S.lam) (h_cheeger : cheeger_h ^ 2 ≤ 4 * S.lam) :
    S.lam = D.dim ∧ cheeger_h ^ 2 / 4 ≤ S.lam ∧ (D.dim : ℝ) / 2 ≤ S.lam := by
  have hA := D.simons_gap_low_g hg X hreg hmin
  have hn : (0 : ℝ) ≤ D.dim := by positivity
  have hval : 0 ≤ D.curvSqSum X ∧ D.curvSqSum X ≤ D.dim := by
    rcases hA with h | h <;> rw [h] <;> exact ⟨by linarith, by linarith⟩
  have hsimons : (0 : ℝ) + ((D.dim : ℝ) - D.curvSqSum X) * D.curvSqSum X = 0 := by
    rcases hA with h | h <;> rw [h] <;> ring
  exact Inequalities.unified_yau_spectral_sandwich D.dim H.hn S.lam cheeger_h (D.curvSqSum X) 0
    h_choi_wang h_cheeger (coordinate_upper D.dim S H) hval.1 (le_refl 0) hsimons hval.2
    (fun _ => (isoparametric_lambda1_eq_n_conditional D.dim S H TY).ge)

end YauFirstEigenvalue.Isoparametric
