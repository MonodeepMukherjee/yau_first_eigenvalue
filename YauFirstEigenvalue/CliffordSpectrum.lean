module

public import Mathlib.Order.Bounds.Basic
public import Mathlib.Tactic

/-!
# Yau's conjecture for the Clifford hypersurfaces

For `1 ≤ k < n`, the Clifford hypersurface
`Σ = Sᵏ(r₁) × Sⁿ⁻ᵏ(r₂) ⊂ Sⁿ⁺¹`, `r₁² = k / n`, `r₂² = (n - k) / n`,
is a closed embedded minimal hypersurface. The Laplace spectrum of a round sphere `Sᵐ(r)` is
`{ j (j + m - 1) / r² : j ∈ ℕ }`, and the spectrum of a Riemannian product is the set of sums,
so the eigenvalues of `Σ` are

`E(j, l) = j (j + k - 1) · n / k + l (l + n - k - 1) · n / (n - k)`.

We prove that the least nonzero value of `E` is exactly `n`: Yau's conjecture holds for every
Clifford hypersurface. The only input is the classical spectrum formula above; the minimization
over all eigenvalue pairs is done here with no further hypotheses.
-/

@[expose] public section

namespace YauFirstEigenvalue.Clifford

/-- Laplace eigenvalue of the round `Sᵐ` of squared radius `r2`, at degree `j`. -/
noncomputable def sphereEigenvalue (m j : ℕ) (r2 : ℝ) : ℝ :=
  ((j : ℝ) * ((j : ℝ) + (m : ℝ) - 1)) / r2

/-- Eigenvalue of the Clifford hypersurface `Sᵏ(√(k/n)) × Sⁿ⁻ᵏ(√((n-k)/n))` at `(j, l)`. -/
noncomputable def cliffordEigenvalue (n k j l : ℕ) : ℝ :=
  sphereEigenvalue k j ((k : ℝ) / n) + sphereEigenvalue (n - k) l (((n - k : ℕ) : ℝ) / n)

/-- Degree `j ≥ 1` on a sphere of dimension `m ≥ 1`: `j (j + m - 1) ≥ m`. -/
theorem degree_bound (m j : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j) :
    (m : ℝ) ≤ (j : ℝ) * ((j : ℝ) + (m : ℝ) - 1) := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  nlinarith

theorem degree_nonneg (m j : ℕ) : 0 ≤ (j : ℝ) * ((j : ℝ) + (m : ℝ) - 1) := by
  rcases Nat.eq_zero_or_pos j with h | h
  · simp [h]
  · have hj' : (1 : ℝ) ≤ j := by exact_mod_cast h
    have : (0 : ℝ) ≤ m := by positivity
    nlinarith

/-- Dividing by the squared radius `m / n`: a nonzero degree contributes at least `n`. -/
theorem sphere_term_ge (n m j : ℕ) (hm : 1 ≤ m) (hn : 0 < n) (hj : 1 ≤ j) :
    (n : ℝ) ≤ sphereEigenvalue m j ((m : ℝ) / n) := by
  unfold sphereEigenvalue
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_div_eq_mul_div, le_div_iff₀ hm']
  have := degree_bound m j hm hj
  nlinarith

theorem sphere_term_nonneg (n m j : ℕ) : 0 ≤ sphereEigenvalue m j ((m : ℝ) / n) := by
  unfold sphereEigenvalue
  exact div_nonneg (degree_nonneg m j) (by positivity)

/-- Every nonzero Clifford eigenvalue is at least `n`. -/
theorem clifford_eigenvalue_ge (n k j l : ℕ) (hk : 1 ≤ k) (hkn : k < n)
    (hjl : (j, l) ≠ (0, 0)) : (n : ℝ) ≤ cliffordEigenvalue n k j l := by
  have hn : 0 < n := by omega
  have hnk : 1 ≤ n - k := by omega
  unfold cliffordEigenvalue
  rcases Nat.eq_zero_or_pos j with hj | hj
  · have hl : 1 ≤ l := by
      rcases Nat.eq_zero_or_pos l with hl | hl
      · exact absurd (by rw [hj, hl]) hjl
      · exact hl
    have h1 := sphere_term_nonneg n k j
    have h2 := sphere_term_ge n (n - k) l hnk hn hl
    linarith
  · have h1 := sphere_term_ge n k j hk hn hj
    have h2 := sphere_term_nonneg n (n - k) l
    linarith

/-- The value `n` is attained at `(j, l) = (1, 0)` (the coordinate functions of `Sᵏ`). -/
theorem clifford_eigenvalue_one_zero (n k : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    cliffordEigenvalue n k 1 0 = n := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have hn' : (n : ℝ) ≠ 0 := by
    have : 0 < n := by omega
    exact_mod_cast this.ne'
  unfold cliffordEigenvalue sphereEigenvalue
  simp only [Nat.cast_one, Nat.cast_zero, zero_mul, zero_div, add_zero]
  field_simp
  ring

/-- **Yau's conjecture for Clifford hypersurfaces**: the first nonzero eigenvalue is `n`. -/
theorem yau_clifford (n k : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    IsLeast {E | ∃ j l : ℕ, (j, l) ≠ (0, 0) ∧ E = cliffordEigenvalue n k j l} (n : ℝ) := by
  refine ⟨⟨1, 0, by simp, (clifford_eigenvalue_one_zero n k hk hkn).symm⟩, ?_⟩
  rintro E ⟨j, l, hjl, rfl⟩
  exact clifford_eigenvalue_ge n k j l hk hkn hjl

end YauFirstEigenvalue.Clifford
