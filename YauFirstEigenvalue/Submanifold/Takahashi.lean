module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Tactic

/-!
# Takahashi's theorem, converse direction: the eigenvalue is forced to be `n / r²`

Takahashi (1966): an isometric immersion `x : Mⁿ → ℝᴺ` whose coordinates satisfy
`Δ xᵢ = -λ xᵢ` with one `λ > 0` is a minimal immersion into the sphere of radius
`r = √(n/λ)`. Here we prove the *spectral* half: if the image lies in a sphere
`∑ xᵢ² = c` and the coordinates are eigenfunctions with a common eigenvalue `λ`, then
`λ c = n`. For the unit sphere `c = 1` this says `λ = n`: the coordinate eigenvalue of a
minimal hypersurface of `Sⁿ⁺¹` is exactly `n`, the value in Yau's conjecture.

The setting is algebraic. `Δ` is any `ℝ`-linear operator on functions killing constants,
and `Γ` is its carré du champ, `Δ (f g) = f Δg + g Δf + 2 Γ(f, g)` (for the Laplace–Beltrami
operator, `Γ(f, g) = ⟨∇f, ∇g⟩`). Isometry of the immersion enters only through
`∑ Γ(xᵢ, xᵢ) = n`, i.e. `∑ |∇xᵢ|² = n` pointwise.

Proof: apply `Δ` to `∑ xᵢ² = c`: `0 = ∑ (2 xᵢ Δxᵢ + 2 Γ(xᵢ, xᵢ)) = -2 λ c + 2 n`.
-/

@[expose] public section

namespace YauFirstEigenvalue.Takahashi

variable {X ι : Type*} [Fintype ι]

/-- Applying a Leibniz operator to a sum of squares. -/
theorem laplacian_sum_sq (Δ : (X → ℝ) →ₗ[ℝ] (X → ℝ)) (Γ : (X → ℝ) → (X → ℝ) → X → ℝ)
    (hleib : ∀ f g p, Δ (f * g) p = f p * Δ g p + g p * Δ f p + 2 * Γ f g p)
    (x : ι → X → ℝ) (p : X) :
    Δ (∑ i, x i * x i) p = ∑ i, (2 * x i p * Δ (x i) p + 2 * Γ (x i) (x i) p) := by
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hleib]
  ring

/-- **Takahashi, spectral half.** Coordinates in the sphere `∑ xᵢ² = c`, common eigenvalue
`λ`, and `∑ |∇xᵢ|² = n` force `λ c = n`. -/
theorem eigenvalue_mul_radius_sq (Δ : (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (Γ : (X → ℝ) → (X → ℝ) → X → ℝ)
    (hconst : ∀ c : ℝ, Δ (fun _ => c) = 0)
    (hleib : ∀ f g p, Δ (f * g) p = f p * Δ g p + g p * Δ f p + 2 * Γ f g p)
    (n : ℕ) (x : ι → X → ℝ) (lam c : ℝ)
    (heig : ∀ i p, Δ (x i) p = -lam * x i p)
    (hsphere : ∀ p, ∑ i, x i p ^ 2 = c)
    (hgrad : ∀ p, ∑ i, Γ (x i) (x i) p = n) (p : X) :
    lam * c = n := by
  have hfun : (∑ i, x i * x i) = fun _ => c := by
    funext q
    rw [Finset.sum_apply, ← hsphere q]
    exact Finset.sum_congr rfl fun i _ => by simp [sq]
  have h0 := laplacian_sum_sq Δ Γ hleib x p
  rw [hfun, hconst] at h0
  simp only [heig, Pi.zero_apply] at h0
  have hs : ∑ i, (2 * x i p * (-lam * x i p) + 2 * Γ (x i) (x i) p) =
      -2 * lam * ∑ i, x i p ^ 2 + 2 * ∑ i, Γ (x i) (x i) p := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hs, hsphere p, hgrad p] at h0
  linarith

/-- Unit sphere: the common coordinate eigenvalue is exactly `n`. -/
theorem eigenvalue_eq_dim (Δ : (X → ℝ) →ₗ[ℝ] (X → ℝ)) (Γ : (X → ℝ) → (X → ℝ) → X → ℝ)
    (hconst : ∀ c : ℝ, Δ (fun _ => c) = 0)
    (hleib : ∀ f g p, Δ (f * g) p = f p * Δ g p + g p * Δ f p + 2 * Γ f g p)
    (n : ℕ) (x : ι → X → ℝ) (lam : ℝ) (heig : ∀ i p, Δ (x i) p = -lam * x i p)
    (hsphere : ∀ p, ∑ i, x i p ^ 2 = 1) (hgrad : ∀ p, ∑ i, Γ (x i) (x i) p = n)
    [Nonempty X] : lam = n := by
  have := eigenvalue_mul_radius_sq Δ Γ hconst hleib n x lam 1 heig hsphere hgrad
    (Classical.arbitrary X)
  linarith

/-- The radius is determined: `c = n / λ` (Takahashi's `r² = n / λ`). -/
theorem radius_sq_eq (Δ : (X → ℝ) →ₗ[ℝ] (X → ℝ)) (Γ : (X → ℝ) → (X → ℝ) → X → ℝ)
    (hconst : ∀ c : ℝ, Δ (fun _ => c) = 0)
    (hleib : ∀ f g p, Δ (f * g) p = f p * Δ g p + g p * Δ f p + 2 * Γ f g p)
    (n : ℕ) (x : ι → X → ℝ) (lam c : ℝ) (hlam : lam ≠ 0)
    (heig : ∀ i p, Δ (x i) p = -lam * x i p)
    (hsphere : ∀ p, ∑ i, x i p ^ 2 = c) (hgrad : ∀ p, ∑ i, Γ (x i) (x i) p = n)
    [Nonempty X] : c = n / lam := by
  have := eigenvalue_mul_radius_sq Δ Γ hconst hleib n x lam c heig hsphere hgrad
    (Classical.arbitrary X)
  field_simp
  linarith

/-! ### Rayleigh averaging: `λ₁ ≤ n` from the coordinate test functions

With `E i = ∫ |∇xᵢ|²` and `N i = ∫ xᵢ²`, Takahashi gives `∑ E = n ∑ N` (integrate
`∑ |∇xᵢ|² = n` and `∑ xᵢ² = 1`). If each `xᵢ` is an admissible test function
(`λ₁ N i ≤ E i`, the variational characterisation, assumed as a hypothesis), averaging
forces `λ₁ ≤ n`. This is the classical upper bound in Yau's conjecture. -/

/-- **Averaging bound.** If every coordinate obeys the Rayleigh bound `λ₁ N i ≤ E i` and
`∑ E = n ∑ N` with `∑ N > 0`, then `λ₁ ≤ n`. -/
theorem lambda1_le_of_rayleigh (E N : ι → ℝ) (n lam1 : ℝ) (hpos : 0 < ∑ i, N i)
    (hsum : ∑ i, E i = n * ∑ i, N i) (hray : ∀ i, lam1 * N i ≤ E i) : lam1 ≤ n := by
  have h : lam1 * ∑ i, N i ≤ n * ∑ i, N i := by
    rw [Finset.mul_sum, ← hsum]
    exact Finset.sum_le_sum fun i _ => hray i
  exact le_of_mul_le_mul_right h hpos

end YauFirstEigenvalue.Takahashi
