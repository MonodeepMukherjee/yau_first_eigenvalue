module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import YauFirstEigenvalue.Submanifold.SimonsTensor

/-!
# Simons Identity and Second Fundamental Form Gap
Integral form of Simons' identity and the resulting gap dichotomy on closed minimal hypersurfaces.

`integrated_simons` derives `∫|∇A|² + ∫(n - |A|²)|A|² = 0` from the pointwise identity
`SimonsJet.simons_identity` (Gauss + Codazzi + Ricci, `Submanifold/SimonsTensor`) and the
divergence theorem `∫ Δ|A|² = 0` (a hypothesis). `simons_gap_ae` gives the measure-theoretic
dichotomy: under `0 ≤ |A|² ≤ n`, `|∇A| = 0` and `(n - |A|²)|A|² = 0` almost everywhere.
-/

namespace YauFirstEigenvalue.Inequalities

/-- Simons Identity integral form:
∫ (|∇A|^2 + (n - |A|^2)|A|^2) = 0 on closed minimal Σ^n ⊂ S^{n+1}. -/
public theorem simons_gap_dichotomy
    (n : ℕ) (norm_A_sq grad_A_sq : ℝ)
    (h_nonneg_A : 0 ≤ norm_A_sq)
    (h_nonneg_grad : 0 ≤ grad_A_sq)
    (h_simons_int : grad_A_sq + ((n : ℝ) - norm_A_sq) * norm_A_sq = 0)
    (h_pinched : norm_A_sq ≤ n) :
    norm_A_sq = 0 ∨ norm_A_sq = n := by
  have h_prod_nonneg : 0 ≤ ((n : ℝ) - norm_A_sq) * norm_A_sq := by
    apply mul_nonneg <;> linarith
  have h_zero : ((n : ℝ) - norm_A_sq) * norm_A_sq = 0 := by linarith
  rcases mul_eq_zero.mp h_zero with h1 | h2
  · right; linarith
  · left; exact h2

open MeasureTheory

variable {X : Type*} [MeasurableSpace X]

/-- **Integrated Simons identity.** Let `J p` be the jet of `A` at `p` in a geodesic frame, and
`lap p = Δ|A|²(p)`. Assume `H = 0` and `∇²H = 0` (minimality) and the divergence theorem
`∫ Δ|A|² = 0`. Then `∫|∇A|² + ∫(n - |A|²)|A|² = 0`. -/
public theorem integrated_simons {n : ℕ} (μ : Measure X) (J : X → Submanifold.SimonsJet n)
    (lap : X → ℝ) (hlap : ∀ p, lap p = (J p).lapNormSq)
    (hmin : ∀ p, Submanifold.trace (J p).h = 0) (hHess : ∀ p i j, (J p).hessH i j = 0)
    (hdiv : ∫ p, lap p ∂μ = 0)
    (hint1 : Integrable (fun p => (J p).gradASq) μ)
    (hint2 : Integrable
      (fun p => ((n : ℝ) - Submanifold.normSq (J p).h) * Submanifold.normSq (J p).h) μ) :
    ∫ p, (J p).gradASq ∂μ +
      ∫ p, ((n : ℝ) - Submanifold.normSq (J p).h) * Submanifold.normSq (J p).h ∂μ = 0 := by
  have hpt : lap = fun p => 2 * (J p).gradASq +
      2 * (((n : ℝ) - Submanifold.normSq (J p).h) * Submanifold.normSq (J p).h) := by
    funext p
    rw [hlap, (J p).simons_identity (hmin p) (hHess p)]; ring
  rw [hpt, integral_add (hint1.const_mul 2) (hint2.const_mul 2), integral_const_mul,
    integral_const_mul] at hdiv
  linarith

/-- **Simons' gap, almost everywhere.** If `0 ≤ |A|² ≤ n` pointwise and the integrated Simons
identity holds, then `∇A = 0` and `(n - |A|²)|A|² = 0` almost everywhere. -/
public theorem simons_gap_ae {n : ℕ} (μ : Measure X) (a g : X → ℝ)
    (hg : ∀ p, 0 ≤ g p) (ha0 : ∀ p, 0 ≤ a p) (han : ∀ p, a p ≤ n)
    (hint1 : Integrable g μ) (hint2 : Integrable (fun p => ((n : ℝ) - a p) * a p) μ)
    (hsum : ∫ p, g p ∂μ + ∫ p, ((n : ℝ) - a p) * a p ∂μ = 0) :
    g =ᵐ[μ] 0 ∧ (fun p => ((n : ℝ) - a p) * a p) =ᵐ[μ] 0 := by
  have hq : ∀ p, 0 ≤ ((n : ℝ) - a p) * a p := fun p =>
    mul_nonneg (by linarith [han p]) (ha0 p)
  have i1 : 0 ≤ ∫ p, g p ∂μ := integral_nonneg hg
  have i2 : 0 ≤ ∫ p, ((n : ℝ) - a p) * a p ∂μ := integral_nonneg hq
  constructor
  · exact (integral_eq_zero_iff_of_nonneg hg hint1).1 (by linarith)
  · exact (integral_eq_zero_iff_of_nonneg hq hint2).1 (by linarith)

end YauFirstEigenvalue.Inequalities
