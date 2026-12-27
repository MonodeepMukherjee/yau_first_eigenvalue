module

public import YauFirstEigenvalue.Inequalities.NodalBalance
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Rotations of the sphere and eigenfunctions below `n`

Let `Σⁿ ⊂ Sⁿ⁺¹` be closed and minimal with unit normal `ν`. A skew matrix `A` gives the Killing
field `A x`, with normal part `u = ⟨A x, ν⟩` and tangential part `Kᵀ`. Let `-Δ f = λ f`.

* `weighted_orthogonality`: `∫ (|A|² + n - λ) u f = 0`. The proof uses no bound on `λ`, so this
  is an identity for *every* eigenvalue and not an obstruction to `λ < n`.
* `rayleigh_ge`: `u` itself has Rayleigh quotient at least `n`: it never tests `λ₁ < n`.
* `gauss_balanced`: on a nodal domain of `f` with `λ < n`, the bivector `x ∧ ν` surrounds the
  origin, so `u` changes sign there for every rotation (`killing_changes_sign`).
* `commutator_pairing`: `⟨g, [Δ, Kᵀ] f⟩ = 0` for `f`, `g` in one eigenspace. With
  `[Δ, Kᵀ] f = 2 div (u h(∇f))` this reads `∫ u h(∇f, ∇g) = 0`.
* `sector_lower_bound`: if `Σ` is invariant under the rotation of *one plane*, the Fourier mode
  `e^{ikθ}` has `λ ≥ n + k² - 1`. So only invariant functions can have `λ < n`.
* `cover_no_go`: the double cover of the Clifford torus satisfies the orthogonality relations and
  has the eigenvalue `1/2 < 2`. So these relations alone cannot prove `λ₁ = n`.

Green's identity and the divergence theorem on `Σ` are named hypotheses.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped InnerProductSpace

namespace YauFirstEigenvalue.Killing

/-! ### Orthogonality and the Rayleigh quotient of a Jacobi function -/

section Global

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {u f Lu Lf a : X → ℝ} {n lam : ℝ}

/-- **Weighted orthogonality.** `a = |A|²`, `Lu = Δ u`, `Lf = Δ f`; `green` is Green's identity on
the closed `Σ`. There is no hypothesis on `λ`. -/
theorem weighted_orthogonality (jacobi : ∀ p, Lu p + (a p + n) * u p = 0)
    (eig : ∀ p, Lf p = -lam * f p) (green : ∫ p, Lu p * f p ∂μ = ∫ p, u p * Lf p ∂μ)
    (h₁ : Integrable (fun p => Lu p * f p) μ) (h₂ : Integrable (fun p => u p * Lf p) μ) :
    ∫ p, (a p + n - lam) * (u p * f p) ∂μ = 0 := by
  have h : (fun p => (a p + n - lam) * (u p * f p)) = fun p => u p * Lf p - Lu p * f p := by
    ext p
    rw [eig p]
    linear_combination f p * jacobi p
  rw [h, integral_sub h₂ h₁, green, sub_self]

/-- **A Jacobi function has Rayleigh quotient at least `n`.** `G = |∇u|²`; `energy` is the Jacobi
equation tested with `u`. -/
theorem rayleigh_ge {G : X → ℝ} (ha : ∀ p, 0 ≤ a p)
    (energy : ∫ p, G p ∂μ = ∫ p, (a p + n) * u p ^ 2 ∂μ)
    (h₁ : Integrable (fun p => a p * u p ^ 2) μ) (h₂ : Integrable (fun p => u p ^ 2) μ) :
    n * ∫ p, u p ^ 2 ∂μ ≤ ∫ p, G p ∂μ := by
  have h : (fun p => (a p + n) * u p ^ 2) = fun p => a p * u p ^ 2 + n * u p ^ 2 := by
    ext p; ring
  rw [energy, h, integral_add h₁ (h₂.const_mul n), integral_const_mul]
  linarith [integral_nonneg (μ := μ) fun p => mul_nonneg (ha p) (sq_nonneg (u p))]

end Global

/-! ### Nodal domains: the Gauss bivector surrounds the origin -/

section Nodal

open NodalBalance

variable {W X : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [TopologicalSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] {μ σ : Measure X} [μ.IsOpenPosMeasure]
  {G : X → W} {f a : X → ℝ} {n lam : ℝ} {N : Set X}

omit [OpensMeasurableSpace X] [μ.IsOpenPosMeasure] in
/-- `G = x ∧ ν`, so `⟨G, A⟩ = u_A`. `green` is Green's identity on the nodal domain `N` between
`f` and the Jacobi functions `u_A`; `σ = |∂_η f| ds` is a positive measure on its boundary. -/
theorem nodalDomain_gauss (hopen : IsOpen N) (hconn : IsPreconnected N) (hf : ∀ p ∈ N, 0 < f p)
    (ha : ∀ p, 0 ≤ a p) (hlam : lam < n) (hσ : ∀ᵐ p ∂σ, p ∈ closure N)
    (hint : ∀ A, IntegrableOn (fun p => (a p + n - lam) * f p * ⟪G p, A⟫_ℝ) N μ)
    (hfull : ∀ A : W, A ≠ 0 → ∃ p ∈ N, ⟪G p, A⟫_ℝ ≠ 0)
    (green : ∀ A, ∫ p in N, (a p + n - lam) * f p * ⟪G p, A⟫_ℝ ∂μ + ∫ p, ⟪G p, A⟫_ℝ ∂σ = 0) :
    NodalDomain μ G 1 0 (fun p => (a p + n - lam) * f p) N where
  isOpen := hopen
  isPreconnected := hconn
  pos p hp := mul_pos (by linarith [ha p]) (hf p hp)
  integrable := hint
  full := hfull
  green := ⟨σ, hσ, fun A => by simpa using green A⟩

/-- **The Gauss bivector `x ∧ ν` of a nodal domain surrounds the origin** if `λ < n`. -/
theorem gauss_balanced [FiniteDimensional ℝ W] [Nontrivial W] (hG : Continuous G)
    (hopen : IsOpen N) (hconn : IsPreconnected N) (hf : ∀ p ∈ N, 0 < f p)
    (ha : ∀ p, 0 ≤ a p) (hlam : lam < n) (hσ : ∀ᵐ p ∂σ, p ∈ closure N)
    (hint : ∀ A, IntegrableOn (fun p => (a p + n - lam) * f p * ⟪G p, A⟫_ℝ) N μ)
    (hfull : ∀ A : W, A ≠ 0 → ∃ p ∈ N, ⟪G p, A⟫_ℝ ≠ 0)
    (green : ∀ A, ∫ p in N, (a p + n - lam) * f p * ⟪G p, A⟫_ℝ ∂μ + ∫ p, ⟪G p, A⟫_ℝ ∂σ = 0) :
    (0 : W) ∈ interior (convexHull ℝ (G '' N)) :=
  (nodalDomain_gauss hopen hconn hf ha hlam hσ hint hfull green).zero_mem_interior hG one_pos

/-- **Every rotation pushes a nodal domain to both sides.** For one Jacobi function `u`, not
identically zero on `N`: if `λ < n`, then `u` takes both signs on `N`. -/
theorem killing_changes_sign {u : X → ℝ} (hu : Continuous u) (hopen : IsOpen N)
    (hf : ∀ p ∈ N, 0 < f p) (ha : ∀ p, 0 ≤ a p) (hlam : lam < n)
    (hσ : ∀ᵐ p ∂σ, p ∈ closure N)
    (hint : IntegrableOn (fun p => (a p + n - lam) * f p * u p) N μ) (hne : ∃ p ∈ N, u p ≠ 0)
    (green : ∫ p in N, (a p + n - lam) * f p * u p ∂μ + ∫ p, u p ∂σ = 0) :
    (∃ p ∈ N, u p < 0) ∧ ∃ p ∈ N, 0 < u p := by
  have hw : ∀ p ∈ N, 0 < (a p + n - lam) * f p := fun p hp =>
    mul_pos (by linarith [ha p]) (hf p hp)
  constructor
  · by_contra! h
    linarith [setIntegral_mul_pos hopen hu hw h hne hint, integral_closure_nonneg hu hσ h]
  · by_contra! h
    have h' : ∀ p ∈ N, 0 ≤ -u p := fun p hp => neg_nonneg.2 (h p hp)
    have h₁ := setIntegral_mul_pos (h := fun p => -u p) hopen hu.neg hw h'
      (hne.imp fun p hp => ⟨hp.1, neg_ne_zero.2 hp.2⟩) (by simpa using hint.neg)
    have h₂ := integral_closure_nonneg (h := fun p => -u p) hu.neg hσ h'
    simp only [mul_neg, integral_neg] at h₁ h₂
    linarith

end Nodal

/-! ### The commutator with the Laplacian -/

section Commutator

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **`[Δ, K]` has no matrix elements inside an eigenspace.** -/
theorem commutator_pairing (D K : V →ₗ[ℝ] V) (hD : D.IsSymmetric) {f g : V} {lam : ℝ}
    (hf : D f = lam • f) (hg : D g = lam • g) : ⟪g, D (K f) - K (D f)⟫_ℝ = 0 := by
  rw [inner_sub_right, ← hD g (K f), hf, hg, map_smul, inner_smul_left, inner_smul_right]
  simp

/-- Between two eigenspaces the commutator is `(λ_g - λ_f) ⟨g, K f⟩`. -/
theorem commutator_pairing_of_ne (D K : V →ₗ[ℝ] V) (hD : D.IsSymmetric) {f g : V} {lf lg : ℝ}
    (hf : D f = lf • f) (hg : D g = lg • g) :
    ⟪g, D (K f) - K (D f)⟫_ℝ = (lg - lf) * ⟪g, K f⟫_ℝ := by
  rw [inner_sub_right, ← hD g (K f), hf, hg, map_smul, inner_smul_left, inner_smul_right]
  simp [sub_mul]

/-- If the rotation preserves `Σ`, then `K` acts on each eigenspace, by a skew matrix. In odd
dimension that matrix is singular, so the eigenspace contains an invariant function. -/
theorem exists_invariant_of_odd {ι : Type*} [Fintype ι] (S : Matrix ι ι ℝ)
    (hS : S.transpose = -S) (hodd : Odd (Fintype.card ι)) : ∃ v ≠ 0, S.mulVec v = 0 := by
  classical
  rw [Matrix.exists_mulVec_eq_zero_iff]
  have h := congrArg Matrix.det hS
  rw [Matrix.det_transpose, Matrix.det_neg, hodd.neg_one_pow] at h
  linarith

end Commutator

/-! ### One plane rotation: every nonconstant Fourier mode is safe -/

section Sector

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Picone's inequality**, pointwise: `⟨∇(φ²/r), ∇r⟩ ≤ |∇φ|²`. -/
theorem picone (dφ dr : E) (φ r : ℝ) :
    2 * (φ / r) * ⟪dφ, dr⟫_ℝ - (φ / r) ^ 2 * ‖dr‖ ^ 2 ≤ ‖dφ‖ ^ 2 := by
  have h := sq_nonneg ‖dφ - (φ / r) • dr‖
  rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h
  linarith

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {φ r T : X → ℝ} {dφ dr : X → E}
  {n k : ℝ}

/-- **Mode `k` of a plane rotation has `λ ≥ n + k² - 1`.** `Σ` is invariant under the rotation of
one coordinate plane, `r e^{iθ}` is the coordinate in that plane, and `f = φ e^{ikθ}` with `φ`
invariant, so `|∇f|² = |∇φ|² + k² T φ²` with `T = |∇θ|² = 1 / r² ≥ 1`. The coordinate is an
eigenfunction: `Δr = (T - n) r`; `weak` is this equation tested with `φ² / r`. -/
theorem sector_lower_bound (hT : ∀ᵐ p ∂μ, 1 ≤ T p) (hk : 1 ≤ k ^ 2)
    (weak : ∫ p, (2 * (φ p / r p) * ⟪dφ p, dr p⟫_ℝ - (φ p / r p) ^ 2 * ‖dr p‖ ^ 2) ∂μ =
      ∫ p, (n - T p) * φ p ^ 2 ∂μ)
    (h₀ : Integrable (fun p => φ p ^ 2) μ) (h₁ : Integrable (fun p => T p * φ p ^ 2) μ)
    (h₂ : Integrable (fun p => ‖dφ p‖ ^ 2) μ)
    (h₃ : Integrable (fun p => 2 * (φ p / r p) * ⟪dφ p, dr p⟫_ℝ -
      (φ p / r p) ^ 2 * ‖dr p‖ ^ 2) μ) :
    (n + k ^ 2 - 1) * ∫ p, φ p ^ 2 ∂μ ≤ ∫ p, (‖dφ p‖ ^ 2 + k ^ 2 * (T p * φ p ^ 2)) ∂μ := by
  have hP := integral_mono_ae h₃ h₂ (.of_forall fun p => picone (dφ p) (dr p) (φ p) (r p))
  have hle : ∫ p, φ p ^ 2 ∂μ ≤ ∫ p, T p * φ p ^ 2 ∂μ :=
    integral_mono_ae h₀ h₁ (hT.mono fun p hp => le_mul_of_one_le_left (sq_nonneg _) hp)
  have e : (fun p => (n - T p) * φ p ^ 2) = fun p => n * φ p ^ 2 - T p * φ p ^ 2 := by
    ext p; ring
  rw [weak, e, integral_sub (h₀.const_mul n) h₁, integral_const_mul] at hP
  rw [integral_add h₂ (h₁.const_mul _), integral_const_mul]
  nlinarith [mul_le_mul_of_nonneg_left hle (sub_nonneg.2 hk)]

end Sector

/-! ### The metric of the Gauss maps -/

/-- `s = |A|² / 2` on a minimal surface in `S³`, `q = |∇s|²`. By Simons' identity the metric
`(1 + s) g`, the energy metric of the Gauss maps, has the curvature on the left; it is at most
`1`. By the classical comparison theorem for such metrics (not formalized), a simply connected
nodal domain with `λ ≤ 2` has area greater than `2π` in this metric. -/
theorem gauss_metric_curvature_le_one {s q : ℝ} (hs : 0 < s) (hq : 0 ≤ q) :
    ((1 - s) - (2 * s * (1 - s) / (1 + s) + q / (2 * s * (1 + s) ^ 2))) / (1 + s) ≤ 1 := by
  have h1 : 0 < 1 + s := by linarith
  have h2 : 0 ≤ q / (2 * s * (1 + s) ^ 2) := by positivity
  have h3 : (1 - s) - 2 * s * (1 - s) / (1 + s) ≤ 1 + s := by
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ h1]
    nlinarith
  rw [div_le_one h1]
  linarith

/-! ### Why local identities are not enough: the double cover of the Clifford torus -/

section Cover

/-- `(cos α, sin α, cos β, sin β) / √2` with `α ∈ ℝ / 4π`, `β ∈ ℝ / 2π`: metric
`(dα² + dβ²) / 2`, so `Δ = 2 (∂α² + ∂β²)`, and `|A|² = 2`. The function `cos (α / 2)` has the
eigenvalue `1/2`. -/
theorem cover_eigenfunction (α : ℝ) :
    2 * deriv (deriv fun t => cos (t / 2)) α = -(1 / 2) * cos (α / 2) := by
  have h : deriv (fun t : ℝ => cos (t / 2)) = fun t => -(1 / 2) * sin (t / 2) := by
    ext t
    simp [mul_comm]
  rw [h]
  have := (((hasDerivAt_id α).div_const 2).sin.const_mul (-(1 / 2))).deriv
  simp only [id] at this
  rw [this]
  ring

theorem integral_cos_half_mul (c s : ℝ) :
    ∫ α in (0 : ℝ)..(4 * π), cos (α / 2) * (c * cos α + s * sin α) = 0 := by
  have hd : ∀ α ∈ uIcc 0 (4 * π), HasDerivAt
      (fun t => c * (sin (t / 2) + sin (3 * t / 2) / 3) -
        s * (cos (t / 2) + cos (3 * t / 2) / 3))
      (cos (α / 2) * (c * cos α + s * sin α)) α := by
    intro α _
    have h1 := (hasDerivAt_id' α).div_const 2
    have h3 := ((hasDerivAt_id' α).const_mul 3).div_const 2
    have := ((h1.sin.add (h3.sin.div_const 3)).const_mul c).sub
      ((h1.cos.add (h3.cos.div_const 3)).const_mul s)
    refine this.congr_deriv ?_
    have e1 : cos α = 2 * cos (α / 2) ^ 2 - 1 := by rw [← cos_two_mul]; ring_nf
    have e2 : sin α = 2 * sin (α / 2) * cos (α / 2) := by rw [← sin_two_mul]; ring_nf
    have e3 : cos (3 * α / 2) = 4 * cos (α / 2) ^ 3 - 3 * cos (α / 2) := by
      rw [← cos_three_mul]; ring_nf
    have e4 : sin (3 * α / 2) = 3 * sin (α / 2) - 4 * sin (α / 2) ^ 3 := by
      rw [← sin_three_mul]; ring_nf
    rw [e1, e2, e3, e4]
    have := sin_sq_add_cos_sq (α / 2)
    linear_combination (-2 * s * sin (α / 2)) * this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have a1 : 4 * π / 2 = 2 * π := by ring
  have a2 : 3 * (4 * π) / 2 = (3 : ℕ) * (2 * π) := by push_cast; ring
  have a3 : sin ((3 : ℕ) * (2 * π)) = 0 := by
    simpa using sin_nat_mul_two_pi_sub 0 3
  rw [a1, a2, a3, cos_nat_mul_two_pi]
  simp

/-- **No-go.** On the double cover of the Clifford torus every Killing function is
`u = c₀ cos α cos β + c₁ cos α sin β + c₂ sin α cos β + c₃ sin α sin β`. It satisfies the Jacobi
equation, and the eigenfunction `cos (α / 2)` of eigenvalue `1/2 < 2` satisfies all orthogonality
relations with weight `|A|² + 2 - 1/2`. So these relations do not imply `λ₁ ≥ 2`; a proof must
use that `Σ` is embedded. -/
theorem cover_no_go (c₀ c₁ c₂ c₃ : ℝ) :
    ∫ β in (0 : ℝ)..(2 * π), ∫ α in (0 : ℝ)..(4 * π), (2 + 2 - 1 / 2) *
      ((c₀ * cos α * cos β + c₁ * cos α * sin β + c₂ * sin α * cos β + c₃ * sin α * sin β) *
        cos (α / 2)) = 0 := by
  have h : ∀ β, ∫ α in (0 : ℝ)..(4 * π), (2 + 2 - 1 / 2) *
      ((c₀ * cos α * cos β + c₁ * cos α * sin β + c₂ * sin α * cos β + c₃ * sin α * sin β) *
        cos (α / 2)) = 0 := by
    intro β
    refine Eq.trans ?_ (integral_cos_half_mul ((2 + 2 - 1 / 2) * (c₀ * cos β + c₁ * sin β))
      ((2 + 2 - 1 / 2) * (c₂ * cos β + c₃ * sin β)))
    refine intervalIntegral.integral_congr fun α _ => ?_
    ring
  simp only [h, intervalIntegral.integral_zero]

end Cover

end YauFirstEigenvalue.Killing
