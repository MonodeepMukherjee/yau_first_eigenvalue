module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Brakke flow (weak mean curvature flow) and the first eigenvalue

Scalar skeleton of the Brakke-flow route to Yau's first eigenvalue conjecture
`λ₁(Mⁿ) = n` for closed embedded minimal hypersurfaces `Mⁿ ⊂ S^{n+1}`.

Design: deep GMT theorems (existence via Ilmanen elliptic regularization,
Huisken monotonicity, White / Brakke regularity) are *not* postulated as global
`axiom`s. They are fields of structures (`BrakkeFlowData`, `HuiskenMonotone`,
`WhiteRegular`, `SpectralTracking`) that a caller must supply. Every theorem
below is proved with zero `sorry` relative to those interfaces, so no
inconsistency can be introduced into the library.

IMPORTANT: `SpectralTracking.lower_semicontinuous_at_limit` is an *open*
hypothesis, not a known theorem. Nothing here proves Yau's conjecture; it
isolates exactly which spectral statement along the flow would suffice.
-/

@[expose] public section

namespace YauFirstEigenvalue.GMT.Brakke

/-! ## 1. Brakke inequality (tested against a fixed nonnegative `φ`) -/

/-- Integrated data of a Brakke flow `t ↦ μ_t` (integral rectifiable varifolds in
`S^{n+1}`) tested against one `φ ≥ 0`, sampled at times `t₁ ≤ t₂`.
* `mass t   = ∫ φ dμ_t`
* `willmore = ∫_{t₁}^{t₂} ∫ φ |H|² dμ_t dt`
* `cross    = ∫_{t₁}^{t₂} ∫ ∇φ · H dμ_t dt`
The field `brakke` is the time-integrated Brakke inequality
`∫φ dμ_{t₂} - ∫φ dμ_{t₁} ≤ ∫∫ (-φ|H|² + ∇φ·H)`. -/
structure BrakkeFlowData where
  t₁ : ℝ
  t₂ : ℝ
  mass : ℝ → ℝ
  willmore : ℝ
  cross : ℝ
  hle : t₁ ≤ t₂
  willmore_nonneg : 0 ≤ willmore
  brakke : mass t₂ - mass t₁ ≤ -willmore + cross

/-- For `φ ≡ 1` (closed ambient `S^{n+1}`) the cross term vanishes and the Brakke
inequality yields mass monotonicity `|μ_{t₂}| ≤ |μ_{t₁}|`. -/
theorem mass_nonincreasing (B : BrakkeFlowData) (hφ : B.cross = 0) :
    B.mass B.t₂ ≤ B.mass B.t₁ := by
  have := B.brakke; have := B.willmore_nonneg; linarith

/-- Quantitative mass drop: total `L²` mean curvature is bounded by the mass loss. -/
theorem willmore_le_mass_drop (B : BrakkeFlowData) (hφ : B.cross = 0) :
    B.willmore ≤ B.mass B.t₁ - B.mass B.t₂ := by
  have := B.brakke; linarith

/-- Stationary varifolds (`δV = 0`, so `H = 0`) are static Brakke flows: with
constant mass and vanishing curvature terms the Brakke inequality holds with
equality `0 ≤ 0`. -/
def staticFlow (M t₁ t₂ : ℝ) (h : t₁ ≤ t₂) : BrakkeFlowData where
  t₁ := t₁
  t₂ := t₂
  mass := fun _ => M
  willmore := 0
  cross := 0
  hle := h
  willmore_nonneg := le_refl 0
  brakke := by simp

theorem staticFlow_mass_const (M t₁ t₂ : ℝ) (h : t₁ ≤ t₂) :
    (staticFlow M t₁ t₂ h).mass t₂ = (staticFlow M t₁ t₂ h).mass t₁ := rfl

/-- Conversely, if mass is conserved along a Brakke flow (with `φ ≡ 1`), the
space-time `L²` norm of `H` vanishes: the flow is stationary a.e. in time. -/
theorem mass_conserved_imp_willmore_zero (B : BrakkeFlowData) (hφ : B.cross = 0)
    (hM : B.mass B.t₂ = B.mass B.t₁) : B.willmore = 0 := by
  have := B.brakke; have := B.willmore_nonneg; linarith

/-! ## 2. Huisken monotonicity and Gaussian density -/

/-- Huisken's monotonicity in `S^{n+1}` (spherical heat kernel version, with the
curvature error absorbed into a factor `e^{C(t₀-t)}`): the weighted Gaussian
density ratio `Θ(t) = e^{C(t₀-t)} ∫ ρ_{X₀,t₀} dμ_t` is nonincreasing. -/
structure HuiskenMonotone where
  Θ : ℝ → ℝ
  monotone : ∀ s t, s ≤ t → Θ t ≤ Θ s
  /-- every point of an integral varifold's support has density `≥ 1` -/
  density_ge_one : ∀ t, 1 ≤ Θ t

/-- Density at the singular time is squeezed between `1` and the initial density. -/
theorem density_bounds (H : HuiskenMonotone) {s t : ℝ} (hst : s ≤ t) :
    1 ≤ H.Θ t ∧ H.Θ t ≤ H.Θ s :=
  ⟨H.density_ge_one t, H.monotone s t hst⟩

/-- For a static (stationary minimal) flow the Gaussian density is constant, so
Huisken's monotone quantity is a conserved quantity — the rigidity case. -/
theorem static_density_const (H : HuiskenMonotone) (hconst : ∀ s t, H.Θ s = H.Θ t)
    (s t : ℝ) : H.Θ t ≤ H.Θ s ∧ H.Θ s ≤ H.Θ t := by
  rw [hconst s t]; exact ⟨le_refl _, le_refl _⟩

/-! ## 3. White's regularity: no density gap means smooth -/

/-- White's local regularity theorem (interface), for a flow with Gaussian density `Θ t` and squared
curvature `A2 t`: there is `ε₀ > 0` such that a point with density `< 1 + ε₀` is a smooth point with
curvature bounded by `C`. -/
structure WhiteRegular (Θ A2 : ℝ → ℝ) where
  ε₀ : ℝ
  C : ℝ
  ε₀_pos : 0 < ε₀
  curvature_bound : ∀ t, 1 ≤ Θ t → Θ t < 1 + ε₀ → A2 t ≤ C

/-- If the initial Gaussian density is below `1 + ε₀` then by monotonicity it
stays below at all later times, so White's theorem gives uniform curvature
bounds: no neckpinch / tangent-cone singularity forms. -/
theorem curvature_bounded_of_low_entropy (H : HuiskenMonotone) {A2 : ℝ → ℝ}
    (W : WhiteRegular H.Θ A2) {s : ℝ} (hs : H.Θ s < 1 + W.ε₀) :
    ∀ t, s ≤ t → A2 t ≤ W.C := fun t hst =>
  W.curvature_bound t (H.density_ge_one t) (lt_of_le_of_lt (H.monotone s t hst) hs)

/-! ## 4. Spectral tracking along the flow -/

/-- Spectral data along a Brakke flow converging (as `k → ∞` along a sequence
of times) to a stationary limit `M_∞`.
* `lam k`   : `λ₁(μ_{t_k})`
* `lamInf`  : `λ₁(M_∞)`
* `n`       : dimension of the hypersurface.
`takahashi` encodes `Δ x_i = -n x_i` on a minimal `M_∞ ⊂ S^{n+1}` (so
`λ₁(M_∞) ≤ n`), which is a genuine theorem.
`lower_semicontinuous_at_limit` (an OPEN hypothesis) says eigenvalues cannot
collapse below the threshold `n` in the limit. -/
structure SpectralTracking where
  n : ℕ
  lam : ℕ → ℝ
  lamInf : ℝ
  takahashi : lamInf ≤ n
  lower_semicontinuous_at_limit : (n : ℝ) ≤ lamInf

/-- Under the spectral-tracking interface the limit realises the sharp value. -/
theorem lambda1_eq_n (S : SpectralTracking) : S.lamInf = S.n :=
  le_antisymm S.takahashi S.lower_semicontinuous_at_limit

/-- Discrete spectral-gap stability: if each step of the flow loses at most
`δ k` of the first eigenvalue and the total loss is bounded by `D`,
then `λ₁` stays above `λ₁(0) - D` (no eigenvalue collapse). -/
theorem spectral_gap_stable (lam δ : ℕ → ℝ) (D : ℝ)
    (hstep : ∀ k, lam k - δ k ≤ lam (k + 1))
    (hsum : ∀ N, (Finset.range N).sum δ ≤ D) :
    ∀ N, lam 0 - D ≤ lam N := by
  intro N
  have key : ∀ N, lam 0 - (Finset.range N).sum δ ≤ lam N := by
    intro N
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have := hstep k
      linarith
  have := key N; have := hsum N; linarith

/-- Monotone spectral convergence: if `λ₁` is nondecreasing along the flow and
bounded by `n` (Takahashi at every stationary stage), every value lies in
`[λ₁(0), n]`. -/
theorem spectral_sandwich (lam : ℕ → ℝ) (n : ℝ)
    (hmono : ∀ k, lam k ≤ lam (k + 1)) (hub : ∀ k, lam k ≤ n) (k : ℕ) :
    lam 0 ≤ lam k ∧ lam k ≤ n := by
  refine ⟨?_, hub k⟩
  induction k with
  | zero => exact le_refl _
  | succ k ih => exact le_trans ih (hmono k)

end YauFirstEigenvalue.GMT.Brakke
