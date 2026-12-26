module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import YauFirstEigenvalue.GMT.BrakkeFlow

/-!
# Brakke flow in `S^{n+1}`, `n ≥ 2`: dimension-stratified spectral interface

General-dimension companion of `GMT.BrakkeFlow`. As there, deep GMT inputs
(Brakke/Ilmanen existence, White ε-regularity, Federer–Almgren–Wickramasekera
codimension-7 bounds, Bamler–Kleiner multiplicity one) are *fields of
structures*, never global `axiom`s, and every theorem is proved without `sorry`
relative to those interfaces.

Stratification:
* `2 ≤ n ≤ 6` : the singular set of a stable/stationary limit is empty
  (encoded by a negative Hausdorff-dimension bound), White regularity applies.
* `n ≥ 7`     : `dim_H Σ ≤ n - 7`; since `n - 7 ≤ n - 2`, `Σ` has zero
  `W^{1,2}`-capacity, so the varifold Rayleigh quotient
  `R_V(u) = ∫|∇^V u|² dμ / ∫ u² dμ` is unchanged by excising `Σ`.
* `n = 2` (`S³`): under multiplicity-one convergence with no eigenvalue
  concentration at neckpinches (field `no_concentration`, an INTERFACE, not a
  proof of the analytic statement), `λ₁(μ_t)` converges to `λ₁(M_∞)`.

HONEST STATUS: the bound `λ₁(M_∞) ≥ n` is Yau's conjecture itself and appears
only as an explicit hypothesis (`yau_hyp`). Unconditionally we only obtain the
Choi–Wang threshold `λ₁ ≥ n/2` along the flow (`liminf_ge_choiWang`).
-/

@[expose] public section

namespace YauFirstEigenvalue.GMT.BrakkeGeneral

/-! ## 1. Brakke inequality for `n`-varifolds in `S^{n+1}` -/

/-- Integrated Brakke flow `t ↦ μ_t` of integral `n`-varifolds in `S^{n+1}`,
tested against a fixed `φ ≥ 0`, between any two times `s ≤ t`:
`∫φ dμ_t - ∫φ dμ_s ≤ ∫_s^t ∫ (-φ|H|² + ∇φ·H) dμ dτ`. -/
structure BrakkeFlowN (n : ℕ) where
  two_le : 2 ≤ n
  mass : ℝ → ℝ
  willmore : ℝ → ℝ → ℝ
  cross : ℝ → ℝ → ℝ
  willmore_nonneg : ∀ s t, s ≤ t → 0 ≤ willmore s t
  brakke : ∀ s t, s ≤ t → mass t - mass s ≤ -willmore s t + cross s t

variable {n : ℕ}

/-- With `φ ≡ 1` the cross term vanishes: mass is antitone. -/
theorem mass_antitone (B : BrakkeFlowN n) (hφ : ∀ s t, B.cross s t = 0)
    {s t : ℝ} (hst : s ≤ t) : B.mass t ≤ B.mass s := by
  have := B.brakke s t hst; have := B.willmore_nonneg s t hst
  rw [hφ] at *; linarith

/-- Space-time `L²` bound on `H` by the mass drop. -/
theorem willmore_le_drop (B : BrakkeFlowN n) (hφ : ∀ s t, B.cross s t = 0)
    {s t : ℝ} (hst : s ≤ t) : B.willmore s t ≤ B.mass s - B.mass t := by
  have := B.brakke s t hst; rw [hφ] at this; linarith

/-- Restriction to a single time window gives the `GMT.Brakke` data. -/
def toBrakkeFlowData (B : BrakkeFlowN n) (s t : ℝ) (h : s ≤ t) :
    YauFirstEigenvalue.GMT.Brakke.BrakkeFlowData where
  t₁ := s
  t₂ := t
  mass := B.mass
  willmore := B.willmore s t
  cross := B.cross s t
  hle := h
  willmore_nonneg := B.willmore_nonneg s t h
  brakke := B.brakke s t h

/-! ## 2. Dimension stratification of the singular set -/

/-- Regularity regime of stationary/stable limits of hypersurfaces. -/
inductive Regime | smooth | codim7
  deriving DecidableEq

/-- `n ≤ 6` is smooth, `n ≥ 7` admits a codimension-7 singular set. -/
def regime (n : ℕ) : Regime := if n ≤ 6 then .smooth else .codim7

theorem regime_smooth_iff (n : ℕ) : regime n = .smooth ↔ n ≤ 6 := by
  unfold regime; split_ifs with h <;> simp [h]

theorem regime_codim7_iff (n : ℕ) : regime n = .codim7 ↔ 7 ≤ n := by
  unfold regime; split_ifs with h <;> simp <;> omega

/-- Singular set `Σ` of the limit varifold, through a Hausdorff-dimension bound
`dim_H Σ ≤ n - 7` (Federer dimension reduction / Wickramasekera). The
convention `dimSing < 0 ↔ Σ = ∅` is recorded as the field `empty_of_neg`. -/
structure SingularSet (n : ℕ) where
  dimSing : ℝ
  isEmpty : Prop
  dim_bound : dimSing ≤ (n : ℝ) - 7
  empty_of_neg : dimSing < 0 → isEmpty

/-- Low dimensions (`n ≤ 6`): the singular set is empty, so White's
ε-regularity yields smooth convergence. -/
theorem singular_empty_low_dim (S : SingularSet n) (hn : n ≤ 6) : S.isEmpty := by
  apply S.empty_of_neg
  have : (n : ℝ) ≤ 6 := by exact_mod_cast hn
  linarith [S.dim_bound]

/-- High dimensions: `dim_H Σ ≤ n - 2`, the critical threshold for vanishing
`W^{1,2}`-capacity in an `n`-dimensional varifold. -/
theorem singular_capacity_threshold (S : SingularSet n) : S.dimSing ≤ (n : ℝ) - 2 := by
  linarith [S.dim_bound]

/-- In the smooth regime the spherical-density hypothesis of White's theorem
gives uniform curvature bounds (re-export of `GMT.Brakke`). -/
theorem smooth_regime_curvature (H : YauFirstEigenvalue.GMT.Brakke.HuiskenMonotone)
    {A2 : ℝ → ℝ} (W : YauFirstEigenvalue.GMT.Brakke.WhiteRegular H.Θ A2) {s : ℝ}
    (hs : H.Θ s < 1 + W.ε₀) : ∀ t, s ≤ t → A2 t ≤ W.C :=
  YauFirstEigenvalue.GMT.Brakke.curvature_bounded_of_low_entropy H W hs

/-! ## 3. Capacity invariance of the varifold Rayleigh quotient -/

/-- Zero capacity of `Σ`, tested on one `u`: Dirichlet energies `numCut` of the
cut-off functions `ψ_r u` (vanishing near `Σ`) converge to the full energy
`num`, and the `L²` mass `den > 0` is unaffected (`μ(Σ) = 0`). Encoded as:
`numCut ≤ num` up to `ε`, and `num ≤ numCut + ε`, for every `ε > 0`. -/
structure CapacityZero where
  num : ℝ
  numReg : ℝ
  den : ℝ
  den_pos : 0 < den
  upper : ∀ ε > 0, num ≤ numReg + ε
  lower : ∀ ε > 0, numReg ≤ num + ε

/-- Capacity invariance: the Rayleigh quotient on `M` equals that on `M \ Σ`. -/
theorem rayleigh_invariant (C : CapacityZero) : C.num / C.den = C.numReg / C.den := by
  have h : C.num = C.numReg := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := C.lower ((C.numReg - C.num) / 2) (by linarith); linarith
    · have := C.upper ((C.num - C.numReg) / 2) (by linarith); linarith
  rw [h]

/-! ## 4. `n = 2` (`S³`): multiplicity-one limits and spectral convergence -/

/-- Brakke flow of surfaces in `S³` converging along times `t_k → ∞` to a
stationary integral varifold `M_∞` of multiplicity one (Ilmanen,
Bamler–Kleiner). `lam k = λ₁(μ_{t_k})`, `lamInf = λ₁(M_∞)`.
* `takahashi`     : `λ₁(M_∞) ≤ 2` (coordinate functions; a theorem).
* `choiWang`      : `λ₁(M_∞) ≥ 1 = n/2` (Choi–Wang; a theorem for embedded).
* `no_concentration` : INTERFACE — multiplicity one plus vanishing capacity of
  the finitely many neckpinch points in dimension 2 give convergence
  `λ₁(μ_{t_k}) → λ₁(M_∞)`. This is the analytic input, not proved here. -/
structure MultOneS3Limit where
  lam : ℕ → ℝ
  lamInf : ℝ
  takahashi : lamInf ≤ 2
  choiWang : 1 ≤ lamInf
  no_concentration : ∀ ε > 0, ∃ K, ∀ k, K ≤ k → |lam k - lamInf| < ε

/-- No downward eigenvalue jump: eventually `λ₁(μ_{t_k}) > λ₁(M_∞) - ε`. -/
theorem eventually_ge_limit (L : MultOneS3Limit) :
    ∀ ε > 0, ∃ K, ∀ k, K ≤ k → L.lamInf - ε < L.lam k := by
  intro ε hε
  obtain ⟨K, hK⟩ := L.no_concentration ε hε
  exact ⟨K, fun k hk => by have := (abs_lt.mp (hK k hk)).1; linarith⟩

/-- Unconditional (relative to the interface) Choi–Wang lock: `liminf λ₁ ≥ 1`. -/
theorem liminf_ge_choiWang (L : MultOneS3Limit) :
    ∀ ε > 0, ∃ K, ∀ k, K ≤ k → 1 - ε < L.lam k := by
  intro ε hε
  obtain ⟨K, hK⟩ := eventually_ge_limit L ε hε
  exact ⟨K, fun k hk => by have := hK k hk; linarith [L.choiWang]⟩

/-- Conditional sharp lock: IF `λ₁(M_∞) ≥ 2` (Yau's conjecture for `M_∞`, an
OPEN hypothesis in general; known e.g. for the Clifford torus), then
`λ₁(M_∞) = 2` and `liminf λ₁(μ_{t_k}) ≥ 2`. -/
theorem liminf_ge_two (L : MultOneS3Limit) (yau_hyp : 2 ≤ L.lamInf) :
    L.lamInf = 2 ∧ ∀ ε > 0, ∃ K, ∀ k, K ≤ k → 2 - ε < L.lam k := by
  refine ⟨le_antisymm L.takahashi yau_hyp, fun ε hε => ?_⟩
  obtain ⟨K, hK⟩ := eventually_ge_limit L ε hε
  exact ⟨K, fun k hk => by have := hK k hk; linarith⟩

/-- Eventual two-sided squeeze `λ₁(μ_{t_k}) < 2 + ε` from Takahashi. -/
theorem eventually_le_two (L : MultOneS3Limit) :
    ∀ ε > 0, ∃ K, ∀ k, K ≤ k → L.lam k < 2 + ε := by
  intro ε hε
  obtain ⟨K, hK⟩ := L.no_concentration ε hε
  exact ⟨K, fun k hk => by have := (abs_lt.mp (hK k hk)).2; linarith [L.takahashi]⟩

end YauFirstEigenvalue.GMT.BrakkeGeneral
