/-
Headline results of the repository, restated in full so a reviewer can read every hypothesis
without opening the library. Each `example` is closed by the library theorem; the
`#print axioms` lines must list only `propext`, `Classical.choice` and `Quot.sound`.

Run: `scripts/verify_headline.sh`
-/
import YauFirstEigenvalue.Inequalities.ZengAudit
import YauFirstEigenvalue.CliffordSpectrum
import YauFirstEigenvalue.ChoiWang
import YauFirstEigenvalue.Inequalities.CoordinateIntegral
import YauFirstEigenvalue.Inequalities.JacobiIndexCount
import YauFirstEigenvalue.Inequalities.SimonsIdentity
import YauFirstEigenvalue.Submanifold.Takahashi
import YauFirstEigenvalue.Spectral.PiconeOddSector

open MeasureTheory Filter Topology Module

/-! ### (1) Audit of Zeng, arXiv:2508.06123, §8.2

`ZengInference` is the step "R continuous, `u k → x`, `R (u k) → R x`, hence `inf R = R x`". -/

/-- The inference used to conclude `λ₁ = n` is false. -/
example : ¬ YauFirstEigenvalue.ZengAudit.ZengInference :=
  YauFirstEigenvalue.ZengAudit.not_zengInference

/-- What the step does give: `R (u k) → c` implies only `inf R ≤ c` (here `λ₁ ≤ n`). -/
example {X : Type*} (R : X → ℝ) (hR : BddBelow (Set.range R)) (u : ℕ → X) (c : ℝ)
    (hu : Tendsto (fun k => R (u k)) atTop (𝓝 c)) : sInf (Set.range R) ≤ c :=
  YauFirstEigenvalue.ZengAudit.rayleigh_limit_upper R hR u c hu

/-- On the equator `Sⁿ ⊂ Sⁿ⁺¹`: `λ₁ = n`, yet degree 2 has eigenvalue `2(n+1) > n`, which the
same argument would "prove" to be `λ₁`. -/
example (n : ℕ) (hn : 1 ≤ n) :
    IsLeast {μ | ∃ j : ℕ, 1 ≤ j ∧ μ = YauFirstEigenvalue.Clifford.sphereEigenvalue n j 1}
        (n : ℝ) ∧
      YauFirstEigenvalue.Clifford.sphereEigenvalue n 2 1 ∈
        {μ | ∃ j : ℕ, 1 ≤ j ∧ μ = YauFirstEigenvalue.Clifford.sphereEigenvalue n j 1} ∧
      (n : ℝ) < YauFirstEigenvalue.Clifford.sphereEigenvalue n 2 1 :=
  YauFirstEigenvalue.ZengAudit.zeng_argument_overclaims_on_equator n hn

/-! ### (2) Yau's conjecture for every Clifford hypersurface `Sᵏ(√(k/n)) × Sⁿ⁻ᵏ(√((n-k)/n))`

Input: the classical sphere spectrum `j(j+m-1)/r²` (the definition `sphereEigenvalue`). The
minimization over all `(j, l) ≠ (0, 0)` is proved, with no other hypothesis. -/
example (n k : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    IsLeast {E | ∃ j l : ℕ, (j, l) ≠ (0, 0) ∧
      E = YauFirstEigenvalue.Clifford.cliffordEigenvalue n k j l} (n : ℝ) :=
  YauFirstEigenvalue.Clifford.yau_clifford n k hk hkn

/-! ### (2b) Clifford first eigenspace and second eigenvalue

`n` is attained exactly at the coordinate degrees `(1,0)`, `(0,1)` (multiplicity `n + 2`), and
the next distinct eigenvalue is `2n`. Same single input: the sphere spectrum formula. -/
example (n k j l : ℕ) (hk : 1 ≤ k) (hkn : k < n) (h00 : (j, l) ≠ (0, 0)) :
    YauFirstEigenvalue.Clifford.cliffordEigenvalue n k j l = n ↔
      (j, l) = (1, 0) ∨ (j, l) = (0, 1) :=
  YauFirstEigenvalue.Clifford.clifford_eigenvalue_eq_n_iff n k j l hk hkn h00

example (n k : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    IsLeast {E | ∃ j l : ℕ, (j, l) ≠ (0, 0) ∧ (j, l) ≠ (1, 0) ∧ (j, l) ≠ (0, 1) ∧
      E = YauFirstEigenvalue.Clifford.cliffordEigenvalue n k j l} (2 * (n : ℝ)) :=
  YauFirstEigenvalue.Clifford.clifford_second_eigenvalue n k hk hkn

/-! ### (3) The coordinate upper bound `λ₁ ≤ n`, with Mathlib integrals

Hypotheses: per-coordinate Rayleigh inequalities, `∑ xᵢ² = 1` and `∑ |∇xᵢ|² = n` pointwise. -/
example {X ι : Type*} [MeasurableSpace X] [Fintype ι] (μ : Measure X) [IsFiniteMeasure μ]
    (hvol : μ Set.univ ≠ 0) (n : ℕ) (x g : ι → X → ℝ) (lam : ℝ)
    (hx : ∀ i, Integrable (fun p => x i p ^ 2) μ) (hg : ∀ i, Integrable (g i) μ)
    (hray : ∀ i, lam * ∫ p, x i p ^ 2 ∂μ ≤ ∫ p, g i p ∂μ)
    (hsphere : ∀ p, ∑ i, x i p ^ 2 = 1) (hgrad : ∀ p, ∑ i, g i p = n) : lam ≤ n :=
  YauFirstEigenvalue.Inequalities.coordinate_upper_bound_integral μ hvol n x g lam hx hg hray
    hsphere hgrad

/-! ### (4) Choi–Wang `λ₁ ≥ n/2`

`EmbeddedMinimalHypersurface n` bundles the integrated Reilly inequality on the Frankel-selected
component as a *named field* (`h_reilly_selected`), not an axiom. -/
example (n : ℕ) (M : YauFirstEigenvalue.EmbeddedMinimalHypersurface n) :
    (n : ℝ) / 2 ≤ M.lambda1 :=
  YauFirstEigenvalue.choi_wang_lower_bound n M

/-! ### (5) Any counterexample has Morse index `≥ 6` (abstract Jacobi form) -/
example {E : Type*} [AddCommGroup E] [Module ℝ E] (D M P : LinearMap.BilinForm ℝ E)
    (V : Submodule ℝ E) (N : ℕ) (hN : 1 ≤ N)
    (hRay : ∀ u ∈ V, D u u ≤ 2 * M u u) (hP : ∀ u ∈ V, u ≠ 0 → 0 < P u u)
    (hdim : finrank ℝ V = 5 + N) :
    (6 : ℕ∞) ≤ YauFirstEigenvalue.JacobiIndex.morseIndex (D - 2 • M - P) :=
  YauFirstEigenvalue.JacobiIndex.six_le_index_of_counterexample D M P V N hN hRay hP hdim

/-! ### (6) Simons gap: `|A|² ∈ {0, n}` from the integrated Simons identity -/
example (n : ℕ) (a g : ℝ) (ha : 0 ≤ a) (hg : 0 ≤ g) (hs : g + ((n : ℝ) - a) * a = 0)
    (hp : a ≤ n) : a = 0 ∨ a = n :=
  YauFirstEigenvalue.Inequalities.simons_gap_dichotomy n a g ha hg hs hp

/-! ### (7) Takahashi, spectral half: coordinate eigenfunctions on the unit sphere have `λ = n`

`Δ` is any linear operator killing constants with carré du champ `Γ`; isometry enters only
through `∑ Γ(xᵢ, xᵢ) = n`. -/
example {X ι : Type*} [Fintype ι] [Nonempty X] (Δ : (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (Γ : (X → ℝ) → (X → ℝ) → X → ℝ) (hconst : ∀ c : ℝ, Δ (fun _ => c) = 0)
    (hleib : ∀ f g p, Δ (f * g) p = f p * Δ g p + g p * Δ f p + 2 * Γ f g p)
    (n : ℕ) (x : ι → X → ℝ) (lam : ℝ) (heig : ∀ i p, Δ (x i) p = -lam * x i p)
    (hsphere : ∀ p, ∑ i, x i p ^ 2 = 1) (hgrad : ∀ p, ∑ i, Γ (x i) (x i) p = n) :
    lam = n :=
  YauFirstEigenvalue.Takahashi.eigenvalue_eq_dim Δ Γ hconst hleib n x lam heig hsphere hgrad

/-! ### (8) Rayleigh averaging over coordinates: `λ₁ ≤ n`

`E i = ∫|∇xᵢ|²`, `N i = ∫xᵢ²`; the min-max bound `λ₁ N i ≤ E i` is a hypothesis. -/
example {ι : Type*} [Fintype ι] (E N : ι → ℝ) (n lam1 : ℝ) (hpos : 0 < ∑ i, N i)
    (hsum : ∑ i, E i = n * ∑ i, N i) (hray : ∀ i, lam1 * N i ≤ E i) : lam1 ≤ n :=
  YauFirstEigenvalue.Takahashi.lambda1_le_of_rayleigh E N n lam1 hpos hsum hray

/-! ### (9) Discrete Picone: odd eigenfunctions have eigenvalue `≥ c`

Finite weighted graphs only, not smooth surfaces. `φ` is an odd ground state for the mirror `σ`;
`hdom` controls edges crossing the mirror. Nothing is said about the mirror-even sector. -/
example {V : Type*} [Fintype V] (w : V → V → ℝ) (m φ : V → ℝ) (c : ℝ) (σ : Equiv.Perm V)
    (hw : ∀ x y, w x y = w y x) (hm : ∀ x, 0 < m x) (hσ : ∀ x, σ (σ x) = x)
    (hwσ : ∀ x y, w (σ x) (σ y) = w x y) (hmσ : ∀ x, m (σ x) = m x)
    (hφ : ∀ x, φ (σ x) = -φ x) (hzero : ∀ x, φ x = 0 → σ x = x)
    (hdom : ∀ x y, x ≠ y → 0 < φ x * φ y → w x (σ y) ≤ w x y)
    (hsuper : ∀ x, c * m x * φ x ^ 2 ≤ φ x * ∑ y, w x y * (φ x - φ y))
    (f : V → ℝ) (lam : ℝ) (heig : ∀ x, ∑ y, w x y * (f x - f y) = lam * m x * f x) :
    ((∀ x, f (σ x) = -f x) → (∃ x, f x ≠ 0) → c ≤ lam) ∧ (lam < c → ∀ x, f (σ x) = f x) :=
  have h : YauFirstEigenvalue.Spectral.Picone.IsMirrorGroundState w m c σ φ :=
    ⟨hσ, hwσ, hmσ, hφ, hzero, hdom, hsuper⟩
  ⟨fun ho hne => YauFirstEigenvalue.Spectral.Picone.odd_eigenvalue_ge hw hm h f lam ho hne heig,
    fun hlt => YauFirstEigenvalue.Spectral.Picone.eigenfunction_even hw hm h f lam hlt heig⟩

#print axioms YauFirstEigenvalue.ZengAudit.not_zengInference
#print axioms YauFirstEigenvalue.ZengAudit.rayleigh_limit_upper
#print axioms YauFirstEigenvalue.ZengAudit.zeng_argument_overclaims_on_equator
#print axioms YauFirstEigenvalue.Clifford.yau_clifford
#print axioms YauFirstEigenvalue.Clifford.clifford_eigenvalue_eq_n_iff
#print axioms YauFirstEigenvalue.Clifford.clifford_second_eigenvalue
#print axioms YauFirstEigenvalue.Inequalities.coordinate_upper_bound_integral
#print axioms YauFirstEigenvalue.choi_wang_lower_bound
#print axioms YauFirstEigenvalue.JacobiIndex.six_le_index_of_counterexample
#print axioms YauFirstEigenvalue.Inequalities.simons_gap_dichotomy
#print axioms YauFirstEigenvalue.Takahashi.eigenvalue_eq_dim
#print axioms YauFirstEigenvalue.Takahashi.lambda1_le_of_rayleigh
#print axioms YauFirstEigenvalue.Spectral.Picone.odd_eigenvalue_ge
#print axioms YauFirstEigenvalue.Spectral.Picone.eigenfunction_even
#print axioms YauFirstEigenvalue.Spectral.Picone.eigenfunction_constant
#print axioms YauFirstEigenvalue.Spectral.Picone.path_isMirrorGroundState
