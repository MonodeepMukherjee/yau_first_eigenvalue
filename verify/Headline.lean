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
import YauFirstEigenvalue.Inequalities.HessianResonance
import YauFirstEigenvalue.Inequalities.ResonantDtN
import YauFirstEigenvalue.Inequalities.NodalBalance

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

/-! ### (9) Two-sided Hessian (Reilly) identity and the resonant criterion

`T` is trace-free Hessian energy, `W` the flux, `F` the `L²` mass. Reilly's and Green's formulas on
each side and opposite normals (`B₁ + B₂ = 0`) are hypotheses. -/
example (n lam μ E₁ E₂ F₁ F₂ D₁ D₂ T₁ T₂ B₁ B₂ W₁ W₂ : ℝ)
    (hR₁ : μ ^ 2 * F₁ - D₁ = n * E₁ - 2 * lam * W₁ + B₁)
    (hR₂ : μ ^ 2 * F₂ - D₂ = n * E₂ - 2 * lam * W₂ + B₂)
    (hG₁ : W₁ = E₁ - μ * F₁) (hG₂ : W₂ = E₂ - μ * F₂)
    (hD₁ : D₁ = T₁ + μ ^ 2 * F₁ / (n + 1)) (hD₂ : D₂ = T₂ + μ ^ 2 * F₂ / (n + 1))
    (hB : B₁ + B₂ = 0) (hn : n + 1 ≠ 0) :
    (2 * lam - n) * (W₁ + W₂) = T₁ + T₂ + n * μ * (1 - μ / (n + 1)) * (F₁ + F₂) :=
  YauFirstEigenvalue.HessianResonance.two_sided_identity n lam μ E₁ E₂ F₁ F₂ D₁ D₂ T₁ T₂ B₁ B₂
    W₁ W₂ hR₁ hR₂ hG₁ hG₂ hD₁ hD₂ hB hn

/-- Obstruction: if the layer form `S` moves a coordinate `x` out of the `n`-eigenspace, global
coercivity with constant `n` is false. -/
example {V : Type*} [AddCommGroup V] [Module ℝ V] (S : LinearMap.BilinForm ℝ V)
    (hS : ∀ v w, S v w = S w v) (L : V →ₗ[ℝ] V) (n : ℝ) (x w : V) (hx : L x = n • x)
    (hdef : S x (L w) ≠ n * S x w) : ∃ v, S v (L v) < n * S v v :=
  YauFirstEigenvalue.HessianResonance.coercivity_fails_of_defect S hS L n x w hx hdef

/-- A resonant Hessian gap off the constants `e` and coordinates `x i` (hypothesis `hgap`, *not*
known in general) gives `n ≤ λ` for every nonzero eigenvalue. -/
example {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (L : H →ₗ[ℝ] H)
    (hL : L.IsSymmetric) (S : LinearMap.BilinForm ℝ H) (n : ℝ) (e : H) (x : ι → H)
    (he : L e = 0) (hx : ∀ i, L (x i) = n • x i)
    (hpos : ∀ w, inner ℝ e w = 0 → (∀ i, inner ℝ (x i) w = 0) → 0 ≤ S w w)
    (hgap : ∀ w, w ≠ 0 → inner ℝ e w = 0 → (∀ i, inner ℝ (x i) w = 0) →
      n * S w w < 2 * S w (L w) - n * S w w)
    (lam : ℝ) (w : H) (hw : L w = lam • w) (hw0 : w ≠ 0) (hlam : lam ≠ 0) : n ≤ lam :=
  YauFirstEigenvalue.HessianResonance.le_eigenvalue_of_resonant_gap L hL S n e x he hx hpos hgap
    lam w hw hw0 hlam

/-! ### (10) Bulk Poincaré inequality with the mean taken over `Σ`

`∫_Σ F = 0` gives `∫|∇F|² ≥ (n+1) ∫F²` on `Sⁿ⁺¹`; equivalently the resonant two-sided
Dirichlet-to-Neumann form is nonnegative on mean-zero functions. Hypotheses: `hsphere` (first
eigenvalue of the sphere), the potential `f` with unit normal jump on `Σ` (`hf`, `hmf`) and its
two-sided Reilly formula (`hReilly`, `hD`, `hT`). -/
example {V : Type*} [AddCommGroup V] [Module ℝ V] (Dir Mass : LinearMap.BilinForm ℝ V)
    (hDir : ∀ v w, Dir v w = Dir w v) (hMass : ∀ v w, Mass v w = Mass w v) (m l : V →ₗ[ℝ] ℝ)
    (n area D T : ℝ) (hn : 0 < n) (hsphere : ∀ v, m v = 0 → (n + 1) * Mass v v ≤ Dir v v)
    (f : V) (hf : ∀ v, Dir f v - (n + 1) * Mass f v = l v)
    (hReilly : (n + 1) ^ 2 * Mass f f - D = n * Dir f f)
    (hD : D = T + (n + 1) * Mass f f) (hT : 0 ≤ T) (harea : 0 < area)
    (hmf : (n + 1) * m f = -area) (v : V) (hv : l v = 0) : (n + 1) * Mass v v ≤ Dir v v :=
  YauFirstEigenvalue.ResonantDtN.bulk_poincare Dir Mass hDir hMass m l n area D T hn hsphere f hf
    hReilly hD hT harea hmf v hv

/-! ### (11) Nodal domains of a counterexample surround the origin

The structure `NodalBalance.NodalDomain` is written out as hypotheses: `N` is open, connected,
`u > 0` on `N`, `N` lies in no great sphere (`hfull`), and Green's identity against the
coordinates holds with a positive boundary measure `σ` (`hσ`, `hgreen`). -/
section Nodal

open scoped InnerProductSpace

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X]

/-- If `λ < n`, then `0` is interior to the convex hull of `x(N)`. -/
example [FiniteDimensional ℝ E] [Nontrivial E] (A σ : Measure X) [A.IsOpenPosMeasure]
    (x : X → E) (n lam : ℝ) (u : X → ℝ) (N : Set X) (hx : Continuous x) (hlam : lam < n)
    (hopen : IsOpen N) (hconn : IsPreconnected N) (hpos : ∀ p ∈ N, 0 < u p)
    (hint : ∀ v, IntegrableOn (fun p => u p * ⟪x p, v⟫_ℝ) N A)
    (hfull : ∀ v : E, v ≠ 0 → ∃ p ∈ N, ⟪x p, v⟫_ℝ ≠ 0) (hσ : ∀ᵐ p ∂σ, p ∈ closure N)
    (hgreen : ∀ v, (n - lam) * ∫ p in N, u p * ⟪x p, v⟫_ℝ ∂A + ∫ p, ⟪x p, v⟫_ℝ ∂σ = 0) :
    (0 : E) ∈ interior (convexHull ℝ (x '' N)) :=
  YauFirstEigenvalue.NodalBalance.NodalDomain.zero_mem_interior
    ⟨hopen, hconn, hpos, hint, hfull, σ, hσ, hgreen⟩ hx hlam

/-- With the two-piece property `htwo` (Ros, for embedded `Σ`), the nodal set surrounds `0`. -/
example [FiniteDimensional ℝ E] [Nontrivial E] (A : Measure X) [A.IsOpenPosMeasure]
    (x : X → E) (n lam : ℝ) (u : X → ℝ) (N₁ N₂ : Set X)
    (h₁ : YauFirstEigenvalue.NodalBalance.NodalDomain A x n lam u N₁)
    (h₂ : YauFirstEigenvalue.NodalBalance.NodalDomain A x n lam (fun p => -u p) N₂)
    (hx : Continuous x) (hu : Continuous u) (hlam : lam < n)
    (htwo : ∀ v : E, v ≠ 0 → IsPreconnected {p | ⟪x p, v⟫_ℝ < 0}) :
    (0 : E) ∈ interior (convexHull ℝ (x '' {p | u p = 0})) :=
  YauFirstEigenvalue.NodalBalance.nodalSet_surrounds h₁ h₂ hx hu hlam htwo

/-- Eigenfunctions with `λ < n` are even under a symmetry `s` fixing the mirror `v^⊥`. -/
example (A : Measure X) [A.IsOpenPosMeasure] (x : X → E) (n lam : ℝ) (u : X → ℝ)
    (V : Submodule ℝ (X → ℝ)) (hx : Continuous x) (hlam : lam < n)
    (hnodal : ∀ w ∈ V, w ≠ 0 → ∃ N,
      YauFirstEigenvalue.NodalBalance.NodalDomain A x n lam w N ∨
      YauFirstEigenvalue.NodalBalance.NodalDomain A x n lam (fun p => -w p) N)
    (v : E) (hv : v ≠ 0) (s : X → X) (hs : ∀ p, s (s p) = p)
    (hfix : ∀ p, ⟪x p, v⟫_ℝ = 0 → s p = p) (hV : ∀ w ∈ V, w ∘ s ∈ V) (hu : u ∈ V) :
    u ∘ s = u :=
  YauFirstEigenvalue.NodalBalance.eigenfunction_reflection_invariant V hx hlam hnodal hv s hs
    hfix hV hu

end Nodal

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
#print axioms YauFirstEigenvalue.HessianResonance.two_sided_identity
#print axioms YauFirstEigenvalue.HessianResonance.coercivity_fails_of_defect
#print axioms YauFirstEigenvalue.HessianResonance.le_eigenvalue_of_resonant_gap
#print axioms YauFirstEigenvalue.ResonantDtN.bulk_poincare
#print axioms YauFirstEigenvalue.NodalBalance.NodalDomain.zero_mem_interior
#print axioms YauFirstEigenvalue.NodalBalance.nodalSet_surrounds
#print axioms YauFirstEigenvalue.NodalBalance.eigenfunction_reflection_invariant
