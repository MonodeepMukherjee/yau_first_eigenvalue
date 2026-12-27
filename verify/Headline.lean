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
import YauFirstEigenvalue.Inequalities.JacobiIndexFlow
import YauFirstEigenvalue.Inequalities.SimonsIdentity
import YauFirstEigenvalue.Submanifold.Takahashi
import YauFirstEigenvalue.Inequalities.HessianResonance
import YauFirstEigenvalue.Inequalities.ResonantDtN
import YauFirstEigenvalue.Inequalities.NodalBalance
import YauFirstEigenvalue.Inequalities.SectionCriterion
import YauFirstEigenvalue.Inequalities.CohomogeneityOne
import YauFirstEigenvalue.Inequalities.ThreeFactor
import YauFirstEigenvalue.Categorical.SymmetryReduction
import YauFirstEigenvalue.Inequalities.PolarBody
import YauFirstEigenvalue.Inequalities.PolyhedralNets
import YauFirstEigenvalue.Inequalities.PoincareBall
import YauFirstEigenvalue.Inequalities.PerfectSymmetry
import YauFirstEigenvalue.Inequalities.GapTransfer
import YauFirstEigenvalue.Inequalities.HessianGap
import YauFirstEigenvalue.Inequalities.GluingGap
import YauFirstEigenvalue.Inequalities.CrossingTerm
import YauFirstEigenvalue.Inequalities.EvenGap
import YauFirstEigenvalue.Inequalities.MirrorObstruction
import YauFirstEigenvalue.Inequalities.OneSidedLimit
import YauFirstEigenvalue.Inequalities.ThicknessBound
import YauFirstEigenvalue.Inequalities.HalfTorusPencil
import YauFirstEigenvalue.Inequalities.SheetNetwork
import YauFirstEigenvalue.Inequalities.StackGap
import YauFirstEigenvalue.Inequalities.LawsonTau
import YauFirstEigenvalue.Inequalities.LawsonTauImmersion
import YauFirstEigenvalue.Inequalities.LawsonTauSharp
import YauFirstEigenvalue.Inequalities.LawsonTauSpectrum
import YauFirstEigenvalue.Inequalities.KillingBalance
import YauFirstEigenvalue.Inequalities.KillingTwoPiece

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

/-! ### (12) Yau's equality for minimal hypersurfaces of cohomogeneity one

`Σⁿ ⊂ Sⁿ⁺¹ ⊂ F₁ ⊕ F₂ ⊕ ℝ`, invariant under `O(F₁) × O(F₂)`. First a lower bound on `Σ` itself, then
`λ₁ = n` for the ordinary differential equations into which its Laplacian separates. -/
section CohomogeneityOne

open Set
open scoped InnerProductSpace

/-- `S` is the hypersurface, `V` the eigenspace of `lam > 0`. `hS`, `hV`: both are preserved by the
reflections in the nonzero vectors of `F₁` and `F₂`. `hsec`: the section `S ∩ v^⊥` is one product
of two spheres. `hnodal`: a nonzero eigenfunction has a nodal domain, with the data written out in
(11); this includes Green's identity. Then `n ≤ lam`. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (S : Set E)
    [MeasurableSpace S] [OpensMeasurableSpace S] (A : Measure S) [A.IsOpenPosMeasure]
    (F₁ F₂ : Submodule ℝ E) (hF : F₁ ⟂ F₂) (n lam : ℝ) (V : Submodule ℝ (S → ℝ))
    (hS : ∀ r : {r : E // r ≠ 0 ∧ (r ∈ F₁ ∨ r ∈ F₂)}, ∀ p ∈ S, (ℝ ∙ r.1)ᗮ.reflection p ∈ S)
    (hV : ∀ r : {r : E // r ≠ 0 ∧ (r ∈ F₁ ∨ r ∈ F₂)}, ∀ w ∈ V,
      (fun p : S => w ⟨(ℝ ∙ r.1)ᗮ.reflection p.1, hS r p.1 p.2⟩) ∈ V)
    (hV0 : V ≠ ⊥) (hnodal : ∀ w ∈ V, w ≠ 0 →
      ∃ N, YauFirstEigenvalue.NodalBalance.NodalDomain A (fun p : S => (p : E)) n lam w N)
    (v : E) (hv : v ≠ 0) (ρ₁ ρ₂ : ℝ) (hsec : ∀ p ∈ S, ⟪p, v⟫_ℝ = 0 →
      ∃ a ∈ F₁, ∃ b ∈ F₂, p = a + b ∧ ‖a‖ = ρ₁ ∧ ‖b‖ = ρ₂) : n ≤ lam :=
  YauFirstEigenvalue.SectionCriterion.dim_le_of_one_orbit hF hS hV hV0 hnodal hv hsec

/-- `U` solves `-(V U')' = (lam - ∑ᵢ lᵢ (lᵢ + mᵢ - 1) / γᵢ²) V U` on `(0, L)`, `V = ∏ᵢ γᵢ^mᵢ`, and
is `C¹` on `[0, L]`: the equation of an eigenfunction `U(s) Y₀ Y₁ Y₂` with spherical harmonics `Yᵢ`
of degree `lᵢ`. -/
def RadialEquation (m l : Fin 3 → ℕ) (L lam : ℝ) (γ : Fin 3 → ℝ → ℝ) (U dU : ℝ → ℝ) : Prop :=
  ContinuousOn U (Icc 0 L) ∧ ContinuousOn dU (Icc 0 L) ∧ (∀ s ∈ Ioo 0 L, HasDerivAt U (dU s) s) ∧
    ∀ s ∈ Ioo 0 L, HasDerivAt (fun x => (∏ i, γ i x ^ m i) * dU x)
      (-((lam - ∑ i, l i * (l i + m i - 1) / γ i s ^ 2) * ((∏ i, γ i s ^ m i) * U s))) s

/-- **Arcs.** `γ` is the unit-speed profile curve, `T` its tangent, `ν` its normal in `S²`
(`frame`), and `T_deriv` is the minimal surface equation. The orbits collapse at both ends
(`left`, `right`), and the height `γ i`, `m i = 0`, changes sign exactly once (`hcross`; true for
embedded arcs by the two-piece property). Then the least positive eigenvalue is `n = 1 + ∑ mᵢ`. -/
example (m : Fin 3 → ℕ) (L : ℝ) (γ T ν : Fin 3 → ℝ → ℝ) (L_pos : 0 < L)
    (γ_cont : ∀ i, ContinuousOn (γ i) (Icc 0 L)) (T_cont : ∀ i, ContinuousOn (T i) (Icc 0 L))
    (pos : ∀ i, m i ≠ 0 → ∀ s ∈ Ioo 0 L, 0 < γ i s)
    (frame : ∀ s ∈ Ioo 0 L, ∀ i j,
      γ i s * γ j s + T i s * T j s + ν i s * ν j s = if i = j then 1 else 0)
    (γ_deriv : ∀ i, ∀ s ∈ Ioo 0 L, HasDerivAt (γ i) (T i s) s)
    (T_deriv : ∀ i, ∀ s ∈ Ioo 0 L,
      HasDerivAt (T i) (-γ i s + (∑ j, m j * ν j s / γ j s) * ν i s) s)
    (left : ∏ i, γ i 0 ^ m i = 0) (right : ∏ i, γ i L ^ m i = 0) (i : Fin 3) (hi : m i = 0)
    (c : ℝ) (hc : c ∈ Ioo 0 L) (hcross : ∀ s ∈ Ioo 0 c, ∀ t ∈ Ioo c L, γ i s * γ i t < 0) :
    IsLeast {lam : ℝ | 0 < lam ∧ ∃ (l : Fin 3 → ℕ) (U dU : ℝ → ℝ), (∀ i, m i = 0 → l i = 0) ∧
      (∃ s ∈ Icc 0 L, U s ≠ 0) ∧ RadialEquation m l L lam γ U dU} ((1 + ∑ i, m i : ℕ) : ℝ) := by
  let C : YauFirstEigenvalue.CohomogeneityOne.MinimalProfile m L :=
    ⟨γ, T, ν, L_pos, γ_cont, T_cont, pos, frame, γ_deriv, T_deriv⟩
  have H := C.isLeast_dim_of_arc left right (Or.inl ⟨i, hi, c, hc, hcross⟩)
  refine ⟨?_, ?_⟩
  · obtain ⟨h, l, U, dU, ⟨h1, h2, h3, h4⟩, hU, hl⟩ := H.1
    exact ⟨h, l, U, dU, hl, hU, h1, h2, h3, h4⟩
  · rintro lam ⟨h, l, U, dU, hl, hU, h1, h2, h3, h4⟩
    exact H.2 ⟨h, l, U, dU, ⟨h1, h2, h3, h4⟩, hU, hl⟩

/-- **The hypertori `S^p × S^p × S¹ ⊂ S^(2p+2)` of Carlotto and Schulz.** `γ = (r₀, r₁, z)` is the
half `z ≥ 0` of a closed embedded profile curve that is symmetric under `z ↦ -z` (`z_left` to
`orth`) and under `r₀ ↔ r₁` (`swap`). An eigenfunction has radial part `U` on this half and `W` on
the mirror image, matched to first order. Then the least positive eigenvalue is `n = 2 p + 1`. The
second conclusion is Perdomo's criterion: the solution `w` of the equation with `λ = n` along the
closed curve, of period `2 L`, with `w = 1`, `w' = 0` at `s = 0`, has `w' > 0` at `s = 2 L`. -/
example (p : ℕ) (hp : p ≠ 0) (L : ℝ) (γ T ν : Fin 3 → ℝ → ℝ) (L_pos : 0 < L)
    (γ_cont : ∀ i, ContinuousOn (γ i) (Icc 0 L)) (T_cont : ∀ i, ContinuousOn (T i) (Icc 0 L))
    (pos : ∀ i, ![p, p, 0] i ≠ 0 → ∀ s ∈ Ioo 0 L, 0 < γ i s)
    (frame : ∀ s ∈ Ioo 0 L, ∀ i j,
      γ i s * γ j s + T i s * T j s + ν i s * ν j s = if i = j then 1 else 0)
    (γ_deriv : ∀ i, ∀ s ∈ Ioo 0 L, HasDerivAt (γ i) (T i s) s)
    (T_deriv : ∀ i, ∀ s ∈ Ioo 0 L,
      HasDerivAt (T i) (-γ i s + (∑ j, (![p, p, 0] j : ℕ) * ν j s / γ j s) * ν i s) s)
    (z_left : γ 2 0 = 0) (z_right : γ 2 L = 0) (z_pos : ∀ s ∈ Ioo 0 L, 0 < γ 2 s)
    (orth : ∀ i, i ≠ 2 → T i 0 = 0 ∧ T i L = 0)
    (embedded : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, (∀ i, γ i s = γ i t) → s = t)
    (swap : ∀ s ∈ Icc 0 L, γ 0 (L - s) = γ 1 s ∧ γ 2 (L - s) = γ 2 s) :
    IsLeast {lam : ℝ | 0 < lam ∧ ∃ (l : Fin 3 → ℕ) (U dU W dW : ℝ → ℝ),
      (∀ i, ![p, p, 0] i = 0 → l i = 0) ∧ (∃ s ∈ Icc 0 L, U s ≠ 0 ∨ W s ≠ 0) ∧
      RadialEquation ![p, p, 0] l L lam γ U dU ∧ RadialEquation ![p, p, 0] l L lam γ W dW ∧
      (U 0 = W 0 ∧ dU 0 = -dW 0) ∧ (U L = W L ∧ dU L = -dW L)} (2 * p + 1) ∧
    ∀ w dw : ℝ → ℝ, RadialEquation ![p, p, 0] 0 L (2 * p + 1) γ w dw →
      RadialEquation ![p, p, 0] 0 L (2 * p + 1) γ (fun s => w (2 * L - s))
        (fun s => -dw (2 * L - s)) → w 0 = 1 → dw 0 = 0 → 0 < dw (2 * L) := by
  let C : YauFirstEigenvalue.CohomogeneityOne.MinimalProfile ![p, p, 0] L :=
    ⟨γ, T, ν, L_pos, γ_cont, T_cont, pos, frame, γ_deriv, T_deriv⟩
  have hC : C.IsHalfCurve 2 := ⟨rfl, z_left, z_right, z_pos, fun i h => (orth i h).1,
    fun i h => (orth i h).2⟩
  have hinj : InjOn (fun s i => C.γ i s) (Icc 0 L) :=
    fun s hs t ht h => embedded s hs t ht (congrFun h)
  have H := C.isLeast_dim_of_exchange hp hC hinj swap
  have hV := YauFirstEigenvalue.CohomogeneityOne.MinimalProfile.V.eq_def C
  refine ⟨⟨?_, ?_⟩, fun w dw ⟨h1, h2, h3, h4⟩ ⟨h5, h6, h7, h8⟩ w0 dw0 =>
    C.deriv_period_pos hp hC hinj swap
      ⟨h1, h2, h3, fun s hs => (h4 s hs).congr_deriv (by simp [C, hV])⟩
      ⟨h5, h6, h7, fun s hs => (h8 s hs).congr_deriv (by simp [C, hV])⟩ w0 dw0⟩
  · obtain ⟨h, l, U, dU, W, dW, ⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7, h8⟩, hL, hR, h0, hl⟩ := H.1
    exact ⟨h, l, U, dU, W, dW, hl, h0, ⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7, h8⟩, hL, hR⟩
  · rintro lam ⟨h, l, U, dU, W, dW, hl, h0, ⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7, h8⟩, hL, hR⟩
    exact H.2 ⟨h, l, U, dU, W, dW, ⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7, h8⟩, hL, hR, h0, hl⟩

end CohomogeneityOne

section ThreeFactor

/-! ### (13) Yau's equality for closed profile curves with two mirror symmetries

`Σⁿ ⊂ S^(3p+2)`, `n = 3p + 1`, invariant under `O(p+1) × O(p+1) × O(p+1)`. Its profile is a closed
unit-speed curve `γ = (r₀, r₁, r₂)` in the octant of `S²`, of period `L`, with orbit volume
`V = r₀^p r₁^p r₂^p`. Suppose the curve is embedded, and that the exchange of the radii `0` and `1`
reverses it about `s = 0`, and the exchange of `0` and `2` reverses it about `s = L / 3`. Then the
least positive eigenvalue of the separated equations is `n`. No coordinate is invariant here, so
`CohomogeneityOne` does not apply. The curves exist numerically for `p ≤ 4`, see
`numerics/three_factor.py`; that existence is not part of this statement. -/
example (p : ℕ) (hp : p ≠ 0) (L : ℝ) (γ T ν : Fin 3 → ℝ → ℝ) (L_pos : 0 < L)
    (pos : ∀ i s, 0 < γ i s)
    (frame : ∀ s i j, γ i s * γ j s + T i s * T j s + ν i s * ν j s = if i = j then 1 else 0)
    (γ_deriv : ∀ i s, HasDerivAt (γ i) (T i s) s)
    (T_deriv : ∀ i s, HasDerivAt (T i) (-γ i s + (∑ j, (p : ℝ) * ν j s / γ j s) * ν i s) s)
    (periodic : ∀ i s, γ i (s + L) = γ i s)
    (embedded : ∀ s t, (∀ i, γ i s = γ i t) → ∃ k : ℤ, t = s + k * L)
    (mirror01 : ∀ k s, γ k (0 - s) = γ (Equiv.swap 0 1 k) (0 + s))
    (mirror02 : ∀ k s, γ k (L / 3 - s) = γ (Equiv.swap 0 2 k) (L / 3 + s)) :
    IsLeast {lam : ℝ | 0 < lam ∧ ∃ (l : Fin 3 → ℕ) (U dU : ℝ → ℝ),
      (∀ s, HasDerivAt U (dU s) s) ∧
      (∀ s, HasDerivAt (fun x => (∏ i, γ i x ^ p) * dU x)
        (-((lam - ∑ i, l i * (l i + p - 1) / γ i s ^ 2) * ((∏ i, γ i s ^ p) * U s))) s) ∧
      (∀ s, U (s + L) = U s) ∧ (∃ s, U s ≠ 0)} (3 * p + 1 : ℝ) := by
  let C : YauFirstEigenvalue.CohomogeneityOne.ClosedProfile (fun _ => p) L :=
    ⟨γ, T, ν, L_pos, fun i _ s => pos i s, frame, γ_deriv, T_deriv, periodic⟩
  have H := C.isLeast_dim_of_permutations hp embedded ⟨rfl, mirror01⟩ ⟨rfl, mirror02⟩
  constructor
  · obtain ⟨hlam, l, U, dU, hU⟩ := H.1
    exact ⟨hlam, l, U, dU, hU.deriv, hU.eqn, hU.periodic, hU.ne_zero⟩
  · rintro lam ⟨hlam, l, U, dU, h1, h2, h3, h4⟩
    exact H.2 ⟨hlam, l, U, dU, ⟨h1, h2, h3, h4, fun i hi => absurd (show p = 0 from hi) hp⟩⟩

end ThreeFactor

/-! ### Categorical layer: sector decomposition and reduction to the invariant sector

`Gap c X`: the spectral object `X` has no eigenvalue `μ ≠ 0` below `c`. Green's identity on
nodal domains is the hypothesis `hnodal`; `ReflectionSymmetry` lists the symmetry inputs. -/
section Categorical

open CategoryTheory YauFirstEigenvalue.Categorical YauFirstEigenvalue.NodalBalance
open scoped InnerProductSpace

example (c : ℝ) (X : Spec) (S : Set (X ⟶ X)) (hS : ∀ σ ∈ S, ∀ v, σ.f.hom (σ.f.hom v) = v) :
    Gap c X ↔ Gap c (sub X _ (fixedSpace_stable X S)) ∧
      ∀ σ ∈ S, Gap c (sub X _ (oddSpace_stable X σ)) :=
  gap_iff_sectors c X S hS

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {A : Measure X} [A.IsOpenPosMeasure] {x : X → E} {n : ℝ} {ι : Type*}
    (V : Submodule ℝ (X → ℝ)) (T : V →ₗ[ℝ] V)
    (r : ι → ReflectionSymmetry x V T) (hx : Continuous x)
    (hnodal : ∀ μ < n, ∀ w : V, T w = μ • w → w ≠ 0 → ∃ N,
      NodalDomain A x n μ w.1 N ∨ NodalDomain A x n μ (fun p => -w.1 p) N) :
    Gap n (of V T) ↔
      Gap n (sub (of V T) _ (fixedSpace_stable (of V T) (Set.range fun i => (r i).toHom))) :=
  gap_iff_gap_invariant V T r hx hnodal

end Categorical

/-! ### Polyhedral layer: pinching, convex shadows, polar body, nets

`Σⁿ ⊂ Sⁿ⁺¹` minimal with symmetry `O(p+1) × O(q+1)`, `p, q ≥ 1`. The profile curve is an arc that
meets the axes transversally at both ends (`ends`) and crosses the equator once (`hcross`; true for
embedded arcs by the two-piece property). -/
section Polyhedral

open Set YauFirstEigenvalue.PolyhedralNets

/-- **Pinching.** The curvature `κ` of the profile curve lies between the orbit curvatures
`-ν₀/γ₀` and `-ν₁/γ₁`. -/
example
    (p q : ℕ) (hp : p ≠ 0) (hq : q ≠ 0) (L : ℝ) (γ T ν : Fin 3 → ℝ → ℝ) (L_pos : 0 < L)
    (γ_cont : ∀ i, ContinuousOn (γ i) (Icc 0 L)) (T_cont : ∀ i, ContinuousOn (T i) (Icc 0 L))
    (pos : ∀ i, ![p, q, 0] i ≠ 0 → ∀ s ∈ Ioo 0 L, 0 < γ i s)
    (frame : ∀ s ∈ Ioo 0 L, ∀ i j,
      γ i s * γ j s + T i s * T j s + ν i s * ν j s = if i = j then 1 else 0)
    (γ_deriv : ∀ i, ∀ s ∈ Ioo 0 L, HasDerivAt (γ i) (T i s) s)
    (T_deriv : ∀ i, ∀ s ∈ Ioo 0 L, HasDerivAt (T i)
      (-γ i s + (∑ j, (![p, q, 0] j : ℕ) * ν j s / γ j s) * ν i s) s)
    (ends : ∀ e ∈ ({0, L} : Set ℝ), γ 2 e ≠ 0 ∧
      ((γ 0 e = 0 ∧ T 0 e ≠ 0 ∧ γ 1 e ≠ 0) ∨ (γ 1 e = 0 ∧ T 1 e ≠ 0 ∧ γ 0 e ≠ 0)))
    (c : ℝ) (hc : c ∈ Ioo 0 L) (hcross : ∀ s ∈ Ioo 0 c, ∀ t ∈ Ioo c L, γ 2 s * γ 2 t < 0) :
    ∀ s ∈ Ioo 0 L,
      ((∑ j, (![p, q, 0] j : ℕ) * ν j s / γ j s) - -ν 0 s / γ 0 s) *
        ((∑ j, (![p, q, 0] j : ℕ) * ν j s / γ j s) - -ν 1 s / γ 1 s) ≤ 0 := by
  let C : YauFirstEigenvalue.CohomogeneityOne.MinimalProfile ![p, q, 0] L :=
    ⟨γ, T, ν, L_pos, γ_cont, T_cont, pos, frame, γ_deriv, T_deriv⟩
  exact C.pinched_of_arc hp hq (ends 0 (by simp)) (ends L (by simp)) ⟨c, hc, hcross⟩

/-- **Two convex shadows.** Both radii are concave functions of the height. -/
example
    (p q : ℕ) (hp : p ≠ 0) (hq : q ≠ 0) (L : ℝ) (γ T ν : Fin 3 → ℝ → ℝ) (L_pos : 0 < L)
    (γ_cont : ∀ i, ContinuousOn (γ i) (Icc 0 L)) (T_cont : ∀ i, ContinuousOn (T i) (Icc 0 L))
    (pos : ∀ i, ![p, q, 0] i ≠ 0 → ∀ s ∈ Ioo 0 L, 0 < γ i s)
    (frame : ∀ s ∈ Ioo 0 L, ∀ i j,
      γ i s * γ j s + T i s * T j s + ν i s * ν j s = if i = j then 1 else 0)
    (γ_deriv : ∀ i, ∀ s ∈ Ioo 0 L, HasDerivAt (γ i) (T i s) s)
    (T_deriv : ∀ i, ∀ s ∈ Ioo 0 L, HasDerivAt (T i)
      (-γ i s + (∑ j, (![p, q, 0] j : ℕ) * ν j s / γ j s) * ν i s) s)
    (ends : ∀ e ∈ ({0, L} : Set ℝ), γ 2 e ≠ 0 ∧
      ((γ 0 e = 0 ∧ T 0 e ≠ 0 ∧ γ 1 e ≠ 0) ∨ (γ 1 e = 0 ∧ T 1 e ≠ 0 ∧ γ 0 e ≠ 0)))
    (c : ℝ) (hc : c ∈ Ioo 0 L) (hcross : ∀ s ∈ Ioo 0 c, ∀ t ∈ Ioo c L, γ 2 s * γ 2 t < 0) :
    ∃ f g : ℝ → ℝ, ConcaveOn ℝ (γ 2 '' Icc 0 L) f ∧ ConcaveOn ℝ (γ 2 '' Icc 0 L) g ∧
      ∀ s ∈ Icc 0 L, γ 0 s = f (γ 2 s) ∧ γ 1 s = g (γ 2 s) := by
  let C : YauFirstEigenvalue.CohomogeneityOne.MinimalProfile ![p, q, 0] L :=
    ⟨γ, T, ν, L_pos, γ_cont, T_cont, pos, frame, γ_deriv, T_deriv⟩
  exact C.convex_shadows hp hq (ends 0 (by simp)) (ends L (by simp)) ⟨c, hc, hcross⟩

/-- **Root polytopes**, in every dimension: vertices `(eᵢ - eⱼ)/√2`, arcs of length `π/3`. The
vertex form is nonnegative on functions of mean zero, and zero exactly on the coordinates. -/
example (N : ℕ) (f : {v : Fin N × Fin N // v.1 ≠ v.2} → ℝ) (hf : ∑ v, f v = 0) :
    0 ≤ (rootNet N).form f ∧
      ((rootNet N).form f = 0 ↔ ∃ a : Fin N → ℝ, ∀ v, f v = a ⬝ᵥ (rootNet N).X v) :=
  rootNet_gap f hf

/-- **Polyhedral Clifford tori**: the `N × M` grid on a torus of radii `x, y` in `S³`. -/
example (N M : ℕ) [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 3 ≤ M) (x y : ℝ)
    (h : x ^ 2 + y ^ 2 = 1) : (duoprismNet N M h).Stationary ∧
      ∀ f : ZMod N × ZMod M → ℝ, ∑ v, f v = 0 → 0 ≤ (duoprismNet N M h).form f :=
  ⟨duoprismNet_stationary h hN hM, duoprismNet_gap h hN hM⟩

/-- **Countermodel**: two triangles in orthogonal planes with all 15 arcs. Stationary for all
weights; one negative direction iff `ω₁ ω₂ ≤ ω₃²`. -/
example (ω₁ ω₂ ω₃ : ℝ) (h₁ : 0 < ω₁) (h₂ : 0 ≤ ω₂) (h₃ : 0 ≤ ω₃) :
    (triangleNet h₁.le h₂ h₃).Stationary ∧
      ((triangleNet h₁.le h₂ h₃).IndexOne ↔ ω₁ * ω₂ ≤ ω₃ ^ 2) :=
  ⟨triangleNet_stationary h₁.le h₂ h₃, triangleNet_indexOne_iff h₁.le h₂ h₃ h₁⟩

end Polyhedral

/-! ### (15) The Poincaré ball and the Poincaré sphere -/

section Poincare

open scoped InnerProductSpace

/-- **Balancing is optimization on the Poincaré ball.** A probability measure on the unit sphere has
barycentre `0` iff the origin maximizes the mean of `log ((1 - |a|²) / |x - a|²)` over `|a| < 1`. -/
example {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace X]
    (m : Measure X) (x : X → E) (h1 : IsProbabilityMeasure m) (h2 : AEStronglyMeasurable x m)
    (h3 : ∀ᵐ p ∂m, ‖x p‖ = 1) :
    (∀ v, ∫ p, ⟪x p, v⟫_ℝ ∂m = 0) ↔
      ∀ a : E, ‖a‖ < 1 → ∫ p, Real.log ((1 - ‖a‖ ^ 2) / ‖x p - a‖ ^ 2) ∂m ≤ 0 :=
  YauFirstEigenvalue.PoincareBall.SphereMeasure.balanced_iff_isMax ⟨h1, h2, h3⟩

/-- **Uniqueness**: another maximum exists only for measures on two antipodal points. -/
example {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace X]
    (m : Measure X) (x : X → E) (h1 : IsProbabilityMeasure m) (h2 : AEStronglyMeasurable x m)
    (h3 : ∀ᵐ p ∂m, ‖x p‖ = 1) (hb : ∀ v, ∫ p, ⟪x p, v⟫_ℝ ∂m = 0) (a : E) (ha : ‖a‖ < 1)
    (h0 : a ≠ 0) (heq : ∫ p, Real.log ((1 - ‖a‖ ^ 2) / ‖x p - a‖ ^ 2) ∂m = 0) :
    ∀ᵐ p ∂m, x p = ‖a‖⁻¹ • a ∨ x p = -(‖a‖⁻¹ • a) :=
  YauFirstEigenvalue.PoincareBall.SphereMeasure.ae_antipodal_of_eq ⟨h1, h2, h3⟩ hb ha h0 heq

/-- **Perfect symmetry groups**: an orthogonal representation without invariant vectors has
dimension at least `3`. -/
example {Γ V : Type*} [Group Γ] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] (hΓ : commutator Γ = ⊤) (ρ : Γ →* (V ≃ₗᵢ[ℝ] V))
    (h0 : ∀ v, (∀ g, ρ g v = v) → v = 0) : 3 ≤ finrank ℝ V :=
  YauFirstEigenvalue.PerfectSymmetry.three_le_finrank_of_no_invariant hΓ ρ h0

/-- The binary icosahedral group `SL(2, 5)` is perfect. -/
example : commutator (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) = ⊤ :=
  YauFirstEigenvalue.PerfectSymmetry.commutator_SL_two_five

/-- **Gap transfer.** `x`: position of a minimal immersion, `w i = ∇xᵢ`, `g = ∇u`. If the section
`u x` obeys the gap `ν` of the sections orthogonal to `x` and to all `S x`, `S` skew, then
`ν - n ≤ lam`. -/
example {ι T X : Type*} [Fintype ι] [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [MeasurableSpace X] (m : Measure X) (x : X → ι → ℝ) (w : X → ι → T) (u : X → ℝ) (g : X → T)
    (n lam ν : ℝ) (h1 : ∀ p, ∑ i, x p i ^ 2 = 1) (h2 : ∀ p, ∑ i, x p i • w p i = 0)
    (h3 : ∀ p, ∑ i, ‖w p i‖ ^ 2 = n) (hu : Integrable (fun p => u p ^ 2) m)
    (hg : Integrable (fun p => ‖g p‖ ^ 2) m) (hmean : ∫ p, u p ∂m = 0)
    (hpos : 0 < ∫ p, u p ^ 2 ∂m) (heig : ∫ p, ‖g p‖ ^ 2 ∂m = lam * ∫ p, u p ^ 2 ∂m)
    (hgap : (∀ (c : ℝ) (S : ι → ι → ℝ), (∀ i j, S i j = -S j i) →
        ∫ p, ∑ i, u p * x p i * (c * x p i + ∑ j, S i j * x p j) ∂m = 0) →
      ν * ∫ p, ∑ i, (u p * x p i) ^ 2 ∂m ≤ ∫ p, ∑ i, ‖x p i • g p + u p • w p i‖ ^ 2 ∂m) :
    ν - n ≤ lam :=
  YauFirstEigenvalue.GapTransfer.transfer m x w u g n lam ν h1 h2 h3 hu hg hmean hpos heig hgap

/-- **Reilly cannot use the gap 168**: all but `0.0046` of `lam - 1` is Hessian defect `T`. -/
example {lam κ B D T : ℝ} (hB : 0 ≤ B) (hQ : 168 * B ≤ D) (hJ : 0 < D - κ * B)
    (h : 2 * lam * (D - κ * B) = 2 * D - 2 / 3 * κ ^ 2 * B + T) :
    lam - 1.0046 ≤ T / (2 * (D - κ * B)) :=
  YauFirstEigenvalue.GapTransfer.reilly_poincare hB hQ hJ h

/-- **What `ν ≥ 4` needs beyond the gap `143`**: exactly the Hessian bound `6 D - 15 B ≤ H`. Reilly's
identity and the gap are hypotheses. -/
example {ν B D H : ℝ} (hD : 0 < D) (gap : 143 * B ≤ D)
    (reilly : 2 * (ν - 1) * (D - 3 * B) = H - 3 * B) : 4 ≤ ν ↔ 6 * D - 15 * B ≤ H :=
  YauFirstEigenvalue.HessianGap.four_le_iff hD gap reilly

end Poincare

/-! ### Lawson's ruled surfaces `τ_{m,k}`: Yau's equality with and without embeddedness

`tau m k x y = (cos mx cos y, sin mx cos y, cos kx sin y, sin kx sin y)`, a minimal torus or Klein
bottle in `S³`, and `w² = m² cos² y + k² sin² y`. `firstEigenvalue m k σ` is `λ₁` of the closed
surface `ℝ² / ⟨(x, y) ↦ (x + π, σ y), (x, y) ↦ (x, y + 2π)⟩` with the metric `w² dx² + dy²`. The
next two examples show the definitions in full. -/

section LawsonTau

open YauFirstEigenvalue.LawsonTau

/-- `Eigenfunction m k σ lam φ` is `-Δ φ = lam φ` on the closed surface, `Δ φ = φ_xx / w² +
(w φ_y)_y / w`, and `firstEigenvalue` is the infimum of the positive eigenvalues. -/
example {m k : ℝ} {σ : ℝ → ℝ} :
    (∀ (lam : ℝ) (φ : ℝ → ℝ → ℝ), Eigenfunction m k σ lam φ ↔
      ContDiff ℝ 2 (fun p : ℝ × ℝ => φ p.1 p.2) ∧
      (∀ x y, φ (x + 2 * Real.pi) y = φ x y) ∧ (∀ x y, φ x (y + 2 * Real.pi) = φ x y) ∧
      (∀ x y, φ (x + Real.pi) (σ y) = φ x y) ∧
      (∀ x y, deriv (fun x => deriv (fun x => φ x y) x) x /
          √(m ^ 2 * Real.cos y ^ 2 + k ^ 2 * Real.sin y ^ 2) ^ 2 +
        deriv (fun y => √(m ^ 2 * Real.cos y ^ 2 + k ^ 2 * Real.sin y ^ 2) *
          deriv (fun y => φ x y) y) y / √(m ^ 2 * Real.cos y ^ 2 + k ^ 2 * Real.sin y ^ 2)
        = -(lam * φ x y)) ∧ ∃ x y, φ x y ≠ 0) ∧
    firstEigenvalue m k σ = sInf {lam | 0 < lam ∧ ∃ φ, Eigenfunction m k σ lam φ} :=
  ⟨fun _ _ => ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h4, h5, h6⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h4, h5, h6⟩⟩, rfl⟩

/-- `σ y` is `-y` for `m` even, `π - y` for `k` even and `y + π` if both are odd. The induced
metric is `w² dx² + dy²`, and for `gcd(m, k) = 1` two points with `sin y cos y ≠ 0` have the same
image exactly if a power of `(x, y) ↦ (x + π, σ y)` identifies them. -/
example {m k : ℕ} (hmk : m.Coprime k) :
    (∀ y, sigma m k y = if Even m then -y else if Even k then Real.pi - y else y + Real.pi) ∧
      (∀ x y, tau m k (x + Real.pi) (sigma m k y) = tau m k x y) ∧
      (∀ x y : ℝ, ∑ i, tauX m k x y i ^ 2 =
          √((m : ℝ) ^ 2 * Real.cos y ^ 2 + (k : ℝ) ^ 2 * Real.sin y ^ 2) ^ 2 ∧
        ∑ i, tauX m k x y i * tauY m k x y i = 0 ∧ ∑ i, tauY m k x y i ^ 2 = 1) ∧
      ∀ x y x' y' : ℝ, Real.cos y ≠ 0 → Real.sin y ≠ 0 →
        (tau m k x' y' = tau m k x y ↔
          ∃ a : ℤ, x' = x + a * Real.pi ∧ Real.cos y' = (-1) ^ (m * a) * Real.cos y ∧
            Real.sin y' = (-1) ^ (k * a) * Real.sin y) :=
  ⟨fun _ => rfl, tau_sigma hmk, tau_metric m k, fun _ _ _ _ hc hs => tau_eq_iff hmk hc hs⟩

/-- **On Lawson's family, `λ₁ = 2` exactly for the embedded surface; otherwise `λ₁ < 1`.**
`2 = n` is the value in Yau's conjecture and `1 = n / 2` the Choi–Wang bound for embedded surfaces.
Embedded means that only identified points have the same image. -/
example {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m) (hmk : m.Coprime k) :
    (firstEigenvalue m k (sigma m k) = 2 ↔
      ∀ x y x' y', tau m k x' y' = tau m k x y → ∃ a : ℤ, x' = x + a * Real.pi ∧
        Real.cos y' = (-1) ^ (m * a) * Real.cos y ∧ Real.sin y' = (-1) ^ (k * a) * Real.sin y) ∧
      (k < m → firstEigenvalue m k (sigma m k) < 1) :=
  ⟨firstEigenvalue_tau_eq_two_iff hk hkm hmk, firstEigenvalue_tau_lt_one hk⟩

/-- **Two-sided bounds** for all `m > k`. With `cosh F = m / k`, `a = ∫₀^{π/2} 1 / w = K / m`,
`b = ∫₀^{π/2} w = m E` and `c = 4 a / b`: `λ₁` is at least
`min (max (4 / m²) (c / (1 + 4 a²))) (tanh F / F)`, for `m ≥ 7` even at least `c / (1 + 4 a²)`. It
is at most `c` and at most the Rayleigh quotient of `e^{iεx} cos y`, `ε = m % 2`. -/
example {m k : ℕ} (hk : 0 < k) (hkm : k < m) {w : ℝ → ℝ} {a b c : ℝ}
    (hw : ∀ y, w y = √((m : ℝ) ^ 2 * Real.cos y ^ 2 + (k : ℝ) ^ 2 * Real.sin y ^ 2))
    (ha : a = ∫ y in 0..Real.pi / 2, 1 / w y) (hb : b = ∫ y in 0..Real.pi / 2, w y)
    (hc : c = 4 * a / b) :
    (∃ F : ℝ, 0 < F ∧ Real.cosh F = m / k ∧
      min (max (4 / (m : ℝ) ^ 2) (c / (1 + 4 * a ^ 2))) (Real.tanh F / F) ≤
        firstEigenvalue m k (sigma m k)) ∧
      (7 ≤ m → c / (1 + 4 * a ^ 2) ≤ firstEigenvalue m k (sigma m k)) ∧
      firstEigenvalue m k (sigma m k) ≤ c ∧
      firstEigenvalue m k (sigma m k) ≤
        (∫ y in 0..2 * Real.pi,
          w y * Real.sin y ^ 2 + ((m % 2 : ℕ) : ℝ) ^ 2 * Real.cos y ^ 2 / w y) /
          ∫ y in 0..2 * Real.pi, w y * Real.cos y ^ 2 := by
  obtain rfl : w = YauFirstEigenvalue.LawsonTau.w m k := funext hw
  subst hc ha hb
  exact ⟨⟨_, angleMax_pos (Nat.cast_pos.2 hk) (Nat.cast_lt.2 hkm),
    cosh_angleMax (Nat.cast_pos.2 hk) (Nat.cast_lt.2 hkm), max_le_firstEigenvalue_tau hk hkm⟩,
    sharp_le_firstEigenvalue_tau hk hkm, firstEigenvalue_tau_le hk hkm.le,
    by simpa only [rayleigh, neg_sq] using firstEigenvalue_tau_le_rayleigh hk hkm⟩

/-- **The cone-angle threshold.** `T_{α,β}` is the torus `(x, y) ~ (x + π, y + π)` with the metric
`w² dx² + dy²`, `w² = α² cos² y + β² sin² y`: an embedded minimal torus in the sphere with constant
curvature `1` and cone angles `2πα`, `2πβ` along two circles. It has `λ₁ ≥ 2` exactly if both cone
angles are at most `2π`, and `λ₁ = 2` exactly if the larger one is `2π`. -/
example {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (2 ≤ firstEigenvalue α β (fun y => y + Real.pi) ↔ α ≤ 1 ∧ β ≤ 1) ∧
      (firstEigenvalue α β (fun y => y + Real.pi) = 2 ↔ max α β = 1) :=
  ⟨two_le_firstEigenvalue_cone_iff hα hβ, firstEigenvalue_cone_eq_two_iff hα hβ⟩

/-- **The small eigenvalues break a symmetry.** `x ↦ x + 2π / m` is the rotation
`(z₁, z₂) ↦ (z₁, e^{2πik/m} z₂)` of order `m`, and `τ_{m,k}` is invariant under it. On the immersed
tori (`m`, `k` odd) every eigenvalue `lam > 0` with an invariant eigenfunction is at least `2`. -/
example {m k : ℕ} (hm : Odd m) (hk : Odd k) (hkm : k ≤ m) {lam : ℝ} {φ : ℝ → ℝ → ℝ}
    (h : Eigenfunction m k (sigma m k) lam φ)
    (hinv : ∀ x y, φ (x + 2 * Real.pi / m) y = φ x y) (hlam : 0 < lam) : 2 ≤ lam :=
  h.two_le_of_invariant hm hk hkm hinv hlam

/-- `f = arsinh (ρ cos y)`, `ρ = √(m² - k²) / k`, solves `-Δ f = tanh f` for the metric of
`τ_{m,k}`: `w f' = -k ρ sin y` and `(w f')' = -w tanh f`. -/
example {m k : ℝ} (hk : 0 < k) (hkm : k < m) (y : ℝ) :
    HasDerivAt (fun y => Real.arsinh (√(m ^ 2 - k ^ 2) / k * Real.cos y))
        (-(k * rho m k * Real.sin y) /
          √(m ^ 2 * Real.cos y ^ 2 + k ^ 2 * Real.sin y ^ 2)) y ∧
      HasDerivAt (fun y => -(k * rho m k * Real.sin y))
        (-(√(m ^ 2 * Real.cos y ^ 2 + k ^ 2 * Real.sin y ^ 2) *
          Real.tanh (Real.arsinh (√(m ^ 2 - k ^ 2) / k * Real.cos y)))) y :=
  ⟨hasDerivAt_coshAngle hk hkm y, hasDerivAt_flux_coshAngle hk hkm y⟩

end LawsonTau

/-- **Force balance decides Yau's equality on pencils of half-tori** `{θ₂ = θ₁ + φ a}`, `w a > 0`
times each, glued along two great circles. `lam` is an eigenvalue if for some sector `j` there are
functions `u a ≠ 0` with `-u'' + j² u = lam u`, continuous and with balanced derivatives at both
circles. The least positive one is `1 + ((2 / π) arccos (|S| / W))²` with `S = ∑ w a e^{i φ a}`. -/
example {ι : Type} [Fintype ι] [Nonempty ι] (w φ : ι → ℝ) (hw : ∀ a, 0 < w a) :
    IsLeast {lam : ℝ | 0 < lam ∧ ∃ (j : ℤ) (u v : ι → ℝ → ℂ),
        ((∀ a y, HasDerivAt (u a) (v a y) y) ∧
          (∀ a y, HasDerivAt (v a) (((j ^ 2 - lam : ℝ) : ℂ) * u a y) y) ∧
          (∃ A, ∀ a, u a 0 = A) ∧
          (∃ B, ∀ a, u a (Real.pi / 2) = B * Complex.exp (j * φ a * Complex.I)) ∧
          ∑ a, w a * v a 0 = 0 ∧
          ∑ a, w a * Complex.exp (-(j * φ a * Complex.I)) * v a (Real.pi / 2) = 0) ∧
        ∃ a y, u a y ≠ 0}
      (1 + (2 / Real.pi * Real.arccos
        (‖∑ a, w a * Complex.exp (((1 : ℤ) : ℂ) * φ a * Complex.I)‖ / ∑ a, w a)) ^ 2) := by
  have h := YauFirstEigenvalue.Pencil.isLeast_pencil (φ := φ) hw
  refine ⟨⟨h.1.1, ?_⟩, fun lam ⟨h0, j, u, v, ⟨h1, h2, h3, h4, h5, h6⟩, hne⟩ =>
    h.2 ⟨h0, j, u, v, ⟨h1, h2, h3, h4, h5, h6⟩, hne⟩⟩
  obtain ⟨j, u, v, hm, hne⟩ := h.1.2
  exact ⟨j, u, v, ⟨hm.deriv, hm.deriv₂, hm.left, hm.right, hm.kirchhoff_left,
    hm.kirchhoff_right⟩, hne⟩

/-- It is Yau's value `2` iff the force `∑ w a e^{i φ a}` vanishes. -/
example {ι : Type} [Fintype ι] [Nonempty ι] (w φ : ι → ℝ) (hw : ∀ a, 0 < w a) :
    1 + (2 / Real.pi * Real.arccos
        (‖∑ a, w a * Complex.exp (((1 : ℤ) : ℂ) * φ a * Complex.I)‖ / ∑ a, w a)) ^ 2 = 2 ↔
      ∑ a, w a * Complex.exp (φ a * Complex.I) = 0 :=
  YauFirstEigenvalue.Pencil.pencil_eq_two_iff hw

/-- **Yau's conjecture as an index identity.** `D`, `M`, `P` are `∫ ∇u·∇v`, `∫ u v`, `∫ |A|² u v`.
`L` (dimension `5 + N`) carries the eigenvalues `≤ 2`; `F` the solutions of `-Δu - 2u = s |A|² u`
with `0 < s < 1`; `H` those with `s ≥ 1`. There is no eigenvalue in `(0, 2)` iff the Morse index,
the largest dimension of a subspace on which `D - 2 M - P` is negative, is `5 + dim F`. -/
example {E : Type*} [AddCommGroup E] [Module ℝ E] (D M P : LinearMap.BilinForm ℝ E)
    (L F H : Submodule ℝ E) (N : ℕ) [FiniteDimensional ℝ L] [FiniteDimensional ℝ F]
    (hL : ∀ u ∈ L, D u u ≤ 2 * M u u) (hP : ∀ u ∈ L, u ≠ 0 → 0 < P u u)
    (hF : ∀ u ∈ F, u ≠ 0 → D u u - 2 * M u u < P u u)
    (hH : ∀ u ∈ H, P u u ≤ D u u - 2 * M u u)
    (horth : ∀ u ∈ L, ∀ v ∈ F, (D - 2 • M - P) u v = 0 ∧ (D - 2 • M - P) v u = 0)
    (hdisj : Disjoint L F) (htop : L ⊔ F ⊔ H = ⊤) (hdim : finrank ℝ L = 5 + N) :
    N = 0 ↔ (⨆ (W : Submodule ℝ E) (_ : ∀ w ∈ W, w ≠ 0 → (D - 2 • M - P) w w < 0),
      (finrank ℝ W : ℕ∞)) = 5 + finrank ℝ F :=
  YauFirstEigenvalue.JacobiIndex.yau_iff_flow D M P L F H N hL hP hF hH horth hdisj htop hdim

/-- **Index plus nullity from above.** If `|A|² ≤ a`, at least `index + nullity` eigenvalues of
`-Δ` are `≤ 2 + a`. -/
example {E : Type*} [AddCommGroup E] [Module ℝ E] (D M P : LinearMap.BilinForm ℝ E)
    (Z N H : Submodule ℝ E) [FiniteDimensional ℝ Z] [FiniteDimensional ℝ N] {a : ℝ}
    (hP : ∀ u, P u u ≤ a * M u u) (hZ : ∀ u ∈ Z, (D - 2 • M - P) u u ≤ 0)
    (hH : ∀ u ∈ H, u ≠ 0 → (2 + a) * M u u < D u u) (hNH : N ⊔ H = ⊤) :
    finrank ℝ Z ≤ finrank ℝ N :=
  YauFirstEigenvalue.JacobiIndex.finrank_nonpos_le_count D M P Z N H hP hZ hH hNH

/-- **Spectral gap of `k` crossing Clifford tori.** An eigenvalue in `(0, 4)` of the `2k` half-tori
at the angles `π a / k`, with continuity and Kirchhoff's law at both circles, is `2`. -/
example (k : ℕ) (hk : 0 < k) (j : ℤ) (lam : ℝ) (u v : Fin (2 * k) → ℝ → ℂ)
    (h1 : ∀ a y, HasDerivAt (u a) (v a y) y)
    (h2 : ∀ a y, HasDerivAt (v a) (((j ^ 2 - lam : ℝ) : ℂ) * u a y) y)
    (h3 : ∃ A, ∀ a, u a 0 = A)
    (h4 : ∃ B, ∀ a, u a (Real.pi / 2)
      = B * Complex.exp (j * ((Real.pi * (a : ℕ) / k : ℝ) : ℂ) * Complex.I))
    (h5 : ∑ a, ((1 : ℝ) : ℂ) * v a 0 = 0)
    (h6 : ∑ a : Fin (2 * k), ((1 : ℝ) : ℂ)
      * Complex.exp (-(j * ((Real.pi * (a : ℕ) / k : ℝ) : ℂ) * Complex.I)) * v a (Real.pi / 2) = 0)
    (hne : ∃ a y, u a y ≠ 0) (h0 : 0 < lam) (hlt : lam < 4) : lam = 2 ∧ (j = 1 ∨ j = -1) :=
  YauFirstEigenvalue.Pencil.clifford_gap k hk ⟨h1, h2, h3, h4, h5, h6⟩ hne h0 hlt

/-- **Spectral gap of stacked Clifford tori.** `N + 1` ordered sheets with couplings `c`, balanced by
`L h = 4 h`: on the Fourier mode `(p, q)` an eigenvalue below `4` is `0` or `2`. -/
example (N : ℕ) (c h : ℕ → ℝ) (h0 : c 0 = 0) (hN : c (N + 1) = 0) (hc : ∀ i < N, 0 < c (i + 1))
    (hh : ∀ i < N, h i < h (i + 1))
    (hbal : ∀ i ≤ N, c i * (h i - h (i - 1)) + c (i + 1) * (h i - h (i + 1)) = 4 * h i)
    (p q : ℤ) (lam : ℝ) (u : ℕ → ℝ)
    (hmode : ∀ i ≤ N, 2 * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) * u i
      + (c i * (u i - u (i - 1)) + c (i + 1) * (u i - u (i + 1))) = lam * u i)
    (hne : ∃ i ≤ N, u i ≠ 0) (hlt : lam < 4) : (lam = 0 ∨ lam = 2) ∧ ∀ i ≤ N, u i = u 0 :=
  YauFirstEigenvalue.Stack.stack_clifford h0 hN hc hh hbal hmode hne hlt

/-- **Networks of sheets.** If balanced heights change sign across at most one junction `{a, b}`,
then `κ` is a lower bound for the energy on functions of mean zero. -/
example {V : Type*} [Fintype V] (c : V → V → ℝ) (h : V → ℝ) (κ : ℝ) (hsymm : ∀ i j, c i j = c j i)
    (hc : ∀ i j, 0 ≤ c i j) (hκ : 0 ≤ κ) (h0 : ∀ i, h i ≠ 0)
    (hbal : ∀ i, ∑ j, c i j * (h i - h j) = κ * h i) (a b : V)
    (hone : ∀ i j, c i j ≠ 0 → h i * h j < 0 → (i = a ∧ j = b) ∨ (i = b ∧ j = a))
    (u : V → ℝ) (hu : ∑ i, u i = 0) :
    κ * ∑ i, u i ^ 2 ≤ (∑ i, ∑ j, c i j * (u i - u j) ^ 2) / 2 :=
  YauFirstEigenvalue.Network.network_gap hsymm hc hκ h0 hbal a b hone hu

/-- **Reilly's formula with crossings**, assembled from Reilly's formula on the regions with its edge
terms `-2 X`, the kinks `2 X` along the crossing set, Green's formula and the trace. -/
example (n μ D H E F P Pac W T X : ℝ) (hn : n + 1 ≠ 0) (reilly : D - H - n * E = -2 * Pac - 2 * X)
    (kinks : P = Pac + 2 * X) (green : E = W + μ * F) (laplace : D = μ ^ 2 * F)
    (trace : H = T + μ ^ 2 * F / (n + 1)) :
    2 * P - n * W = T + n * μ * (1 - μ / (n + 1)) * F + 2 * X :=
  YauFirstEigenvalue.Crossing.reilly_crossing hn reilly kinks green laplace trace

/-- **Choi-Wang with crossings.** The hypothesis `hid` is the identity above for an eigenfunction as
its own density and `μ = 0`; the crossing term `X` is `0` if the surface is embedded. -/
example (n lam W T X : ℝ) (hW : 0 < W) (hT : 0 ≤ T) (hid : (2 * lam - n) * W = T + 2 * X) :
    n / 2 + X / W ≤ lam :=
  YauFirstEigenvalue.Crossing.half_add_le hW hT hid

/-- **When two eigenfunctions break the gap.** Two eigenfunctions with `a = λᵢ - n`, `b = λⱼ - n` and
correlation `ρ` satisfy `T ≥ n W` on their span iff `((a + b) ρ)² ≤ 4 a b`. -/
example (a b ρ : ℝ) (ha : 0 < a) :
    (∀ α β : ℝ, 0 ≤ 2 * a * α ^ 2 + 2 * ((a + b) * ρ) * α * β + 2 * b * β ^ 2) ↔
      ((a + b) * ρ) ^ 2 ≤ 4 * a * b :=
  YauFirstEigenvalue.EvenGap.two_mode_iff ha

open MeasureTheory YauFirstEigenvalue.NodalBalance in
/-- **The Hessian criterion for mirror-symmetric surfaces.** The gap `hgap` is assumed, but only for
densities that are even under the mirrors `s i`; `hinj` is embeddedness. -/
example {E X ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {A : Measure X} [A.IsOpenPosMeasure] {x : X → E}
    {n lam : ℝ} {u : X → ℝ} (V D : Submodule ℝ (X → ℝ)) (hVD : V ≤ D) (hx : Continuous x)
    (hinj : Function.Injective x)
    (hnodal : ∀ w ∈ V, w ≠ 0 → ∃ N, NodalDomain A x n lam w N ∨
      NodalDomain A x n lam (fun p => -w p) N)
    (v : ι → E) (hv : ∀ i, v i ≠ 0) (s : ι → X → X) (hinv : ∀ i p, s i (s i p) = p)
    (hs : ∀ i p, x (s i p) = x p - (2 * inner ℝ (x p) (v i) / inner ℝ (v i) (v i)) • v i)
    (hV : ∀ i, ∀ w ∈ V, w ∘ s i ∈ V) (W T : (X → ℝ) → ℝ)
    (hW : ∀ w ∈ V, w ≠ 0 → 0 < W w) (hid : ∀ w ∈ V, (2 * lam - n) * W w = T w)
    (hgap : ∀ w ∈ D, (∀ i, w ∘ s i = w) → n * W w ≤ T w) (hu : u ∈ V) (hu0 : u ≠ 0) :
    n ≤ lam :=
  YauFirstEigenvalue.EvenGap.dim_le_of_even_gap V D hVD hx hinj hnodal v hv s hinv hs hV W T hW hid
    hgap hu hu0

open YauFirstEigenvalue.MirrorObstruction in
/-- **A mirror exchanges the two Gauss maps** of a surface in `S³ ⊂ ℍ`: the reflection in `q^⊥` sends
the left part `star x * N` to minus the rotated right part `N * star x`. -/
example (q x N : Quaternion ℝ) (hq : star q * q = 1) (hN : inner ℝ x N = 0) :
    (∀ y, mirror q y = y - (2 * inner ℝ y q) • q) ∧
      star (mirror q x) * mirror q N = -(star q * (N * star x) * q) :=
  ⟨mirror_eq hq, left_mirror hq hN⟩

/-- **The core of the thickness bound**: `T ≥ W / (3 L²)` on one normal segment, `a = 1/L`,
`ε = a²`, with the volume factor `1 - M sin²(a x)` of a minimal surface, `M ≤ L²`. -/
example (M a : ℝ) (h g : ℝ → ℝ) (hM : 0 ≤ M) (ha : 0 < a) (ha2 : a ^ 2 ≤ 1 / 2)
    (hMa : M * a ^ 2 ≤ 1) (hd : ∀ x, HasDerivAt h (g x) x) (hg : Continuous g) :
    a ^ 2 / 3 * ∫ x in (0 : ℝ)..1, (1 - M * Real.sin (a * x) ^ 2) * h x ^ 2 ≤
      ∫ x in (0 : ℝ)..1, (1 - M * Real.sin (a * x) ^ 2) * (3 / 2 * g x ^ 2 / a ^ 2
        + 6 / 5 * (1 - x) * (h x * g x) + a ^ 2 * (6 / 5 * (2 * x - x ^ 2)) * h x ^ 2) :=
  YauFirstEigenvalue.Thickness.segment_bound
    (YauFirstEigenvalue.Thickness.weight_sin hM ha
      (by by_contra! h1; linarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h1)]) hMa) hd hg
    (by positivity) ha2

/-- **`λ₁ ≥ 1 + 1 / (6 (1 + Λ²))`** from the bounds `T ≥ W / (3 L²)`, `L² = 1 + Λ²`, on the two
sides (hypotheses `h₁`, `h₂`) and the two-sided Reilly identity `hid`. -/
example (lam L2 W₁ W₂ T₁ T₂ : ℝ) (hL : 0 < L2) (hW : 0 < W₁ + W₂)
    (hid : (2 * lam - 2) * (W₁ + W₂) = T₁ + T₂) (h₁ : 1 / (3 * L2) * W₁ ≤ T₁)
    (h₂ : 1 / (3 * L2) * W₂ ≤ T₂) : 1 + 1 / (6 * L2) ≤ lam :=
  YauFirstEigenvalue.Thickness.one_add_le hL hW hid h₁ h₂

/-- **Thin regions near a great sphere have small `T / W`.** `s` is the distance to `Sⁿ ⊂ Sⁿ⁺¹` and
`g = |∇f|` for the harmonic `f` with `f' = 1 / cosⁿ s`; the left side is `T = ∫ |∇²f|²`. -/
example {X : Type*} [MeasurableSpace X] (m : Measure X) (Ω : Set X) (hΩ : MeasurableSet Ω)
    (s g : X → ℝ) (n : ℕ) {ε : ℝ} (hε : ε < Real.pi / 2) (hs : ∀ x ∈ Ω, |s x| ≤ ε)
    (hT : IntegrableOn (fun x => n * (n + 1) * Real.tan (s x) ^ 2 * g x ^ 2) Ω m)
    (hW : IntegrableOn (fun x => g x ^ 2) Ω m) :
    ∫ x in Ω, n * (n + 1) * Real.tan (s x) ^ 2 * g x ^ 2 ∂m ≤
      n * (n + 1) * Real.tan ε ^ 2 * ∫ x in Ω, g x ^ 2 ∂m :=
  YauFirstEigenvalue.OneSidedLimit.thin_region m Ω hΩ s g n hε hs hT hW

/-! ### Rotations of the sphere: what Killing fields can and cannot show

`u` is the normal part of a rotation, `a = |A|²`. Green's identity (`green`) and the divergence
theorem (`weak`) on the hypersurface are hypotheses. -/
section Killing

open MeasureTheory Set Real
open scoped InnerProductSpace

/-- `∫ (|A|² + n - λ) u f = 0` for every eigenvalue: no hypothesis compares `λ` with `n`. -/
example {X : Type*} [MeasurableSpace X] (μ : Measure X) (u f Lu Lf a : X → ℝ) (n lam : ℝ)
    (jacobi : ∀ p, Lu p + (a p + n) * u p = 0) (eig : ∀ p, Lf p = -lam * f p)
    (green : ∫ p, Lu p * f p ∂μ = ∫ p, u p * Lf p ∂μ)
    (h₁ : Integrable (fun p => Lu p * f p) μ) (h₂ : Integrable (fun p => u p * Lf p) μ) :
    ∫ p, (a p + n - lam) * (u p * f p) ∂μ = 0 :=
  YauFirstEigenvalue.Killing.weighted_orthogonality jacobi eig green h₁ h₂

/-- If `λ < n`, every rotation that moves the nodal domain `N` moves it to both sides. -/
example {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ σ : Measure X) [μ.IsOpenPosMeasure] (u f a : X → ℝ) (n lam : ℝ) (N : Set X)
    (hu : Continuous u) (hopen : IsOpen N) (hf : ∀ p ∈ N, 0 < f p) (ha : ∀ p, 0 ≤ a p)
    (hlam : lam < n) (hσ : ∀ᵐ p ∂σ, p ∈ closure N)
    (hint : IntegrableOn (fun p => (a p + n - lam) * f p * u p) N μ) (hne : ∃ p ∈ N, u p ≠ 0)
    (green : ∫ p in N, (a p + n - lam) * f p * u p ∂μ + ∫ p, u p ∂σ = 0) :
    (∃ p ∈ N, u p < 0) ∧ ∃ p ∈ N, 0 < u p :=
  YauFirstEigenvalue.Killing.killing_changes_sign hu hopen hf ha hlam hσ hint hne green

/-- The Gauss bivector `G = x ∧ ν` of a nodal domain surrounds the origin if `λ < n`. -/
example {W X : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [Nontrivial W] [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ σ : Measure X) [μ.IsOpenPosMeasure] (G : X → W) (f a : X → ℝ) (n lam : ℝ) (N : Set X)
    (hG : Continuous G) (hopen : IsOpen N) (hconn : IsPreconnected N) (hf : ∀ p ∈ N, 0 < f p)
    (ha : ∀ p, 0 ≤ a p) (hlam : lam < n) (hσ : ∀ᵐ p ∂σ, p ∈ closure N)
    (hint : ∀ A, IntegrableOn (fun p => (a p + n - lam) * f p * ⟪G p, A⟫_ℝ) N μ)
    (hfull : ∀ A : W, A ≠ 0 → ∃ p ∈ N, ⟪G p, A⟫_ℝ ≠ 0)
    (green : ∀ A, ∫ p in N, (a p + n - lam) * f p * ⟪G p, A⟫_ℝ ∂μ + ∫ p, ⟪G p, A⟫_ℝ ∂σ = 0) :
    (0 : W) ∈ interior (convexHull ℝ (G '' N)) :=
  YauFirstEigenvalue.Killing.gauss_balanced hG hopen hconn hf ha hlam hσ hint hfull green

/-- Fourier mode `k ≥ 1` of a plane rotation: `λ ≥ n + k² - 1`. -/
example {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace X]
    (μ : Measure X) (φ r T : X → ℝ) (dφ dr : X → E) (n k : ℝ) (hT : ∀ᵐ p ∂μ, 1 ≤ T p)
    (hk : 1 ≤ k ^ 2)
    (weak : ∫ p, (2 * (φ p / r p) * ⟪dφ p, dr p⟫_ℝ - (φ p / r p) ^ 2 * ‖dr p‖ ^ 2) ∂μ =
      ∫ p, (n - T p) * φ p ^ 2 ∂μ)
    (h₀ : Integrable (fun p => φ p ^ 2) μ) (h₁ : Integrable (fun p => T p * φ p ^ 2) μ)
    (h₂ : Integrable (fun p => ‖dφ p‖ ^ 2) μ)
    (h₃ : Integrable (fun p => 2 * (φ p / r p) * ⟪dφ p, dr p⟫_ℝ -
      (φ p / r p) ^ 2 * ‖dr p‖ ^ 2) μ) :
    (n + k ^ 2 - 1) * ∫ p, φ p ^ 2 ∂μ ≤ ∫ p, (‖dφ p‖ ^ 2 + k ^ 2 * (T p * φ p ^ 2)) ∂μ :=
  YauFirstEigenvalue.Killing.sector_lower_bound hT hk weak h₀ h₁ h₂ h₃

/-- On the double cover of the Clifford torus, `cos (α / 2)` has eigenvalue `1/2` and satisfies
every orthogonality relation. No hypotheses. -/
example (c₀ c₁ c₂ c₃ : ℝ) :
    ∫ β in (0 : ℝ)..(2 * π), ∫ α in (0 : ℝ)..(4 * π), (2 + 2 - 1 / 2) *
      ((c₀ * cos α * cos β + c₁ * cos α * sin β + c₂ * sin α * cos β + c₃ * sin α * sin β) *
        cos (α / 2)) = 0 :=
  YauFirstEigenvalue.Killing.cover_no_go c₀ c₁ c₂ c₃

/-- **One rotation decides.** `N₁`, `N₂`: nodal domains of `f` and `-f`, with Green's identity
against the normal part `u` of one rotation. If `f` is constant on `{u = 0}`, then `n ≤ λ`. -/
example {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ σ₁ σ₂ : Measure X) [μ.IsOpenPosMeasure] (u f a : X → ℝ) (n lam : ℝ) (N₁ N₂ : Set X)
    (hu : Continuous u) (ha : ∀ p, 0 ≤ a p) (o₁ : IsOpen N₁) (o₂ : IsOpen N₂)
    (c₁ : IsPreconnected N₁) (c₂ : IsPreconnected N₂)
    (p₁ : ∀ p ∈ N₁, 0 < f p) (p₂ : ∀ p ∈ N₂, 0 < -f p)
    (i₁ : IntegrableOn (fun p => (a p + n - lam) * f p * u p) N₁ μ)
    (i₂ : IntegrableOn (fun p => (a p + n - lam) * -f p * u p) N₂ μ)
    (m₁ : ∃ p ∈ N₁, u p ≠ 0) (m₂ : ∃ p ∈ N₂, u p ≠ 0)
    (s₁ : ∀ᵐ p ∂σ₁, p ∈ closure N₁) (s₂ : ∀ᵐ p ∂σ₂, p ∈ closure N₂)
    (g₁ : ∫ p in N₁, (a p + n - lam) * f p * u p ∂μ + ∫ p, u p ∂σ₁ = 0)
    (g₂ : ∫ p in N₂, (a p + n - lam) * -f p * u p ∂μ + ∫ p, u p ∂σ₂ = 0)
    (hconst : ∀ p q, u p = 0 → u q = 0 → f p = f q) : n ≤ lam :=
  YauFirstEigenvalue.Killing.dim_le_of_const_on_axis ⟨o₁, c₁, p₁, i₁, m₁, σ₁, s₁, g₁⟩
    ⟨o₂, c₂, p₂, i₂, m₂, σ₂, s₂, g₂⟩ hu ha hconst

/-- If also every rotation has connected sides (`hrot`, not a theorem for embedded surfaces), the
Gauss bivector of the nodal *set* surrounds the origin. -/
example {W X : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [Nontrivial W] [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [μ.IsOpenPosMeasure] (G : X → W) (f a : X → ℝ) (n lam : ℝ) (N₁ N₂ : Set X)
    (hG : Continuous G) (hf : Continuous f) (ha : ∀ p, 0 ≤ a p) (hlam : lam < n)
    (h₁ : ∀ A : W, A ≠ 0 → YauFirstEigenvalue.Killing.RotationDomain μ a
      (fun p => ⟪G p, A⟫_ℝ) n lam f N₁)
    (h₂ : ∀ A : W, A ≠ 0 → YauFirstEigenvalue.Killing.RotationDomain μ a
      (fun p => ⟪G p, A⟫_ℝ) n lam (fun p => -f p) N₂)
    (hrot : ∀ A : W, A ≠ 0 → IsPreconnected {p | 0 < ⟪G p, A⟫_ℝ}) :
    (0 : W) ∈ interior (convexHull ℝ (G '' {p | f p = 0})) :=
  YauFirstEigenvalue.Killing.gauss_nodalSet_surrounds hG hf ha hlam h₁ h₂ hrot

end Killing

/-- **No universal constant on one side**: regions in slabs of width `ε i → 0` around a great sphere
(the doubled great spheres of Kapouleas have such a side) exclude `T ≥ c W` with `c > 0`. -/
example (n : ℕ) (T W ε : ℕ → ℝ) (hε : Filter.Tendsto ε Filter.atTop (nhds 0))
    (hW : ∀ i, 0 < W i) (thin : ∀ i, T i ≤ n * (n + 1) * Real.tan (ε i) ^ 2 * W i) {c : ℝ}
    (hc : ∀ i, c * W i ≤ T i) : c ≤ 0 :=
  YauFirstEigenvalue.OneSidedLimit.no_universal_constant n T W ε hε hW thin hc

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
#print axioms YauFirstEigenvalue.SectionCriterion.dim_le_of_one_orbit
#print axioms YauFirstEigenvalue.SectionCriterion.dim_le_of_exchange
#print axioms YauFirstEigenvalue.CohomogeneityOne.MinimalProfile.isLeast_dim_of_arc
#print axioms YauFirstEigenvalue.CohomogeneityOne.MinimalProfile.isLeast_dim_of_double
#print axioms YauFirstEigenvalue.CohomogeneityOne.MinimalProfile.isLeast_dim_of_exchange
#print axioms YauFirstEigenvalue.CohomogeneityOne.MinimalProfile.deriv_period_pos
#print axioms YauFirstEigenvalue.CohomogeneityOne.ClosedProfile.isLeast_dim_of_permutations
#print axioms YauFirstEigenvalue.Categorical.gap_iff_sectors
#print axioms YauFirstEigenvalue.Categorical.gap_iff_gap_invariant
#print axioms YauFirstEigenvalue.CohomogeneityOne.MinimalProfile.pinched_of_arc
#print axioms YauFirstEigenvalue.CohomogeneityOne.MinimalProfile.convex_shadows
#print axioms YauFirstEigenvalue.CohomogeneityOne.MinimalProfile.exists_polar_body
#print axioms YauFirstEigenvalue.PolyhedralNets.rootNet_gap
#print axioms YauFirstEigenvalue.PolyhedralNets.duoprismNet_gap
#print axioms YauFirstEigenvalue.PolyhedralNets.triangleNet_indexOne_iff
#print axioms YauFirstEigenvalue.CohomogeneityOne.MinimalProfile.clifford_hypotheses
#print axioms YauFirstEigenvalue.PoincareBall.SphereMeasure.balanced_iff_isMax
#print axioms YauFirstEigenvalue.PoincareBall.SphereMeasure.ae_antipodal_of_eq
#print axioms YauFirstEigenvalue.PerfectSymmetry.three_le_finrank_of_no_invariant
#print axioms YauFirstEigenvalue.PerfectSymmetry.commutator_SL_two_five
#print axioms YauFirstEigenvalue.GapTransfer.transfer
#print axioms YauFirstEigenvalue.GapTransfer.reilly_poincare
#print axioms YauFirstEigenvalue.HessianGap.four_le_iff
#print axioms YauFirstEigenvalue.LawsonTau.hasDerivAt_flux_coshAngle
#print axioms YauFirstEigenvalue.LawsonTau.hasDerivAt_flux_sinAngle
#print axioms YauFirstEigenvalue.LawsonTau.hasDerivAt_jacFlux
#print axioms YauFirstEigenvalue.LawsonTau.tau_metric
#print axioms YauFirstEigenvalue.LawsonTau.tau_eq_iff
#print axioms YauFirstEigenvalue.LawsonTau.tauEmbedded_iff
#print axioms YauFirstEigenvalue.LawsonTau.mode_cos
#print axioms YauFirstEigenvalue.LawsonTau.mode_sin
#print axioms YauFirstEigenvalue.LawsonTau.Eigenfunction.exists_mode
#print axioms YauFirstEigenvalue.LawsonTau.Mode.eigenfunction
#print axioms YauFirstEigenvalue.LawsonTau.exists_mode_of_rayleigh
#print axioms YauFirstEigenvalue.LawsonTau.exists_mode_sharp
#print axioms YauFirstEigenvalue.LawsonTau.firstEigenvalue_tau_eq_two_iff
#print axioms YauFirstEigenvalue.LawsonTau.firstEigenvalue_tau_lt_one
#print axioms YauFirstEigenvalue.LawsonTau.le_firstEigenvalue_tau
#print axioms YauFirstEigenvalue.LawsonTau.max_le_firstEigenvalue_tau
#print axioms YauFirstEigenvalue.LawsonTau.firstEigenvalue_tau_le
#print axioms YauFirstEigenvalue.LawsonTau.firstEigenvalue_tau_le_rayleigh
#print axioms YauFirstEigenvalue.LawsonTau.sharp_le_firstEigenvalue_tau
#print axioms YauFirstEigenvalue.LawsonTau.quarterInv_le
#print axioms YauFirstEigenvalue.LawsonTau.two_le_firstEigenvalue_cone_iff
#print axioms YauFirstEigenvalue.LawsonTau.firstEigenvalue_cone_eq_two_iff
#print axioms YauFirstEigenvalue.LawsonTau.le_firstEigenvalue_cone
#print axioms YauFirstEigenvalue.LawsonTau.Eigenfunction.two_le_of_invariant
#print axioms YauFirstEigenvalue.Pencil.isLeast_pencil
#print axioms YauFirstEigenvalue.Pencil.pencil_eq_two_iff
#print axioms YauFirstEigenvalue.Pencil.lamOne_clifford
#print axioms YauFirstEigenvalue.JacobiIndex.yau_iff_flow
#print axioms YauFirstEigenvalue.JacobiIndex.finrank_low_le_index
#print axioms YauFirstEigenvalue.JacobiIndex.eigenvalue_gt_of_jacobi
#print axioms YauFirstEigenvalue.JacobiIndex.finrank_nonpos_le_count
#print axioms YauFirstEigenvalue.Pencil.clifford_gap
#print axioms YauFirstEigenvalue.Pencil.Mode.eq_coordinates
#print axioms YauFirstEigenvalue.Pencil.eventually_first_eigenvalue_eq_two
#print axioms YauFirstEigenvalue.Stack.chain_gap
#print axioms YauFirstEigenvalue.Stack.stack_clifford
#print axioms YauFirstEigenvalue.Stack.unordered_stack
#print axioms YauFirstEigenvalue.Network.network_gap
#print axioms YauFirstEigenvalue.Crossing.half_add_le
#print axioms YauFirstEigenvalue.Crossing.reilly_crossing
#print axioms YauFirstEigenvalue.EvenGap.two_mode_iff
#print axioms YauFirstEigenvalue.EvenGap.dim_le_of_even_gap
#print axioms YauFirstEigenvalue.MirrorObstruction.left_mirror
#print axioms YauFirstEigenvalue.Thickness.segment_bound
#print axioms YauFirstEigenvalue.Thickness.one_add_le
#print axioms YauFirstEigenvalue.OneSidedLimit.thin_region
#print axioms YauFirstEigenvalue.OneSidedLimit.no_universal_constant
#print axioms YauFirstEigenvalue.Killing.weighted_orthogonality
#print axioms YauFirstEigenvalue.Killing.killing_changes_sign
#print axioms YauFirstEigenvalue.Killing.gauss_balanced
#print axioms YauFirstEigenvalue.Killing.commutator_pairing
#print axioms YauFirstEigenvalue.Killing.sector_lower_bound
#print axioms YauFirstEigenvalue.Killing.cover_no_go
#print axioms YauFirstEigenvalue.Killing.dim_le_of_const_on_axis
#print axioms YauFirstEigenvalue.Killing.zero_set_meets_side
#print axioms YauFirstEigenvalue.Killing.zero_set_meets_both
#print axioms YauFirstEigenvalue.Killing.gauss_nodalSet_surrounds
