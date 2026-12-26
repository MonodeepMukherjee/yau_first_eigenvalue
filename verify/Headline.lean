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
import YauFirstEigenvalue.ChoiWang.ReillyIdentity
import YauFirstEigenvalue.Inequalities.OrbitRayleigh
import YauFirstEigenvalue.Inequalities.RayleighGuard
import YauFirstEigenvalue.Inequalities.SecondVariationDefect
import YauFirstEigenvalue.Inequalities.RayleighCertificate
import YauFirstEigenvalue.Inequalities.ProfileCertificates
import YauFirstEigenvalue.Inequalities.LowDimWindow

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

`E₁`, `E₂` are the Dirichlet energies of the harmonic extensions to the two sides of `Σ`, and `B₁`,
`B₂` the boundary integrals of the second fundamental form. The integrated Reilly inequalities `h₁`
and `h₂` are hypotheses here; (16) proves them from Stokes' theorem. -/
example (n : ℕ) (lam E₁ E₂ B₁ B₂ : ℝ) (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hB : B₁ + B₂ = 0)
    (h₁ : n * E₁ + B₁ ≤ 2 * lam * E₁) (h₂ : n * E₂ + B₂ ≤ 2 * lam * E₂) : (n : ℝ) / 2 ≤ lam :=
  YauFirstEigenvalue.choi_wang_lower_bound n ⟨lam, E₁, E₂, B₁, B₂, hE₁, hE₂, hB, h₁, h₂⟩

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

/-! ### (16) Reilly's identity and Choi–Wang from Stokes' theorem

`InteriorJet`: derivatives of `f` up to order 3 at a point of the unit sphere `Sⁿ⁺¹`, with the Ricci
commutation rule. `BoundaryJet`: `u = f|_Σ`, `g = ∂_N f`, with the Gauss and Weingarten formulas. -/
section Reilly

open YauFirstEigenvalue.Reilly

variable {n : ℕ} {Ω Ω' S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace S]
  {ω : Measure Ω} {ω' : Measure Ω'} {σ : Measure S}

/-- Reilly's identity. The hypotheses are Stokes' theorem on `Ω` and on `Σ`, and integrability. -/
example (J : Ω → InteriorJet n) (B : S → BoundaryJet n)
    (stokes_reilly : ∫ p, (J p).divReilly ∂ω = ∫ q, (B q).fluxReilly ∂σ)
    (stokes_boundary : ∫ q, ((B q).dot + (B q).g * (B q).lapU) ∂σ = 0)
    (i₁ : Integrable (fun q => (B q).dot) σ) (i₂ : Integrable (fun q => (B q).II) σ)
    (i₃ : Integrable (fun q => (B q).g * (B q).lapU) σ)
    (i₄ : Integrable (fun q => (B q).H * (B q).g ^ 2) σ) :
    ∫ p, ((J p).hessSq - (J p).lap ^ 2 + n * (J p).gradSq) ∂ω +
      (∫ q, (B q).II ∂σ + 2 * ∫ q, (B q).g * (B q).lapU ∂σ + ∫ q, (B q).H * (B q).g ^ 2 ∂σ) = 0 := by
  linarith [reilly_identity J B stokes_reilly stokes_boundary i₁ i₂ i₃ i₄]

/-- Choi–Wang, with strict inequality. `HarmonicFilling` lists its inputs by name: harmonicity,
minimality, the eigenvalue equation, Stokes' theorem and integrability. `opposite` is embeddedness,
`reg`, `reg'` the continuity of the Hessian. -/
example (hn : 1 ≤ n) {lam : ℝ} (F : HarmonicFilling n ω σ lam) (F' : HarmonicFilling n ω' σ lam)
    (opposite : ∀ q, (F'.B q).II = -(F.B q).II)
    (reg : (∀ᵐ p ∂ω, ∀ i j, (F.J p).d2 i j = 0) → ∀ᵐ p ∂ω, ∀ i j k, (F.J p).d3 i j k = 0)
    (reg' : (∀ᵐ p ∂ω', ∀ i j, (F'.J p).d2 i j = 0) → ∀ᵐ p ∂ω', ∀ i j k, (F'.J p).d3 i j k = 0) :
    (n : ℝ) / 2 < lam :=
  half_dim_lt_of_fillings hn F F' opposite reg reg'

end Reilly

/-! ### (17) `λ₁ = n` over all test functions, not only separated solutions

`MinimalProfile` is the profile curve, with the fields written out in (12). `OrbitForm m H` is what
is used about the orbits, with `H = L²(orbit)`: the splitting of a function into its mean and parts
of mean zero on each sphere, and the first eigenvalue of the round spheres. `IsTest`: `u` is `C¹` in
the arclength, of finite energy, and constant on a sphere of radius zero. -/
section Rayleigh

open Set YauFirstEigenvalue.CohomogeneityOne
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {m : Fin 3 → ℕ} {L : ℝ}

/-- **Arcs.** The least Rayleigh quotient of a test function of mean zero is `n = 1 + ∑ mᵢ`. -/
example (C : MinimalProfile m L) (O : OrbitForm m H) (k : Fin 3) (hk : m k = 0)
    (h0 : ∏ i, C.γ i 0 ^ m i = 0) (hL : ∏ i, C.γ i L ^ m i = 0)
    (hcross : ∃ c ∈ Ioo 0 L, ∀ s ∈ Ioo 0 c, ∀ t ∈ Ioo c L, C.γ k s * C.γ k t < 0) :
    IsLeast {R : ℝ | ∃ u du : ℝ → H, C.IsTest O u du ∧
      ∫ s in 0..L, (∏ i, C.γ i s ^ m i) * ⟪O.one, u s⟫_ℝ = 0 ∧
      0 < ∫ s in 0..L, (∏ i, C.γ i s ^ m i) * ‖u s‖ ^ 2 ∧
      R = (∫ s in 0..L, (∏ i, C.γ i s ^ m i) * (‖du s‖ ^ 2 + ∑ i, O.D i (u s) / C.γ i s ^ 2)) /
        ∫ s in 0..L, (∏ i, C.γ i s ^ m i) * ‖u s‖ ^ 2} ((1 + ∑ i, m i : ℕ) : ℝ) :=
  C.isLeast_rayleigh_of_arc O hk h0 hL hcross

/-- **The hypertori of Carlotto and Schulz**, `n = 2 p + 1`. `C` is the half `z ≥ 0` of the profile
curve, and `u`, `v` are the test function on this half and on its mirror image. -/
example (p : ℕ) (hp : p ≠ 0) (C : MinimalProfile ![p, p, 0] L) (O : OrbitForm ![p, p, 0] H)
    (hC : C.IsHalfCurve 2) (embedded : InjOn (fun s i => C.γ i s) (Icc 0 L))
    (swap : ∀ s ∈ Icc 0 L, C.γ 0 (L - s) = C.γ 1 s ∧ C.γ 2 (L - s) = C.γ 2 s) :
    IsLeast {R : ℝ | ∃ u du v dv, C.IsTest O u du ∧ C.IsTest O v dv ∧ u 0 = v 0 ∧ u L = v L ∧
      C.mean O u + C.mean O v = 0 ∧ 0 < C.mass u + C.mass v ∧
      R = (C.energy O u du + C.energy O v dv) / (C.mass u + C.mass v)} (2 * p + 1) :=
  C.isLeast_rayleigh_of_exchange hp O hC embedded swap

/-- **From a rational certificate**: `S¹ × S² × S¹ ⊂ S⁵`, with no exchange symmetry. `Encloses`: the
length and the orbit volume lie within the bounds listed in `cert12`. This hypothesis is checked by
interval arithmetic in `scripts/rayleigh_certificate.py`, outside Lean. -/
example (C : MinimalProfile ![1, 2, 0] L) (O : OrbitForm ![1, 2, 0] H) (hC : C.IsHalfCurve 2)
    (hV : YauFirstEigenvalue.RayleighCertificate.cert12.Encloses C.V L) :
    IsLeast {R : ℝ | ∃ u du v dv, C.IsTest O u du ∧ C.IsTest O v dv ∧ u 0 = v 0 ∧ u L = v L ∧
      C.mean O u + C.mean O v = 0 ∧ 0 < C.mass u + C.mass v ∧
      R = (C.energy O u du + C.energy O v dv) / (C.mass u + C.mass v)} 4 :=
  YauFirstEigenvalue.RayleighCertificate.isLeast_rayleigh_cert12 C O hC hV

end Rayleigh

/-! ### (18) Rayleigh quotients with a guard

`TestFunction A`: in the form domain, orthogonal to constants, of positive mass. `A.lambda1` is the
infimum of the quotient `A.R` over them. -/
section Guard

open YauFirstEigenvalue.RayleighGuard

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {A : Problem E}

/-- Quotients that tend to `c` do not make `c` the first eigenvalue. -/
example (t₀ : TestFunction A) (c : ℝ) (h₀ : A.R t₀ < c) (t : ℕ → TestFunction A)
    (h : Tendsto (fun k => A.R (t k)) atTop (𝓝 c)) : A.lambda1 ≠ c :=
  Problem.not_rayleigh_limit_implies_eigenvalue t₀ h₀ t h

/-- What is needed is a bound for every test function. -/
example (t : TestFunction A) : A.lambda1 = A.R t ↔ ∀ s, A.R t ≤ A.R s :=
  Problem.lambda1_eq_iff t

end Guard

/-! ### (19) The second variation of a counterexample -/
section SecondVariation

open YauFirstEigenvalue.SecondVariation

/-- `Q` is the second variation of area, `ν` the normal, `u` an eigenfunction, `b` an orthonormal
basis of the ambient space. Then `∑ₐ Q(⟨ν, bₐ⟩ u) = (λ - n) ∫ u²`, so `λ < n` if and only if this
trace is negative. -/
example {X E ι : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] {n : ℕ} (F : Frame X E n) (b : OrthonormalBasis ι ℝ E)
    {lam : ℝ} (eigen : ∫ p, ∑ i, F.du p i ^ 2 ∂μ = lam * ∫ p, F.u p ^ 2 ∂μ)
    (i₁ : Integrable (fun p => ∑ i, F.du p i ^ 2) μ) (i₂ : Integrable (fun p => F.u p ^ 2) μ)
    (iQ : ∀ a, Integrable (fun p => F.density p (inner ℝ (F.ν p) (b a) * F.u p)
      (dNormal (F.h p) (F.ν p) (F.e p) (F.u p) (F.du p) (b a))) μ)
    (hu : 0 < ∫ p, F.u p ^ 2 ∂μ) :
    ∑ a, F.QNormal μ (b a) = (lam - n) * ∫ p, F.u p ^ 2 ∂μ ∧
      (lam < n ↔ ∑ a, F.QNormal μ (b a) < 0) :=
  ⟨F.trace_normal b eigen i₁ i₂ iQ, F.lam_lt_iff_trace_neg b eigen i₁ i₂ iQ hu⟩

/-- **The count in (5) cannot prove the conjecture**: its hypotheses hold for forms on `ℝ⁶` with an
eigenvalue `1 < 2` and index `6`. -/
example : ∃ D M P : LinearMap.BilinForm ℝ (Fin 6 → ℝ),
    (∃ u, u ≠ 0 ∧ ∀ v, D u v = 1 * M u v) ∧ (∀ u, u ≠ 0 → 0 < M u u) ∧
    (∀ u, D u u ≤ 2 * M u u) ∧ (∀ u, u ≠ 0 → 0 < P u u) ∧
    YauFirstEigenvalue.JacobiIndex.morseIndex (D - 2 • M - P) = 6 :=
  index_constraints_consistent

end SecondVariation

/-! ### (20) Pinching does not raise the bound `n/2`

If `|A|² ≤ κ` makes the Lichnerowicz bound better than `n/2`, then `A = 0`. `a = |A|²`,
`g = |∇A|²`; `simons` is the integrated Simons identity. -/
example {X : Type*} [MeasurableSpace X] {μ : Measure X} (n : ℕ) (hn : 2 ≤ n) (a g : X → ℝ) (κ : ℝ)
    (hg : ∀ p, 0 ≤ g p) (ha0 : ∀ p, 0 ≤ a p) (haκ : ∀ p, a p ≤ κ)
    (better : (n : ℝ) / 2 < (n : ℝ) / (n - 1) * (((n : ℝ) - 1) - κ)) (i₁ : Integrable g μ)
    (i₂ : Integrable (fun p => ((n : ℝ) - a p) * a p) μ)
    (simons : ∫ p, g p ∂μ + ∫ p, ((n : ℝ) - a p) * a p ∂μ = 0) : ∀ᵐ p ∂μ, a p = 0 :=
  YauFirstEigenvalue.LowDimWindow.normSq_ae_zero_of_pinching_helps hn hg ha0 haκ better i₁ i₂ simons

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
#print axioms YauFirstEigenvalue.exists_embeddedMinimalHypersurface
#print axioms YauFirstEigenvalue.Reilly.reilly_identity
#print axioms YauFirstEigenvalue.Reilly.half_dim_lt_of_fillings
#print axioms YauFirstEigenvalue.Reilly.exists_fillings
#print axioms YauFirstEigenvalue.CohomogeneityOne.MinimalProfile.dim_mul_noninvariant_le_energy
#print axioms YauFirstEigenvalue.CohomogeneityOne.MinimalProfile.isLeast_rayleigh_of_arc
#print axioms YauFirstEigenvalue.CohomogeneityOne.MinimalProfile.isLeast_rayleigh_of_exchange
#print axioms YauFirstEigenvalue.RayleighCertificate.isLeast_rayleigh_of_certificate
#print axioms YauFirstEigenvalue.RayleighCertificate.isLeast_rayleigh_cert12
#print axioms YauFirstEigenvalue.RayleighCertificate.isLeast_rayleigh_cert13
#print axioms YauFirstEigenvalue.RayleighCertificate.isLeast_rayleigh_cert25
#print axioms YauFirstEigenvalue.RayleighGuard.Problem.not_rayleigh_limit_implies_eigenvalue
#print axioms YauFirstEigenvalue.RayleighGuard.Problem.lambda1_eq_iff
#print axioms YauFirstEigenvalue.SecondVariation.Frame.trace_normal
#print axioms YauFirstEigenvalue.SecondVariation.Frame.lam_lt_iff_trace_neg
#print axioms YauFirstEigenvalue.SecondVariation.index_constraints_consistent
#print axioms YauFirstEigenvalue.LowDimWindow.normSq_ae_zero_of_pinching_helps
