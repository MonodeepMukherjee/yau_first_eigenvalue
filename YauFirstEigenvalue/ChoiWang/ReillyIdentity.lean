module

public import YauFirstEigenvalue.ChoiWang
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-!
# Reilly's identity in the unit sphere, and Choi–Wang from Stokes' theorem

`ChoiWang` takes the integrated Reilly inequalities as fields, `h_reilly1` and `h_reilly2`. Here
they are proved (`toEmbedded`). Let `Ω ⊂ Sⁿ⁺¹` be a domain with boundary `Σ`, and `f` a function on `Ω`.

**Interior** (`InteriorJet`). In an orthonormal frame, with `fᵢ`, `fᵢⱼ`, `fᵢⱼₖ` the covariant
derivatives of `f`, the field `X = ∇_{∇f}∇f - (Δf)∇f` has divergence
`|∇²f|² - (Δf)² + n |∇f|²` (`div_reilly`). The Ricci term is not assumed: it comes from commuting
derivatives in a space of curvature one (`ricci_comm`).

**Boundary** (`BoundaryJet`). With outer normal `N`, `u = f|_Σ` and `g = ∂_N f`, the Gauss and
Weingarten formulas give `⟨X, N⟩ = ⟨∇g, ∇u⟩ - II(∇u, ∇u) - g Δ_Σ u - H g²` (`flux_reilly`).

**Integration.** `reilly_identity`: Stokes' theorem on `Ω` and on `Σ` gives
`∫_Ω (|∇²f|² - (Δf)² + n |∇f|²) + ∫_Σ (II(∇u, ∇u) + 2 g Δ_Σ u + H g²) = 0`.

**Which hypothesis does what.** `HarmonicFilling` separates the inputs of Choi–Wang:

| kind | fields |
| :-- | :-- |
| geometry of the ambient sphere | `InteriorJet.ricci_comm` |
| geometry of `Σ` in the sphere | `BoundaryJet.gauss`, `BoundaryJet.weingarten` |
| minimality | `minimal` (`H = 0`) |
| analysis: Stokes' theorem, three times | `stokes_reilly`, `stokes_green`, `stokes_boundary` |
| analysis: existence and regularity | `harmonic`, integrability |
| the spectrum | `eigen` (`-Δ_Σ u = lam u`) |

Embeddedness enters once, in `choi_wang_of_fillings`: `Σ` bounds two domains, whose second
fundamental forms are opposite.

**Consequences.** `two_mul_lam_mul_energy` is an identity, not only an inequality:
`2 lam ∫|∇f|² = n ∫|∇f|² + ∫|∇²f|² + ∫_Σ II(∇u, ∇u)`. So `lam ≥ n/2` (`choi_wang_of_fillings`),
the inequality is strict (`half_dim_lt_of_fillings`), and any bound `∫|∇²f|² ≥ δ ∫|∇f|²` improves it
to `(n + δ)/2` (`half_dim_add_le_of_hessian`). The hypotheses are consistent (`exists_fillings`).
-/

@[expose] public section

open MeasureTheory Finset

namespace YauFirstEigenvalue.Reilly

/-! ### Interior -/

/-- Covariant derivatives at a point of a function on the unit sphere `Sⁿ⁺¹`, in an orthonormal
frame. The last index of `d3 i j k` is the last derivative. -/
structure InteriorJet (n : ℕ) where
  /-- the value -/
  val : ℝ
  /-- the gradient -/
  d1 : Fin (n + 1) → ℝ
  /-- the Hessian -/
  d2 : Fin (n + 1) → Fin (n + 1) → ℝ
  /-- the derivative of the Hessian -/
  d3 : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℝ
  symm : ∀ i j, d2 i j = d2 j i
  symm3 : ∀ i j k, d3 i j k = d3 j i k
  /-- commuting the last two derivatives in curvature one -/
  ricci_comm : ∀ i j k, d3 i j k - d3 i k j
    = (if i = k then d1 j else 0) - if i = j then d1 k else 0

namespace InteriorJet

variable {n : ℕ} (J : InteriorJet n)

/-- `Δf` -/
def lap : ℝ := ∑ i, J.d2 i i
/-- `|∇f|²` -/
def gradSq : ℝ := ∑ i, J.d1 i ^ 2
/-- `|∇²f|²` -/
def hessSq : ℝ := ∑ i, ∑ j, J.d2 i j ^ 2

/-- Divergence of `X = ∇_{∇f}∇f - (Δf)∇f`, that is, of `Xᵢ = ∑ⱼ fᵢⱼ fⱼ - (Δf) fᵢ`, by the
product rule. -/
def divReilly : ℝ := ∑ i, ((∑ j, (J.d3 i j i * J.d1 j + J.d2 i j * J.d2 j i))
  - ((∑ j, J.d3 j j i) * J.d1 i + J.lap * J.d2 i i))

/-- Divergence of `f ∇f`, by the product rule. -/
def divGreen : ℝ := ∑ i, (J.d1 i * J.d1 i + J.val * J.d2 i i)

/-- The Ricci identity `∑ᵢ fⱼᵢᵢ = ∂ⱼ Δf + n fⱼ` on the unit sphere of dimension `n + 1`. -/
theorem ricci_trace (j : Fin (n + 1)) : ∑ i, J.d3 j i i = ∑ i, J.d3 i i j + n * J.d1 j := by
  have h : ∀ i, J.d3 j i i = J.d3 i i j + (J.d1 j - if i = j then J.d1 i else 0) := fun i => by
    have := J.ricci_comm i j i
    rw [J.symm3 j i i]
    simp only [ite_true] at this
    linarith
  rw [sum_congr rfl fun i _ => h i, sum_add_distrib, sum_sub_distrib]
  simp
  ring

/-- **Bochner's formula in divergence form**, on the unit sphere of dimension `n + 1`. -/
theorem div_reilly : J.divReilly = J.hessSq - J.lap ^ 2 + n * J.gradSq := by
  have h1 : ∑ i, ∑ j, J.d3 i j i * J.d1 j = ∑ j, (∑ i, J.d3 i i j + n * J.d1 j) * J.d1 j := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← J.ricci_trace, sum_mul]
    exact sum_congr rfl fun i _ => by rw [J.symm3]
  have h2 : ∑ i, ∑ j, J.d2 i j * J.d2 j i = J.hessSq :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [J.symm j i, sq]
  have h3 : ∑ i, J.lap * J.d2 i i = J.lap ^ 2 := by rw [← mul_sum, sq]; rfl
  have h4 : ∑ i, (n : ℝ) * J.d1 i * J.d1 i = n * J.gradSq := by
    rw [gradSq, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  simp only [divReilly, sum_sub_distrib, sum_add_distrib, h1, h2, h3, add_mul, h4]
  ring

theorem div_green : J.divGreen = J.gradSq + J.val * J.lap := by
  simp only [divGreen, sum_add_distrib, gradSq, lap, mul_sum, sq]

theorem gradSq_nonneg : 0 ≤ J.gradSq := sum_nonneg fun _ _ => sq_nonneg _

theorem hessSq_nonneg : 0 ≤ J.hessSq := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

/-- In dimension at least two a function with `∇³f = 0` has `∇f = 0`: the sphere is not flat. -/
theorem d1_eq_zero_of_d3 (hn : 1 ≤ n) (h : ∀ i j k, J.d3 i j k = 0) : ∀ i, J.d1 i = 0 := by
  intro i
  have : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨k, hk⟩ := exists_ne i
  simpa [h, hk] using (J.ricci_comm k i k).symm

end InteriorJet

/-! ### Boundary -/

/-- The jet of `f` at a boundary point: `f` in the frame `e₁, …, eₙ, N`, with `N` the outer normal,
and the derivatives along `Σ` of `u = f|_Σ` and `g = ∂_N f`. `h` is the second fundamental form
`⟨∇_{eₐ} N, e_b⟩`. -/
structure BoundaryJet (n : ℕ) where
  /-- tangential part of the Hessian of `f` -/
  tt : Fin n → Fin n → ℝ
  /-- mixed part of the Hessian of `f` -/
  tN : Fin n → ℝ
  /-- normal part of the Hessian of `f` -/
  NN : ℝ
  /-- the function `u` -/
  u : ℝ
  /-- the gradient of `u` on `Σ`, which is the tangential gradient of `f` -/
  du : Fin n → ℝ
  /-- the Hessian of `u` on `Σ` -/
  d2u : Fin n → Fin n → ℝ
  /-- the normal derivative `g` -/
  g : ℝ
  /-- the gradient of `g` on `Σ` -/
  dg : Fin n → ℝ
  /-- the second fundamental form -/
  h : Fin n → Fin n → ℝ
  /-- Gauss: `∇²f(eₐ, e_b) = ∇²u(eₐ, e_b) + hₐ_b g`. -/
  gauss : ∀ a b, tt a b = d2u a b + h a b * g
  /-- Weingarten: `∇²f(eₐ, N) = ∂ₐ g - ∑_b hₐ_b ∂_b u`. -/
  weingarten : ∀ a, tN a = dg a - ∑ b, h a b * du b

namespace BoundaryJet

variable {n : ℕ} (B : BoundaryJet n)

/-- `Δ_Σ u` -/
def lapU : ℝ := ∑ a, B.d2u a a
/-- the mean curvature `H = tr h` -/
def H : ℝ := ∑ a, B.h a a
/-- `II(∇u, ∇u)` -/
def II : ℝ := ∑ a, ∑ b, B.h a b * B.du a * B.du b
/-- `⟨∇g, ∇u⟩` -/
def dot : ℝ := ∑ a, B.dg a * B.du a

/-- The normal component `⟨X, N⟩ = ∇²f(N, ∇f) - (Δf) ∂_N f` of the Reilly field. -/
def fluxReilly : ℝ := ∑ a, B.tN a * B.du a + B.NN * B.g - (∑ a, B.tt a a + B.NN) * B.g

theorem flux_reilly : B.fluxReilly = B.dot - B.II - B.g * B.lapU - B.H * B.g ^ 2 := by
  have h1 : ∑ a, B.tN a * B.du a = B.dot - B.II := by
    simp only [B.weingarten, sub_mul, sum_sub_distrib, dot, II, sum_mul]
    congr 1
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  have h2 : ∑ a, B.tt a a = B.lapU + B.H * B.g := by
    simp only [B.gauss, sum_add_distrib, lapU, H, sum_mul]
  rw [fluxReilly, h1, h2]
  ring

end BoundaryJet

/-! ### Integration -/

variable {n : ℕ} {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {ω : Measure Ω}
  {σ : Measure S}

/-- **Reilly's identity** in the unit sphere, from Stokes' theorem on `Ω` for the Reilly field and on
`Σ` for `g ∇u`. No minimality, no equation for `f`. -/
theorem reilly_identity (J : Ω → InteriorJet n) (B : S → BoundaryJet n)
    (stokes_reilly : ∫ p, (J p).divReilly ∂ω = ∫ q, (B q).fluxReilly ∂σ)
    (stokes_boundary : ∫ q, ((B q).dot + (B q).g * (B q).lapU) ∂σ = 0)
    (i₁ : Integrable (fun q => (B q).dot) σ) (i₂ : Integrable (fun q => (B q).II) σ)
    (i₃ : Integrable (fun q => (B q).g * (B q).lapU) σ)
    (i₄ : Integrable (fun q => (B q).H * (B q).g ^ 2) σ) :
    ∫ p, ((J p).hessSq - (J p).lap ^ 2 + n * (J p).gradSq) ∂ω
      + (∫ q, (B q).II ∂σ + 2 * ∫ q, (B q).g * (B q).lapU ∂σ + ∫ q, (B q).H * (B q).g ^ 2 ∂σ)
      = 0 := by
  simp only [InteriorJet.div_reilly, BoundaryJet.flux_reilly] at stokes_reilly
  have e : ∫ q, ((B q).dot - (B q).II - (B q).g * (B q).lapU - (B q).H * (B q).g ^ 2) ∂σ
      = ∫ q, (B q).dot ∂σ - ∫ q, (B q).II ∂σ - ∫ q, (B q).g * (B q).lapU ∂σ
        - ∫ q, (B q).H * (B q).g ^ 2 ∂σ :=
    (integral_sub ((i₁.sub i₂).sub i₃) i₄).trans (congrArg (· - _)
      ((integral_sub (i₁.sub i₂) i₃).trans (congrArg (· - _) (integral_sub i₁ i₂))))
  rw [e] at stokes_reilly
  rw [integral_add i₁ i₃] at stokes_boundary
  linarith

/-- A domain `Ω` of the unit sphere with minimal boundary `Σ`, and the harmonic extension `f` to `Ω`
of an eigenfunction `u` of `Σ`. The header of this file sorts the fields into geometry and
analysis. -/
structure HarmonicFilling (n : ℕ) (ω : Measure Ω) (σ : Measure S) (lam : ℝ) where
  /-- the extension -/
  J : Ω → InteriorJet n
  /-- its boundary values -/
  B : S → BoundaryJet n
  harmonic : ∀ p, (J p).lap = 0
  minimal : ∀ q, (B q).H = 0
  eigen : ∀ q, (B q).lapU = -lam * (B q).u
  stokes_reilly : ∫ p, (J p).divReilly ∂ω = ∫ q, (B q).fluxReilly ∂σ
  stokes_green : ∫ p, (J p).divGreen ∂ω = ∫ q, (B q).u * (B q).g ∂σ
  stokes_boundary : ∫ q, ((B q).dot + (B q).g * (B q).lapU) ∂σ = 0
  int_grad : Integrable (fun p => (J p).gradSq) ω
  int_hess : Integrable (fun p => (J p).hessSq) ω
  int_dot : Integrable (fun q => (B q).dot) σ
  int_II : Integrable (fun q => (B q).II) σ
  int_ug : Integrable (fun q => (B q).u * (B q).g) σ
  /-- `f` is not constant -/
  energy_pos : 0 < ∫ p, (J p).gradSq ∂ω

namespace HarmonicFilling

variable {lam : ℝ} (F : HarmonicFilling n ω σ lam)

/-- **Reilly's identity for the harmonic extension of an eigenfunction.** -/
theorem two_mul_lam_mul_energy : 2 * lam * ∫ p, (F.J p).gradSq ∂ω
    = n * ∫ p, (F.J p).gradSq ∂ω + ∫ p, (F.J p).hessSq ∂ω + ∫ q, (F.B q).II ∂σ := by
  have e : ∀ q, (F.B q).g * (F.B q).lapU = -lam * ((F.B q).u * (F.B q).g) := fun q => by
    rw [F.eigen]; ring
  have h := reilly_identity F.J F.B F.stokes_reilly F.stokes_boundary F.int_dot F.int_II
    (by simpa only [e] using F.int_ug.const_mul (-lam)) (by simp [F.minimal])
  have hg := F.stokes_green
  simp only [InteriorJet.div_green, F.harmonic, mul_zero, add_zero] at hg
  simp only [F.harmonic, F.minimal, e, integral_const_mul, zero_mul, integral_zero, add_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at h
  rw [integral_add F.int_hess (F.int_grad.const_mul _), integral_const_mul, ← hg] at h
  linarith

/-- If the boundary term is nonnegative, `∫|∇²f|² ≥ δ ∫|∇f|²` gives `lam ≥ (n + δ)/2`. -/
theorem half_dim_add_le_of_hessian {δ : ℝ} (hII : 0 ≤ ∫ q, (F.B q).II ∂σ)
    (hδ : δ * ∫ p, (F.J p).gradSq ∂ω ≤ ∫ p, (F.J p).hessSq ∂ω) : (n + δ) / 2 ≤ lam := by
  have h := F.two_mul_lam_mul_energy
  have hE := F.energy_pos
  have : (n + δ) * ∫ p, (F.J p).gradSq ∂ω ≤ 2 * lam * ∫ p, (F.J p).gradSq ∂ω := by
    rw [add_mul]; linarith
  linarith [le_of_mul_le_mul_right this hE]

/-- The Hessian of `f` cannot vanish almost everywhere: then `∇³f = 0`, and commuting derivatives on
the sphere gives `∇f = 0`. `reg` says that a Hessian that is zero a.e. has derivative zero a.e.,
which holds because it is continuous. -/
theorem hessian_pos (hn : 1 ≤ n) (reg : (∀ᵐ p ∂ω, ∀ i j, (F.J p).d2 i j = 0) →
    ∀ᵐ p ∂ω, ∀ i j k, (F.J p).d3 i j k = 0) : 0 < ∫ p, (F.J p).hessSq ∂ω := by
  refine lt_of_le_of_ne (integral_nonneg fun p => (F.J p).hessSq_nonneg) fun h0 => ?_
  have h1 := (integral_eq_zero_iff_of_nonneg (fun p => (F.J p).hessSq_nonneg) F.int_hess).1 h0.symm
  have h2 : ∀ᵐ p ∂ω, ∀ i j, (F.J p).d2 i j = 0 := by
    filter_upwards [h1] with p hp i j
    have h3 := (sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg fun j _ =>
      sq_nonneg ((F.J p).d2 i j)).1 hp i (mem_univ i)
    exact pow_eq_zero_iff two_ne_zero |>.1
      ((sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h3 j (mem_univ j))
  have h4 : ∫ p, (F.J p).gradSq ∂ω = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [reg h2] with p hp
    simp [InteriorJet.gradSq, (F.J p).d1_eq_zero_of_d3 hn hp]
  exact F.energy_pos.ne' h4

end HarmonicFilling

section TwoSides

variable {Ω' : Type*} [MeasurableSpace Ω'] {ω' : Measure Ω'} {lam : ℝ}

/-- **Choi–Wang, `lam ≥ n/2`.** `Σ` is embedded, so it bounds two domains, and their second
fundamental forms are opposite (`opposite`). On one side the boundary term is nonnegative. -/
theorem choi_wang_of_fillings (F : HarmonicFilling n ω σ lam) (F' : HarmonicFilling n ω' σ lam)
    (opposite : ∀ q, (F'.B q).II = -(F.B q).II) : (n : ℝ) / 2 ≤ lam := by
  have hop : ∫ q, (F'.B q).II ∂σ = -∫ q, (F.B q).II ∂σ := by
    simp only [opposite, integral_neg]
  rcases le_total 0 (∫ q, (F.B q).II ∂σ) with h | h
  · simpa using F.half_dim_add_le_of_hessian (δ := 0) h
      (by simpa using integral_nonneg fun p => (F.J p).hessSq_nonneg)
  · simpa using F'.half_dim_add_le_of_hessian (δ := 0) (by rw [hop]; linarith)
      (by simpa using integral_nonneg fun p => (F'.J p).hessSq_nonneg)

/-- **The Choi–Wang bound is never attained: `lam > n/2`.** -/
theorem half_dim_lt_of_fillings (hn : 1 ≤ n) (F : HarmonicFilling n ω σ lam)
    (F' : HarmonicFilling n ω' σ lam) (opposite : ∀ q, (F'.B q).II = -(F.B q).II)
    (reg : (∀ᵐ p ∂ω, ∀ i j, (F.J p).d2 i j = 0) → ∀ᵐ p ∂ω, ∀ i j k, (F.J p).d3 i j k = 0)
    (reg' : (∀ᵐ p ∂ω', ∀ i j, (F'.J p).d2 i j = 0) → ∀ᵐ p ∂ω', ∀ i j k, (F'.J p).d3 i j k = 0) :
    (n : ℝ) / 2 < lam := by
  have hop : ∫ q, (F'.B q).II ∂σ = -∫ q, (F.B q).II ∂σ := by
    simp only [opposite, integral_neg]
  rcases le_total 0 (∫ q, (F.B q).II ∂σ) with h | h
  · have h1 := F.two_mul_lam_mul_energy
    have h2 := F.hessian_pos hn reg
    nlinarith [F.energy_pos]
  · have h1 := F'.two_mul_lam_mul_energy
    have h2 := F'.hessian_pos hn reg'
    nlinarith [F'.energy_pos]

/-- Two fillings with opposite second fundamental forms give the data of `ChoiWang`. -/
noncomputable def toEmbedded (F : HarmonicFilling n ω σ lam) (F' : HarmonicFilling n ω' σ lam)
    (opposite : ∀ q, (F'.B q).II = -(F.B q).II) : EmbeddedMinimalHypersurface n where
  lambda1 := lam
  energy1 := ∫ p, (F.J p).gradSq ∂ω
  energy2 := ∫ p, (F'.J p).gradSq ∂ω'
  II_omega1 := ∫ q, (F.B q).II ∂σ
  II_omega2 := ∫ q, (F'.B q).II ∂σ
  h_energy1_pos := F.energy_pos
  h_energy2_pos := F'.energy_pos
  h_opposite_normals := by simp only [opposite, integral_neg, add_neg_cancel]
  h_reilly1 := by
    have h : 0 ≤ ∫ p, (F.J p).hessSq ∂ω := integral_nonneg fun p => (F.J p).hessSq_nonneg
    linarith [F.two_mul_lam_mul_energy]
  h_reilly2 := by
    have h : 0 ≤ ∫ p, (F'.J p).hessSq ∂ω' := integral_nonneg fun p => (F'.J p).hessSq_nonneg
    linarith [F'.two_mul_lam_mul_energy]

/-- **Consistency.** The hypotheses of `choi_wang_of_fillings` can be satisfied, with `lam = n/2`.
This is a model on one point, not a minimal hypersurface: it shows that the theorem is not vacuous,
and that the regularity hypothesis is needed for the strict inequality. -/
theorem exists_fillings (n : ℕ) : ∃ F : HarmonicFilling n (Measure.dirac ()) (Measure.dirac ())
    ((n : ℝ) / 2), ∀ q, (F.B q).II = -(F.B q).II := by
  let J : InteriorJet n :=
    { val := 1
      d1 := Pi.single 0 1
      d2 := fun _ _ => 0
      d3 := fun i j k => -if i = j then (Pi.single 0 1 : Fin (n + 1) → ℝ) k else 0
      symm := fun _ _ => rfl
      symm3 := fun i j k => by simp only [eq_comm]
      ricci_comm := fun i j k => by ring }
  let B : BoundaryJet n :=
    { tt := fun a b => if a = b then -(1 / 2) else 0
      tN := fun _ => 1 / 2
      NN := 0
      u := 1
      du := fun _ => 1
      d2u := fun a b => if a = b then -(1 / 2) else 0
      g := 1
      dg := fun _ => 1 / 2
      h := fun _ _ => 0
      gauss := fun _ _ => by simp
      weingarten := fun _ => by simp }
  have hg : J.gradSq = 1 := by simp [InteriorJet.gradSq, J, Pi.single_apply]
  have hl : J.lap = 0 := by simp [InteriorJet.lap, J]
  have hh : J.hessSq = 0 := by simp [InteriorJet.hessSq, J]
  have hH : B.H = 0 := by simp [BoundaryJet.H, B]
  have hII : B.II = 0 := by simp [BoundaryJet.II, B]
  have hU : B.lapU = -(n / 2) := by simp [BoundaryJet.lapU, B]; ring
  have hd : B.dot = n / 2 := by simp [BoundaryJet.dot, B]; ring
  have hu : B.u = 1 := rfl
  have hB : B.g = 1 := rfl
  exact ⟨{ J := fun _ => J
           B := fun _ => B
           harmonic := fun _ => hl
           minimal := fun _ => hH
           eigen := fun _ => by rw [hU, hu, mul_one]
           stokes_reilly := by
             simp only [InteriorJet.div_reilly, BoundaryJet.flux_reilly, hg, hl, hh, hH, hII, hU,
               hd, hB, integral_dirac]
             ring
           stokes_green := by simp [InteriorJet.div_green, hg, hl, hu, hB]
           stokes_boundary := by simp [hd, hB, hU]
           int_grad := integrable_const _
           int_hess := integrable_const _
           int_dot := integrable_const _
           int_II := integrable_const _
           int_ug := integrable_const _
           energy_pos := by simp [hg] }, fun _ => by simp [hII]⟩

end TwoSides

end YauFirstEigenvalue.Reilly
