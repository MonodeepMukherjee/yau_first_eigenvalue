module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Tactic

/-!
# Two-sided Hessian (Reilly) identity, its resonance, and what it can and cannot prove

Let `Σⁿ ⊂ Sⁿ⁺¹` be closed, embedded and minimal, with sides `Ω₁, Ω₂`. Let `u` be a
`λ`-eigenfunction on `Σ`, and `-Δ f = μ f` on each side with `f = u` on `Σ`. Choi–Wang use
Reilly's formula on one side with `μ = 0` and drop `∫ |∇²f|²`. Adding both sides instead cancels
the second fundamental form and gives, for every `μ`,

`(2λ - n) W = T + n μ (1 - μ/(n+1)) F`,

where `W = ∑ ∫_Σ u ∂_ν f`, `F = ∑ ∫ f²` and `T = ∑ ∫ |∇²f + (μ/(n+1)) f g|²`
(the trace-free Hessian). At the resonance `μ = n + 1` only the Hessian remains.

* `two_sided_identity`, `resonant_identity`, `lower_bound_of_hessian_gap`: the identity from the
  two Reilly formulas (named hypotheses), and `λ ≥ (n + κ)/2` from `T ≥ κ W`.
* `coordinate_hessian_average`: the coordinates have average one-sided Hessian quotient exactly
  `n`, so one-sided coercivity can never hold with a constant above `n`.
* `coercive_rigidity`, `coercivity_fails_of_defect`: coercivity with constant `n` over all
  densities forces the layer operator `S` to preserve the `n`-eigenspace on coordinates. If it
  does not, the global criterion is false.
* `le_eigenvalue_of_resonant_gap`, `mem_span_of_resonant_gap`: a resonant gap `T > n W` off the
  constants and coordinates gives Yau's conclusion `λ₁ = n` with eigenspace the coordinates.
-/

@[expose] public section

namespace YauFirstEigenvalue.HessianResonance

/-! ### The identity -/

/-- **Two-sided Reilly identity.** `hR₁, hR₂` are Reilly's formula on the two sides (`H = 0`,
`Ric = n`), `hG₁, hG₂` Green's formula, `hD₁, hD₂` split off the trace of the Hessian and `hB`
says that the two sides have opposite normals. -/
theorem two_sided_identity (n lam μ E₁ E₂ F₁ F₂ D₁ D₂ T₁ T₂ B₁ B₂ W₁ W₂ : ℝ)
    (hR₁ : μ ^ 2 * F₁ - D₁ = n * E₁ - 2 * lam * W₁ + B₁)
    (hR₂ : μ ^ 2 * F₂ - D₂ = n * E₂ - 2 * lam * W₂ + B₂)
    (hG₁ : W₁ = E₁ - μ * F₁) (hG₂ : W₂ = E₂ - μ * F₂)
    (hD₁ : D₁ = T₁ + μ ^ 2 * F₁ / (n + 1)) (hD₂ : D₂ = T₂ + μ ^ 2 * F₂ / (n + 1))
    (hB : B₁ + B₂ = 0) (hn : n + 1 ≠ 0) :
    (2 * lam - n) * (W₁ + W₂) = T₁ + T₂ + n * μ * (1 - μ / (n + 1)) * (F₁ + F₂) := by
  have key : n * μ * (1 - μ / (n + 1)) = n * μ - μ ^ 2 + μ ^ 2 / (n + 1) := by
    field_simp
    ring
  rw [key]
  have e₁ : μ ^ 2 * F₁ / (n + 1) = μ ^ 2 / (n + 1) * F₁ := by ring
  have e₂ : μ ^ 2 * F₂ / (n + 1) = μ ^ 2 / (n + 1) * F₂ := by ring
  rw [e₁] at hD₁
  rw [e₂] at hD₂
  linear_combination hR₁ + hR₂ + hB - n * hG₁ - n * hG₂ + hD₁ + hD₂

/-- At `μ = n + 1` the zeroth-order term vanishes: only the trace-free Hessian is left. -/
theorem resonant_identity (n lam W T F : ℝ) (hn : n + 1 ≠ 0)
    (h : (2 * lam - n) * W = T + n * (n + 1) * (1 - (n + 1) / (n + 1)) * F) :
    (2 * lam - n) * W = T := by
  rw [h, div_self hn]
  ring

/-- A Hessian gap `T ≥ κ W` improves Choi–Wang to `λ ≥ (n + κ)/2`. For `κ = 0` this is
Choi–Wang, and `κ = n` is Yau's conjecture. -/
theorem lower_bound_of_hessian_gap (n lam κ W T : ℝ) (hW : 0 < W)
    (hid : (2 * lam - n) * W = T) (hgap : κ * W ≤ T) : (n + κ) / 2 ≤ lam := by
  have h : κ * W ≤ (2 * lam - n) * W := hid ▸ hgap
  linarith [le_of_mul_le_mul_right h hW]

/-- For an eigenfunction the gap with constant `n` is *equivalent* to `n ≤ λ`. -/
theorem hessian_gap_iff (n lam W T : ℝ) (hW : 0 < W) (hid : (2 * lam - n) * W = T) :
    n * W ≤ T ↔ n ≤ lam := by
  rw [← hid, mul_le_mul_iff_left₀ hW]
  constructor <;> intro h <;> linarith

/-! ### The one-sided route is capped at `n` by the coordinates -/

/-- One-sided Reilly for the harmonic extensions of the coordinates (`λ = n`, `μ = 0`) reads
`D i + B i = n E i` with `B i = ∫ A(∇xᵢ, ∇xᵢ)`, and `∑ B i = ∫ tr A = 0` by minimality. So the
Hessian energies average to exactly `n` times the Dirichlet energies. -/
theorem coordinate_hessian_average {ι : Type*} [Fintype ι] (n : ℝ) (D E B : ι → ℝ)
    (hR : ∀ i, D i + B i = n * E i) (hB : ∑ i, B i = 0) : ∑ i, D i = n * ∑ i, E i := by
  rw [Finset.mul_sum, ← Finset.sum_congr rfl fun i _ => hR i, Finset.sum_add_distrib, hB,
    add_zero]

/-- Hence a one-sided coercivity constant `κ` (`κ E ≤ D` for all harmonic `f`) is at most `n`. -/
theorem one_sided_constant_le {ι : Type*} [Fintype ι] (n κ : ℝ) (D E B : ι → ℝ)
    (hR : ∀ i, D i + B i = n * E i) (hB : ∑ i, B i = 0) (hE : 0 < ∑ i, E i)
    (hκ : ∀ i, κ * E i ≤ D i) : κ ≤ n := by
  have h : κ * ∑ i, E i ≤ n * ∑ i, E i := by
    rw [← coordinate_hessian_average n D E B hR hB, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hκ i
  exact le_of_mul_le_mul_right h hE

/-! ### Rigidity: global coercivity at the sharp constant is a closed condition -/

section Rigidity

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- `S φ ψ = ⟨S_μ φ, ψ⟩` is the layer form and `L = -Δ_Σ`. If `S w (L w) ≥ n S w w` for *all*
`w`, and `L x = n x`, then `S x (L w) = n S x w` for all `w`: weakly, `L (S x) = n S x`. -/
theorem coercive_rigidity (S : LinearMap.BilinForm ℝ V) (hS : ∀ v w, S v w = S w v)
    (L : V →ₗ[ℝ] V) (n : ℝ) (x : V) (hx : L x = n • x)
    (hco : ∀ w, n * S w w ≤ S w (L w)) (w : V) : S x (L w) = n * S x w := by
  have hline : ∀ t : ℝ, 0 ≤ (S w (L w) - n * S w w) + t * (S x (L w) - n * S x w) := by
    intro t
    have h := hco (w + t • x)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hx,
      hS w x] at h
    linarith
  by_contra hne
  have hb : S x (L w) - n * S x w ≠ 0 := sub_ne_zero.mpr hne
  have h := hline (-(S w (L w) - n * S w w + 1) / (S x (L w) - n * S x w))
  rw [div_mul_cancel₀ _ hb] at h
  linarith

/-- **Obstruction.** If `S` moves one coordinate out of the `n`-eigenspace, then coercivity with
constant `n` fails, whatever `λ₁` is. -/
theorem coercivity_fails_of_defect (S : LinearMap.BilinForm ℝ V) (hS : ∀ v w, S v w = S w v)
    (L : V →ₗ[ℝ] V) (n : ℝ) (x w : V) (hx : L x = n • x)
    (hdef : S x (L w) ≠ n * S x w) : ∃ v, S v (L v) < n * S v v := by
  by_contra! h
  exact hdef (coercive_rigidity S hS L n x hx h w)

end Rigidity

/-! ### The resonant criterion -/

section Resonant

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open scoped InnerProductSpace

/-- Eigenvectors of a symmetric operator for different eigenvalues are orthogonal. -/
theorem inner_eq_zero_of_eigen (L : H →ₗ[ℝ] H) (hL : L.IsSymmetric) {a b : ℝ} {v w : H}
    (hv : L v = a • v) (hw : L w = b • w) (hab : a ≠ b) : ⟪v, w⟫_ℝ = 0 := by
  have h := hL v w
  rw [hv, hw, real_inner_smul_left, real_inner_smul_right] at h
  have h' : (a - b) * ⟪v, w⟫_ℝ = 0 := by linarith
  exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hab)

/-- **Resonant Hessian gap implies `λ₁ ≥ n`.** `T w = 2 S(w, L w) - n S(w, w)` is the trace-free
Hessian energy at `μ = n + 1`. If `T w > n S(w, w)` for all `w ≠ 0` orthogonal to the constants
`e` and the coordinates `x i`, then every nonzero eigenvalue is at least `n`. -/
theorem le_eigenvalue_of_resonant_gap (L : H →ₗ[ℝ] H) (hL : L.IsSymmetric)
    (S : LinearMap.BilinForm ℝ H) (n : ℝ) (e : H) (x : ι → H) (he : L e = 0)
    (hx : ∀ i, L (x i) = n • x i)
    (hpos : ∀ w, ⟪e, w⟫_ℝ = 0 → (∀ i, ⟪x i, w⟫_ℝ = 0) → 0 ≤ S w w)
    (hgap : ∀ w, w ≠ 0 → ⟪e, w⟫_ℝ = 0 → (∀ i, ⟪x i, w⟫_ℝ = 0) →
      n * S w w < 2 * S w (L w) - n * S w w)
    (lam : ℝ) (w : H) (hw : L w = lam • w) (hw0 : w ≠ 0) (hlam : lam ≠ 0) : n ≤ lam := by
  by_contra! hlt
  have h1 : ⟪e, w⟫_ℝ = 0 :=
    inner_eq_zero_of_eigen L hL (a := 0) (by rw [he, zero_smul]) hw hlam.symm
  have h2 : ∀ i, ⟪x i, w⟫_ℝ = 0 := fun i => inner_eq_zero_of_eigen L hL (hx i) hw hlt.ne'
  have hg := hgap w hw0 h1 h2
  rw [hw, map_smul, smul_eq_mul] at hg
  nlinarith [hpos w h1 h2]

/-- Under the same gap, the `n`-eigenspace is exactly the span of the coordinates. -/
theorem mem_span_of_resonant_gap [Finite ι] (L : H →ₗ[ℝ] H) (hL : L.IsSymmetric)
    (S : LinearMap.BilinForm ℝ H) (n : ℝ) (hn : n ≠ 0) (e : H) (x : ι → H) (he : L e = 0)
    (hx : ∀ i, L (x i) = n • x i)
    (hgap : ∀ w, w ≠ 0 → ⟪e, w⟫_ℝ = 0 → (∀ i, ⟪x i, w⟫_ℝ = 0) →
      n * S w w < 2 * S w (L w) - n * S w w)
    (w : H) (hw : L w = n • w) : w ∈ Submodule.span ℝ (Set.range x) := by
  set K := Submodule.span ℝ (Set.range x) with hK
  have : FiniteDimensional ℝ K := FiniteDimensional.span_of_finite ℝ (Set.finite_range x)
  obtain ⟨y, hy, z, hz, rfl⟩ := K.exists_add_mem_mem_orthogonal w
  have hLy : L y = n • y := by
    have hle : K ≤ LinearMap.ker (L - n • LinearMap.id) := by
      rw [hK, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      simp [hx i]
    have := hle hy
    simpa [sub_eq_zero] using this
  have hLz : L z = n • z := by
    rw [map_add, hLy, smul_add] at hw
    exact add_left_cancel hw
  have hz0 : z = 0 := by
    by_contra hne
    have h1 : ⟪e, z⟫_ℝ = 0 :=
      inner_eq_zero_of_eigen L hL (a := 0) (by rw [he, zero_smul]) hLz hn.symm
    have h2 : ∀ i, ⟪x i, z⟫_ℝ = 0 := fun i =>
      (Submodule.mem_orthogonal K z).mp hz _ (Submodule.subset_span ⟨i, rfl⟩)
    have hg := hgap z hne h1 h2
    rw [hLz, map_smul, smul_eq_mul] at hg
    linarith
  rw [hz0, add_zero]
  exact hy

end Resonant

end YauFirstEigenvalue.HessianResonance
