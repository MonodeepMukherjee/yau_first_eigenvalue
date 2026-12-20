module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import YauFirstEigenvalue.ZetaNoncommutative.SpectralZetaDeterminant

@[expose] public section

/-!
# Algebraic Connes spectral triple on a minimal hypersurface (conditional)

Data `(C^∞(Σ), L²(S), D)` for `Σⁿ ⊂ Sⁿ⁺¹` minimal, with ambient coordinates `x_a`,
`a = 0,…,n+1`. Facts encoded as structure fields (not proved here):

* Clifford commutator `[D, x_a] = c(∇ᵀ x_a)` so `‖[D,x_a]‖² = |∇ᵀ x_a|²` (`h_comm`);
* `Σ_a |∇ᵀ x_a|² = n` pointwise (`h_tangent_sum`, trace of the tangential projection);
* Lichnerowicz `D² = ∇*∇ + R/4` and Gauss `R = n(n-1) - |A|²` (minimal case).

Proved: commutator energy sums to `n`; Lichnerowicz-Gauss Dirac lower bound; under the
pinching hypothesis `|A|² ≤ n` (Simons range) the bound `μ² ≥ n(n-2)/4`.
`connes_commutator_closes_yau_gap` assumes an explicit commutator lower bound
`n · ‖u‖² ≤ ‖[D,u]‖²` for the first eigenfunction; that hypothesis is equivalent to
`λ₁ ≥ n`, so nothing here proves Yau's conjecture. Distinct from the spin^c
Bär-Hijazi module (`Frontier/BarHijaziSpincDirac.lean`): no spin^c twist is used.
-/

namespace YauFirstEigenvalue.ZetaNoncommutative

/-- Pointwise algebraic spectral-triple data at one point of `Σⁿ ⊂ Sⁿ⁺¹`. -/
structure ConnesDiracPoint (n : ℕ) where
  gradTSq : Fin (n + 2) → ℝ
  commSq : Fin (n + 2) → ℝ
  h_comm : ∀ a, commSq a = gradTSq a
  h_tangent_sum : ∑ a, gradTSq a = (n : ℝ)

theorem commutator_energy_sum {n : ℕ} (P : ConnesDiracPoint n) :
    ∑ a, P.commSq a = (n : ℝ) := by
  rw [Finset.sum_congr rfl fun a _ => P.h_comm a]; exact P.h_tangent_sum

/-- Some coordinate carries commutator energy at least the average `n/(n+2)`. -/
theorem exists_commutator_ge_avg {n : ℕ} (P : ConnesDiracPoint n) :
    ∃ a, (n : ℝ) / (n + 2) ≤ P.commSq a := by
  by_contra h
  simp only [not_exists, not_le] at h
  have hs := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) (f := P.commSq)
    ⟨0, Finset.mem_univ _⟩ (fun a _ => h a)
  rw [commutator_energy_sum] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have h2 : ((n + 2 : ℕ) : ℝ) * ((n : ℝ) / (n + 2)) = n := by
    push_cast; field_simp
  linarith

/-- Lichnerowicz–Gauss data for the Dirac operator on a minimal hypersurface. -/
structure LichnerowiczGaussData (n : ℕ) where
  secondFormSq : ℝ
  scalar : ℝ
  diracSq : ℝ
  roughEnergy : ℝ
  h_gauss : scalar = (n : ℝ) * (n - 1) - secondFormSq
  h_lichnerowicz : diracSq = roughEnergy + scalar / 4
  h_rough_nonneg : 0 ≤ roughEnergy

theorem dirac_sq_formula {n : ℕ} (L : LichnerowiczGaussData n) :
    L.diracSq = L.roughEnergy + ((n : ℝ) * (n - 1) - L.secondFormSq) / 4 := by
  rw [L.h_lichnerowicz, L.h_gauss]

theorem dirac_sq_ge_scalar {n : ℕ} (L : LichnerowiczGaussData n) :
    L.scalar / 4 ≤ L.diracSq := by
  linarith [L.h_lichnerowicz, L.h_rough_nonneg]

/-- Under the pinching hypothesis `|A|² ≤ n`, `D² ≥ n(n-2)/4`. -/
theorem dirac_sq_pinched {n : ℕ} (L : LichnerowiczGaussData n)
    (h_pinch : L.secondFormSq ≤ n) : (n : ℝ) * (n - 2) / 4 ≤ L.diracSq := by
  have := dirac_sq_ge_scalar L
  rw [L.h_gauss] at this
  nlinarith

/-- Clifford-type hypersurfaces (`|A|² = n`) have scalar curvature `n(n-2)`. -/
theorem clifford_scalar {n : ℕ} (L : LichnerowiczGaussData n) (h : L.secondFormSq = n) :
    L.scalar = (n : ℝ) * (n - 2) := by
  rw [L.h_gauss, h]; ring

/-- Commutator data for a first eigenfunction `u`: `‖[D,u]‖² = λ₁ ‖u‖²` and
Takahashi's `λ₁ ≤ n` are fields. -/
structure ConnesEigenData (n : ℕ) where
  lam1 : ℝ
  massU : ℝ
  commEnergyU : ℝ
  h_mass : 0 < massU
  h_comm_rayleigh : commEnergyU = lam1 * massU
  h_takahashi : lam1 ≤ n

/-- **Conditional**: an assumed commutator lower bound closes the gap. -/
theorem connes_commutator_closes_yau_gap {n : ℕ} (E : ConnesEigenData n)
    (h_comm_lower : (n : ℝ) * E.massU ≤ E.commEnergyU) : E.lam1 = n := by
  rw [E.h_comm_rayleigh] at h_comm_lower
  have : (n : ℝ) ≤ E.lam1 := le_of_mul_le_mul_right h_comm_lower E.h_mass
  linarith [E.h_takahashi]

/-- Conversely, any gap `λ₁ < n` violates the commutator lower bound. -/
theorem gap_violates_commutator_bound {n : ℕ} (E : ConnesEigenData n) (hlt : E.lam1 < n) :
    E.commEnergyU < (n : ℝ) * E.massU := by
  rw [E.h_comm_rayleigh]; exact mul_lt_mul_of_pos_right hlt E.h_mass

/-! ### Iteration 3: sign of the Lichnerowicz potential -/

/-- Gauss: `R ≥ 0` iff `|A|² ≤ n(n-1)`. -/
theorem scalar_nonneg_iff {n : ℕ} (L : LichnerowiczGaussData n) :
    0 ≤ L.scalar ↔ L.secondFormSq ≤ (n : ℝ) * (n - 1) := by
  rw [L.h_gauss]; constructor <;> intro h <;> linarith

/-- If `R ≥ 0` (i.e. `|A|² ≤ n(n-1)`), then `D² ≥ 0` in the quadratic-form sense. -/
theorem dirac_sq_nonneg_of_secondForm_le {n : ℕ} (L : LichnerowiczGaussData n)
    (h : L.secondFormSq ≤ (n : ℝ) * (n - 1)) : 0 ≤ L.diracSq := by
  have := (scalar_nonneg_iff L).2 h
  linarith [dirac_sq_ge_scalar L]

/-- Isoparametric specialisation: `|A|² = (g-1)n` (Cartan–Münzner, `g` principal curvatures)
gives `R = n(n-g)` and `D² ≥ n(n-g)/4`. The value of `|A|²` is a hypothesis. -/
theorem isoparametric_scalar {n : ℕ} (L : LichnerowiczGaussData n) (g : ℝ)
    (h : L.secondFormSq = (g - 1) * n) :
    L.scalar = (n : ℝ) * (n - g) ∧ (n : ℝ) * (n - g) / 4 ≤ L.diracSq := by
  have hR : L.scalar = (n : ℝ) * (n - g) := by rw [L.h_gauss, h]; ring
  exact ⟨hR, hR ▸ dirac_sq_ge_scalar L⟩

/-! ### Iteration 4: commutator deficit and the dual averaging bound -/

/-- Some coordinate carries commutator energy at most the average `n/(n+2)`. -/
theorem exists_commutator_le_avg {n : ℕ} (P : ConnesDiracPoint n) :
    ∃ a, P.commSq a ≤ (n : ℝ) / (n + 2) := by
  by_contra h
  simp only [not_exists, not_le] at h
  have hs := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) (g := P.commSq)
    ⟨0, Finset.mem_univ _⟩ (fun a _ => h a)
  rw [commutator_energy_sum] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have h2 : ((n + 2 : ℕ) : ℝ) * ((n : ℝ) / (n + 2)) = n := by
    push_cast; field_simp
  linarith

/-- Exact commutator deficit: `n‖u‖² - ‖[D,u]‖² = (n - λ₁)‖u‖² ≥ 0` (Takahashi field). -/
theorem commutator_deficit_eq {n : ℕ} (E : ConnesEigenData n) :
    (n : ℝ) * E.massU - E.commEnergyU = ((n : ℝ) - E.lam1) * E.massU ∧
      0 ≤ (n : ℝ) * E.massU - E.commEnergyU := by
  refine ⟨by rw [E.h_comm_rayleigh]; ring, ?_⟩
  rw [E.h_comm_rayleigh]
  nlinarith [E.h_takahashi, E.h_mass]

/-- The deficit vanishes iff `λ₁ = n`. -/
theorem commutator_deficit_zero_iff {n : ℕ} (E : ConnesEigenData n) :
    E.commEnergyU = (n : ℝ) * E.massU ↔ E.lam1 = n := by
  rw [E.h_comm_rayleigh]
  constructor
  · intro h; exact mul_right_cancel₀ E.h_mass.ne' h
  · intro h; rw [h]

/-! ### Iteration 5: commutator energy window under a Choi–Wang-type hypothesis -/

/-- **Conditional** (`n/2 ≤ λ₁` is a hypothesis, e.g. Choi–Wang): the commutator energy
of a first eigenfunction lies in `[n/2, n] · ‖u‖²`, and the deficit is at most `(n/2)‖u‖²`. -/
theorem commutator_energy_window {n : ℕ} (E : ConnesEigenData n)
    (h_half : (n : ℝ) / 2 ≤ E.lam1) :
    (n : ℝ) / 2 * E.massU ≤ E.commEnergyU ∧ E.commEnergyU ≤ (n : ℝ) * E.massU ∧
      (n : ℝ) * E.massU - E.commEnergyU ≤ (n : ℝ) / 2 * E.massU := by
  rw [E.h_comm_rayleigh]
  have hm := E.h_mass
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith [E.h_takahashi]
  · nlinarith

/-! ### Iteration 6: eigenvalue bound from a commutator-deficit bound -/

/-- **Conditional** (the deficit bound `n‖u‖² - ‖[D,u]‖² ≤ η‖u‖²` is a hypothesis):
`n - η ≤ λ₁ ≤ n`. With `η = 0` this is `connes_commutator_closes_yau_gap`. -/
theorem lam1_window_of_deficit_le {n : ℕ} (E : ConnesEigenData n) {η : ℝ}
    (hη : (n : ℝ) * E.massU - E.commEnergyU ≤ η * E.massU) :
    (n : ℝ) - η ≤ E.lam1 ∧ E.lam1 ≤ n := by
  rw [E.h_comm_rayleigh] at hη
  refine ⟨?_, E.h_takahashi⟩
  have hm := E.h_mass
  have : ((n : ℝ) - η) * E.massU ≤ E.lam1 * E.massU := by nlinarith
  exact le_of_mul_le_mul_right this hm

/-! ### Iteration 7: single-coordinate commutator ceiling -/

/-- With `|∇ᵀx_a|² ≥ 0` (a hypothesis on the data), each coordinate commutator
`‖[D,x_a]‖²` is at most the total energy `n`. -/
theorem commSq_le_dim {n : ℕ} (P : ConnesDiracPoint n) (h_nonneg : ∀ a, 0 ≤ P.gradTSq a)
    (a : Fin (n + 2)) : P.commSq a ≤ (n : ℝ) := by
  rw [P.h_comm a, ← P.h_tangent_sum]
  exact Finset.single_le_sum (fun b _ => h_nonneg b) (Finset.mem_univ a)

/-! ### Iteration 8: commutator Rayleigh quotient -/

/-- The commutator Rayleigh quotient `‖[D,u]‖² / ‖u‖²` of a first eigenfunction equals `λ₁`. -/
theorem commutator_rayleigh_quotient {n : ℕ} (E : ConnesEigenData n) :
    E.commEnergyU / E.massU = E.lam1 := by
  rw [E.h_comm_rayleigh]; field_simp [E.h_mass.ne']

/-- **Conditional** (`n/2 ≤ λ₁` is a hypothesis): the quotient lies in `[n/2, n]`. -/
theorem commutator_quotient_window {n : ℕ} (E : ConnesEigenData n)
    (h_half : (n : ℝ) / 2 ≤ E.lam1) :
    (n : ℝ) / 2 ≤ E.commEnergyU / E.massU ∧ E.commEnergyU / E.massU ≤ n := by
  rw [commutator_rayleigh_quotient]; exact ⟨h_half, E.h_takahashi⟩

/-! ### Iteration 9: relative commutator deficit -/

/-- Relative deficit: `(n‖u‖² - ‖[D,u]‖²)/(n‖u‖²) = 1 - λ₁/n` for `n > 0`. -/
theorem commutator_relative_deficit {n : ℕ} (E : ConnesEigenData n) (hn : 0 < n) :
    ((n : ℝ) * E.massU - E.commEnergyU) / ((n : ℝ) * E.massU) = 1 - E.lam1 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [E.h_comm_rayleigh]; field_simp [E.h_mass.ne', hn'.ne']

/-- **Conditional** (relative deficit `≤ ε` is a hypothesis): `(1 - ε) n ≤ λ₁ ≤ n`. -/
theorem lam1_window_of_relative_deficit {n : ℕ} (E : ConnesEigenData n) (hn : 0 < n) {ε : ℝ}
    (h : ((n : ℝ) * E.massU - E.commEnergyU) / ((n : ℝ) * E.massU) ≤ ε) :
    (1 - ε) * n ≤ E.lam1 ∧ E.lam1 ≤ n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_relative_deficit E hn, sub_le_iff_le_add, ← sub_le_iff_le_add',
    le_div_iff₀ hn'] at h
  exact ⟨by linarith, E.h_takahashi⟩

/-! ### Iteration 10: equality case of the pinched Lichnerowicz bound -/

/-- Under `|A|² ≤ n`, equality `D² = n(n-2)/4` forces `|A|² = n` and zero rough energy
(when `n > 0`). Purely algebraic in the Lichnerowicz–Gauss fields. -/
theorem dirac_sq_pinched_eq {n : ℕ} (L : LichnerowiczGaussData n) (hn : 0 < n)
    (h_pinch : L.secondFormSq ≤ n) (h_eq : L.diracSq = (n : ℝ) * (n - 2) / 4) :
    L.secondFormSq = n ∧ L.roughEnergy = 0 := by
  have hD := dirac_sq_formula L
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr := L.h_rough_nonneg
  constructor <;> nlinarith

/-! ### Iteration 11: stability of the pinched Lichnerowicz bound -/

/-- If `|A|² ≤ n + ε` (a hypothesis), then `D² ≥ n(n-2)/4 - ε/4`. Algebraic. -/
theorem dirac_sq_pinched_stable {n : ℕ} (L : LichnerowiczGaussData n) {ε : ℝ}
    (h_pinch : L.secondFormSq ≤ n + ε) : (n : ℝ) * (n - 2) / 4 - ε / 4 ≤ L.diracSq := by
  have hD := dirac_sq_formula L
  have hr := L.h_rough_nonneg
  nlinarith

/-! ### Iteration 12: quantitative near-equality in the pinched Lichnerowicz bound -/

/-- If `|A|² ≤ n` and `D² ≤ n(n-2)/4 + η` (hypotheses), then the rough energy is `≤ η` and
`n - |A|² ≤ 4η`. Algebraic; `η = 0` recovers `dirac_sq_pinched_eq`. -/
theorem dirac_sq_near_pinched {n : ℕ} (L : LichnerowiczGaussData n) {η : ℝ}
    (h_pinch : L.secondFormSq ≤ n) (h_near : L.diracSq ≤ (n : ℝ) * (n - 2) / 4 + η) :
    L.roughEnergy ≤ η ∧ (n : ℝ) - L.secondFormSq ≤ 4 * η := by
  have hD := dirac_sq_formula L
  have hr := L.h_rough_nonneg
  constructor <;> nlinarith

/-! ### Iteration 13: commutator form of the `log det'` shift ratio -/

/-- The inverse commutator quotient `n‖u‖²/‖[D,u]‖²` equals `n/λ₁`; its logarithm is the
per-multiplicity `log det'` shift `log (n/λ₁)` of `SpectralZetaDeterminant`. -/
theorem commutator_logdet_ratio {n : ℕ} (E : ConnesEigenData n) :
    (n : ℝ) * E.massU / E.commEnergyU = (n : ℝ) / E.lam1 := by
  rw [E.h_comm_rayleigh, mul_div_mul_right _ _ E.h_mass.ne']

/-! ### Iteration 14: commutator `log det'` shift on `[n/2, n]` -/

/-- **Conditional** (`n/2 ≤ λ₁` is a hypothesis; `λ₁ ≤ n` is Takahashi):
`0 ≤ log (n‖u‖²/‖[D,u]‖²) ≤ 2 (n - λ₁)/n`. Uses `logdet_shift_le_two_relative`. -/
theorem commutator_logdet_window {n : ℕ} (E : ConnesEigenData n) (hn : 0 < n)
    (h_half : (n : ℝ) / 2 ≤ E.lam1) :
    0 ≤ Real.log ((n : ℝ) * E.massU / E.commEnergyU) ∧
      Real.log ((n : ℝ) * E.massU / E.commEnergyU) ≤ 2 * ((n : ℝ) - E.lam1) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : 0 < E.lam1 := by linarith
  rw [commutator_logdet_ratio]
  exact ⟨Real.log_nonneg ((one_le_div h1).2 E.h_takahashi),
    logdet_shift_le_two_relative hn' h_half E.h_takahashi⟩

/-! ### Iteration 15: heat-trace excess of the commutator quotient -/

/-- **Conditional** (`n/2 ≤ λ₁` is a hypothesis): with `q = ‖[D,u]‖²/‖u‖²`, for `t ≥ 0`,
`0 ≤ e^{-tq} - e^{-tn} ≤ t · (n‖u‖² - ‖[D,u]‖²)/‖u‖² · e^{-tn/2}`. -/
theorem commutator_heat_window {n : ℕ} (E : ConnesEigenData n) {t : ℝ} (ht : 0 ≤ t)
    (h_half : (n : ℝ) / 2 ≤ E.lam1) :
    0 ≤ heatExcess (E.commEnergyU / E.massU) n t ∧
      heatExcess (E.commEnergyU / E.massU) n t ≤
        t * (((n : ℝ) * E.massU - E.commEnergyU) / E.massU) * Real.exp (-(t * ((n : ℝ) / 2))) := by
  rw [commutator_rayleigh_quotient, (commutator_deficit_eq E).1,
    mul_div_assoc, div_self E.h_mass.ne', mul_one]
  refine ⟨?_, heatExcess_le_window_linear ht h_half E.h_takahashi⟩
  have hn : (0 : ℝ) ≤ (n : ℝ) - E.lam1 := by linarith [E.h_takahashi]
  exact (mul_nonneg (mul_nonneg ht hn) (Real.exp_pos _).le).trans (heatExcess_ge_tangent _ _ _)

/-! ### Iteration 16: heat-trace excess of the commutator quotient, lower bound -/

/-- **Conditional** (`n/2 ≤ λ₁` is a hypothesis): with `q = ‖[D,u]‖²/‖u‖²`, for `t ≥ 0`,
`t · (n/2) · log (n/q) · e^{-tn} ≤ e^{-tq} - e^{-tn}`. -/
theorem commutator_heat_logdet_lower {n : ℕ} (E : ConnesEigenData n) (hn : 0 < n)
    {t : ℝ} (ht : 0 ≤ t) (h_half : (n : ℝ) / 2 ≤ E.lam1) :
    t * ((n : ℝ) / 2) * Real.log ((n : ℝ) / (E.commEnergyU / E.massU)) *
        Real.exp (-(t * (n : ℝ))) ≤ heatExcess (E.commEnergyU / E.massU) n t := by
  rw [commutator_rayleigh_quotient]
  exact logdet_shift_window_le_heatExcess (by exact_mod_cast hn) ht h_half E.h_takahashi

/-! ### Iteration 17: assumed commutator lower bounds transfer to the heat side -/

/-- **Conditional** (`c‖u‖² ≤ ‖[D,u]‖²` is a hypothesis, `t ≥ 0`): with `q = ‖[D,u]‖²/‖u‖²`,
`heatExcess q n t ≤ heatExcess c n t`. With `c = n` the right side is `0`. -/
theorem commutator_heat_le_of_comm_lower {n : ℕ} (E : ConnesEigenData n) {c t : ℝ}
    (ht : 0 ≤ t) (h_lower : c * E.massU ≤ E.commEnergyU) :
    heatExcess (E.commEnergyU / E.massU) n t ≤ heatExcess c n t := by
  apply heatExcess_anti_lam1 ht
  rw [le_div_iff₀ E.h_mass]; exact h_lower

/-- **Conditional**: an assumed strict commutator bound `c‖u‖² < ‖[D,u]‖²` gives strict
heat-excess decrease for `t > 0`. -/
theorem commutator_heat_lt_of_comm_lower {n : ℕ} (E : ConnesEigenData n) {c t : ℝ}
    (ht : 0 < t) (h_lower : c * E.massU < E.commEnergyU) :
    heatExcess (E.commEnergyU / E.massU) n t < heatExcess c n t := by
  apply heatExcess_strict_anti_lam1 ht
  rw [lt_div_iff₀ E.h_mass]; exact h_lower

/-! ### Iteration 18: assumed commutator lower bounds transfer to the zeta side -/

/-- **Conditional** (`c‖u‖² ≤ ‖[D,u]‖²` with `c > 0` is a hypothesis, `s ≥ 0`): with
`q = ‖[D,u]‖²/‖u‖²`, `zetaExcess q n s ≤ zetaExcess c n s`; with `c = n` the right side is `0`. -/
theorem commutator_zeta_le_of_comm_lower {n : ℕ} (E : ConnesEigenData n) {c s : ℝ}
    (hc : 0 < c) (hs : 0 ≤ s) (h_lower : c * E.massU ≤ E.commEnergyU) :
    zetaExcess (E.commEnergyU / E.massU) n s ≤ zetaExcess c n s := by
  apply zetaExcess_anti_lam1 hc hs
  rw [le_div_iff₀ E.h_mass]; exact h_lower

/-- **Conditional**: with `c = n` (the full, unproved commutator bound) the zeta excess of the
commutator quotient is `≤ 0`. -/
theorem commutator_zeta_nonpos_of_comm_n {n : ℕ} (E : ConnesEigenData n) (hn : 0 < n)
    {s : ℝ} (hs : 0 ≤ s) (h_lower : (n : ℝ) * E.massU ≤ E.commEnergyU) :
    zetaExcess (E.commEnergyU / E.massU) n s ≤ 0 := by
  have := commutator_zeta_le_of_comm_lower E (by exact_mod_cast hn) hs h_lower
  rwa [zeta_excess_eq_zero_of_eq] at this

/-! ### Iteration 19: the zeta excess of the commutator quotient detects the gap -/

/-- Given `λ₁ > 0` (a hypothesis) and `s > 0`: the zeta excess of `q = ‖[D,u]‖²/‖u‖²` is
`≤ 0` iff `λ₁ = n`. This restates the gap; it does not decide which side holds. -/
theorem commutator_zeta_nonpos_iff {n : ℕ} (E : ConnesEigenData n) (h1 : 0 < E.lam1)
    {s : ℝ} (hs : 0 < s) :
    zetaExcess (E.commEnergyU / E.massU) n s ≤ 0 ↔ E.lam1 = n := by
  rw [commutator_rayleigh_quotient]
  constructor
  · intro h
    by_contra hne
    have hlt : E.lam1 < n := lt_of_le_of_ne E.h_takahashi hne
    linarith [zeta_excess_pos h1 hlt hs]
  · intro h; rw [h, zeta_excess_eq_zero_of_eq]

/-! ### Iteration 20: the heat excess of the commutator quotient detects the gap -/

/-- For `t > 0`: the heat excess of `q = ‖[D,u]‖²/‖u‖²` is `≤ 0` iff `λ₁ = n`.
Heat analogue of `commutator_zeta_nonpos_iff`; restates the gap, does not decide it. -/
theorem commutator_heat_nonpos_iff {n : ℕ} (E : ConnesEigenData n) {t : ℝ} (ht : 0 < t) :
    heatExcess (E.commEnergyU / E.massU) n t ≤ 0 ↔ E.lam1 = n := by
  rw [commutator_rayleigh_quotient]
  constructor
  · intro h
    by_contra hne
    have hlt : E.lam1 < n := lt_of_le_of_ne E.h_takahashi hne
    linarith [heatExcess_pos ht hlt]
  · intro h; rw [h, heatExcess_self]

/-! ### Iteration 21: the commutator `log det'` shift detects the gap -/

/-- For `λ₁ > 0`: `log (n‖u‖²/‖[D,u]‖²) ≤ 0 ↔ λ₁ = n`. `log det'` analogue of
`commutator_heat_nonpos_iff`; restates the gap, does not decide it. -/
theorem commutator_logdet_nonpos_iff {n : ℕ} (E : ConnesEigenData n) (h1 : 0 < E.lam1) :
    Real.log ((n : ℝ) * E.massU / E.commEnergyU) ≤ 0 ↔ E.lam1 = n := by
  rw [commutator_logdet_ratio]
  exact logdet_shift_nonpos_iff h1 E.h_takahashi

/-! ### Iteration 22: comparing commutator `log det'` shifts -/

/-- For `λ₁ > 0` and any reference `0 < m`: the commutator `log det'` shift splits as
`log (n/m) + log (m/λ₁)`. Algebra only; does not decide the gap. -/
theorem commutator_logdet_cocycle {n : ℕ} (E : ConnesEigenData n) (hn : 0 < n)
    (h1 : 0 < E.lam1) {m : ℝ} (hm : 0 < m) :
    Real.log ((n : ℝ) * E.massU / E.commEnergyU) =
      Real.log ((n : ℝ) / m) + Real.log (m / E.lam1) := by
  rw [commutator_logdet_ratio]
  exact logdet_shift_cocycle h1 hm (by exact_mod_cast hn)

/-- Two commutator data with `0 < λ₁(E) < λ₁(F)`: the shift of `E` strictly exceeds that of
`F`. Orders hypothetical surfaces by `log det'`; does not decide the gap. -/
theorem commutator_logdet_strict_anti {n : ℕ} (E F : ConnesEigenData n) (hn : 0 < n)
    (h1 : 0 < E.lam1) (hlt : E.lam1 < F.lam1) :
    Real.log ((n : ℝ) * F.massU / F.commEnergyU) <
      Real.log ((n : ℝ) * E.massU / E.commEnergyU) := by
  rw [commutator_logdet_ratio, commutator_logdet_ratio]
  exact logdet_shift_strict_anti h1 hlt (by exact_mod_cast hn)

/-! ### Iteration 23: the commutator `log det'` shift determines `λ₁` -/

/-- Two commutator data with positive `λ₁` and equal commutator `log det'` shifts have equal
`λ₁`. Identifies hypothetical surfaces by the shift; does not decide the gap. -/
theorem commutator_logdet_inj {n : ℕ} (E F : ConnesEigenData n) (hn : 0 < n)
    (hE : 0 < E.lam1) (hF : 0 < F.lam1)
    (h : Real.log ((n : ℝ) * E.massU / E.commEnergyU) =
      Real.log ((n : ℝ) * F.massU / F.commEnergyU)) : E.lam1 = F.lam1 := by
  rw [commutator_logdet_ratio, commutator_logdet_ratio] at h
  exact (logdet_shift_inj hE hF (by exact_mod_cast hn)).1 h

/-! ### Iteration 24: the heat excess at the commutator Rayleigh quotient determines `λ₁` -/

/-- Two commutator data with equal heat excess at the commutator quotient `‖[D,u]‖²/‖u‖²`
(for some `t > 0`) have equal `λ₁`. Identification only; does not decide the gap. -/
theorem commutator_heat_inj {n : ℕ} (E F : ConnesEigenData n) {t : ℝ} (ht : 0 < t)
    (h : heatExcess (E.commEnergyU / E.massU) n t =
      heatExcess (F.commEnergyU / F.massU) n t) : E.lam1 = F.lam1 := by
  have hE : E.commEnergyU / E.massU = E.lam1 := by
    rw [E.h_comm_rayleigh]; field_simp [E.h_mass.ne']
  have hF : F.commEnergyU / F.massU = F.lam1 := by
    rw [F.h_comm_rayleigh]; field_simp [F.h_mass.ne']
  rw [hE, hF] at h
  exact (heatExcess_inj_lam1 ht).1 h

/-! ### Iteration 25: the zeta excess at the commutator Rayleigh quotient determines `λ₁` -/

/-- Two commutator data with equal zeta excess at the commutator quotient `‖[D,u]‖²/‖u‖²`
(for some `s > 0`) have equal `λ₁`, given `λ₁ > 0` for both. Identification only. -/
theorem commutator_zeta_inj {n : ℕ} (E F : ConnesEigenData n) {s : ℝ} (hs : 0 < s)
    (hE1 : 0 < E.lam1) (hF1 : 0 < F.lam1)
    (h : zetaExcess (E.commEnergyU / E.massU) n s =
      zetaExcess (F.commEnergyU / F.massU) n s) : E.lam1 = F.lam1 := by
  have hE : E.commEnergyU / E.massU = E.lam1 := by
    rw [E.h_comm_rayleigh]; field_simp [E.h_mass.ne']
  have hF : F.commEnergyU / F.massU = F.lam1 := by
    rw [F.h_comm_rayleigh]; field_simp [F.h_mass.ne']
  rw [hE, hF] at h
  exact (zetaExcess_inj_lam1 hE1 hF1 hs).1 h

/-! ### Iteration 26: two-sided zeta-excess window for the commutator quotient -/

/-- **Conditional** (`n/2 ≤ λ₁` is a hypothesis): for `q = ‖[D,u]‖²/‖u‖²` and `s ≥ 0`,
`0 ≤ q^{-s} - n^{-s} ≤ (2ˢ - 1) n^{-s}`. Zeta analogue of `commutator_heat_window`. -/
theorem commutator_zeta_window {n : ℕ} (E : ConnesEigenData n) (hn : 0 < n) {s : ℝ}
    (hs : 0 ≤ s) (h_half : (n : ℝ) / 2 ≤ E.lam1) :
    0 ≤ zetaExcess (E.commEnergyU / E.massU) n s ∧
      zetaExcess (E.commEnergyU / E.massU) n s ≤ ((2 : ℝ) ^ s - 1) * (n : ℝ) ^ (-s) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : 0 < E.lam1 := by linarith
  rw [commutator_rayleigh_quotient]
  exact ⟨zetaExcess_nonneg h1 E.h_takahashi hs, zetaExcess_le_half_window hn' hs h_half⟩

/-! ### Iteration 27: strict zeta-excess ceiling for the commutator quotient -/

/-- **Conditional** (`n/2 < λ₁` is a hypothesis): for `q = ‖[D,u]‖²/‖u‖²` and `s > 0`,
`q^{-s} - n^{-s} < (2ˢ - 1) n^{-s}`. Strict form of `commutator_zeta_window`. -/
theorem commutator_zeta_window_strict {n : ℕ} (E : ConnesEigenData n) (hn : 0 < n) {s : ℝ}
    (hs : 0 < s) (h_half : (n : ℝ) / 2 < E.lam1) :
    zetaExcess (E.commEnergyU / E.massU) n s < ((2 : ℝ) ^ s - 1) * (n : ℝ) ^ (-s) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_lt_half_window hn' hs h_half

/-! ### Iteration 28: strict heat and `log det'` ceilings for the commutator quotient -/

/-- **Conditional** (`n/2 < λ₁` is a hypothesis): for `q = ‖[D,u]‖²/‖u‖²` and `t > 0`,
`e^{-tq} - e^{-tn} < e^{-tn/2} - e^{-tn}`, and `log (n‖u‖²/‖[D,u]‖²) < log 2`. -/
theorem commutator_heat_logdet_strict {n : ℕ} (E : ConnesEigenData n) (hn : 0 < n) {t : ℝ}
    (ht : 0 < t) (h_half : (n : ℝ) / 2 < E.lam1) :
    heatExcess (E.commEnergyU / E.massU) n t
        < Real.exp (-(t * ((n : ℝ) / 2))) - Real.exp (-(t * n)) ∧
      Real.log ((n : ℝ) * E.massU / E.commEnergyU) < Real.log 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient, commutator_logdet_ratio]
  exact ⟨heatExcess_lt_half_window ht h_half, logdet_shift_lt_log_two hn' h_half⟩

/-! ### Iteration 29: `s = 1` zeta excess as a commutator deficit -/

/-- For `λ₁ > 0`, the `s = 1` zeta excess of `q = ‖[D,u]‖²/‖u‖²` equals the commutator
deficit ratio `(n‖u‖² - ‖[D,u]‖²)/(n‖[D,u]‖²)`. Pure algebra; proves nothing about Yau. -/
theorem commutator_zeta_one_deficit {n : ℕ} (E : ConnesEigenData n) (hn : 0 < n)
    (h1 : 0 < E.lam1) :
    zetaExcess (E.commEnergyU / E.massU) n 1
      = ((n : ℝ) * E.massU - E.commEnergyU) / ((n : ℝ) * E.commEnergyU) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm := E.h_mass
  rw [commutator_rayleigh_quotient, zetaExcess_one h1 hn', E.h_comm_rayleigh]
  field_simp

/-! ### Iteration 30: `s = 2` commutator zeta excess -/

/-- For `λ₁ > 0`, with `q = ‖[D,u]‖²/‖u‖²`:
`δ(2) = δ(1) · (‖u‖²/‖[D,u]‖² + n⁻¹)`. Pure algebra; proves nothing about Yau. -/
theorem commutator_zeta_two_factor {n : ℕ} (E : ConnesEigenData n) (hn : 0 < n)
    (h1 : 0 < E.lam1) :
    zetaExcess (E.commEnergyU / E.massU) n 2
      = zetaExcess (E.commEnergyU / E.massU) n 1
          * (E.massU / E.commEnergyU + (n : ℝ)⁻¹) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : 0 < E.commEnergyU / E.massU := by rw [commutator_rayleigh_quotient]; exact h1
  rw [zetaExcess_two_factor hq hn', inv_div]

/-! ### Iteration 31: commutator gap controlled by the `s = 1` zeta excess -/

/-- **Conditional** (`n/2 ≤ λ₁` is a hypothesis; `λ₁ ≤ n` is the Takahashi field): with
`q = ‖[D,u]‖²/‖u‖²`, the commutator gap satisfies `n²δ(1)/2 ≤ n - q ≤ n²δ(1)`.
So `δ(1) = 0` iff `q = n`. Pure algebra; proves nothing about Yau. -/
theorem commutator_gap_zeta_one_sandwich {n : ℕ} (E : ConnesEigenData n) (hn : 0 < n)
    (h_half : (n : ℝ) / 2 ≤ E.lam1) :
    (n : ℝ) ^ 2 * zetaExcess (E.commEnergyU / E.massU) n 1 / 2
        ≤ (n : ℝ) - E.commEnergyU / E.massU
      ∧ (n : ℝ) - E.commEnergyU / E.massU
        ≤ (n : ℝ) ^ 2 * zetaExcess (E.commEnergyU / E.massU) n 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  rw [commutator_rayleigh_quotient]
  obtain ⟨hlo, hhi⟩ := zetaExcess_one_gap_sandwich hn' h_half E.h_takahashi
  rw [div_le_iff₀ hn2] at hlo
  rw [le_div_iff₀ hn2] at hhi
  constructor <;> nlinarith

/-! ### Iteration 32: commutator `log det'` shift sandwiched by `δ(1)` -/

/-- **Conditional** (`n/2 ≤ λ₁` is a hypothesis; `λ₁ ≤ n` is the Takahashi field): with
`q = ‖[D,u]‖²/‖u‖²`, `(n/2) δ_q(1) ≤ log (n‖u‖²/‖[D,u]‖²) ≤ n δ_q(1)`.
Algebra; proves nothing about Yau. -/
theorem commutator_logdet_zeta_one_window {n : ℕ} (E : ConnesEigenData n) (hn : 0 < n)
    (h_half : (n : ℝ) / 2 ≤ E.lam1) :
    (n : ℝ) / 2 * zetaExcess (E.commEnergyU / E.massU) n 1
        ≤ Real.log ((n : ℝ) * E.massU / E.commEnergyU)
      ∧ Real.log ((n : ℝ) * E.massU / E.commEnergyU)
        ≤ (n : ℝ) * zetaExcess (E.commEnergyU / E.massU) n 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient, commutator_logdet_ratio]
  exact logdet_shift_zeta_one_window hn' h_half E.h_takahashi

/-! ### Iteration 33: commutator `δ(2)` comparable to `δ(1)` on `[n/2, n]` -/

/-- **Conditional** (`n/2 ≤ λ₁` is a hypothesis; `λ₁ ≤ n` is the Takahashi field): with
`q = ‖[D,u]‖²/‖u‖²`, `(2/n) δ_q(1) ≤ δ_q(2) ≤ (3/n) δ_q(1)`. Algebra; proves nothing about Yau. -/
theorem commutator_zeta_two_one_window {n : ℕ} (E : ConnesEigenData n) (hn : 0 < n)
    (h_half : (n : ℝ) / 2 ≤ E.lam1) :
    2 / (n : ℝ) * zetaExcess (E.commEnergyU / E.massU) n 1
        ≤ zetaExcess (E.commEnergyU / E.massU) n 2
      ∧ zetaExcess (E.commEnergyU / E.massU) n 2
        ≤ 3 / (n : ℝ) * zetaExcess (E.commEnergyU / E.massU) n 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_two_one_window hn' h_half E.h_takahashi

/-! ### Iteration 34: commutator `δ(2)` sandwiched by the commutator `log det'` shift -/

/-- **Conditional** (`n/2 ≤ λ₁` is a hypothesis; `λ₁ ≤ n` is the Takahashi field): with
`q = ‖[D,u]‖²/‖u‖²` and `L = log (n‖u‖²/‖[D,u]‖²)`, `(2/n²) L ≤ δ_q(2) ≤ (6/n²) L`.
Algebra; proves nothing about Yau. -/
theorem commutator_zeta_two_logdet_window {n : ℕ} (E : ConnesEigenData n) (hn : 0 < n)
    (h_half : (n : ℝ) / 2 ≤ E.lam1) :
    2 / (n : ℝ) ^ 2 * Real.log ((n : ℝ) * E.massU / E.commEnergyU)
        ≤ zetaExcess (E.commEnergyU / E.massU) n 2
      ∧ zetaExcess (E.commEnergyU / E.massU) n 2
        ≤ 6 / (n : ℝ) ^ 2 * Real.log ((n : ℝ) * E.massU / E.commEnergyU) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient, commutator_logdet_ratio]
  exact zetaExcess_two_logdet_window hn' h_half E.h_takahashi

/-! ### Iteration 35: commutator `δ(3)` sandwiched by the commutator `δ(1)` -/

/-- **Conditional** (`n/2 ≤ λ₁` is a hypothesis; `λ₁ ≤ n` is the Takahashi field): with
`q = ‖[D,u]‖²/‖u‖²`, `(3/n²) δ_q(1) ≤ δ_q(3) ≤ (7/n²) δ_q(1)`.
Algebra; proves nothing about Yau. -/
theorem commutator_zeta_three_one_window {n : ℕ} (E : ConnesEigenData n) (hn : 0 < n)
    (h_half : (n : ℝ) / 2 ≤ E.lam1) :
    3 / (n : ℝ) ^ 2 * zetaExcess (E.commEnergyU / E.massU) n 1
        ≤ zetaExcess (E.commEnergyU / E.massU) n 3
      ∧ zetaExcess (E.commEnergyU / E.massU) n 3
        ≤ 7 / (n : ℝ) ^ 2 * zetaExcess (E.commEnergyU / E.massU) n 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_three_one_window hn' h_half E.h_takahashi

/-! ### Iteration 36: commutator `δ(3)` sandwiched by the commutator `δ(2)` -/

/-- **Conditional** (`n/2 ≤ λ₁` is a hypothesis; `λ₁ ≤ n` is the Takahashi field): with
`q = ‖[D,u]‖²/‖u‖²`, `(3/(2n)) δ_q(2) ≤ δ_q(3) ≤ (7/(3n)) δ_q(2)`.
Algebra; proves nothing about Yau. -/
theorem commutator_zeta_three_two_window {n : ℕ} (E : ConnesEigenData n) (hn : 0 < n)
    (h_half : (n : ℝ) / 2 ≤ E.lam1) :
    3 / (2 * (n : ℝ)) * zetaExcess (E.commEnergyU / E.massU) n 2
        ≤ zetaExcess (E.commEnergyU / E.massU) n 3
      ∧ zetaExcess (E.commEnergyU / E.massU) n 3
        ≤ 7 / (3 * (n : ℝ)) * zetaExcess (E.commEnergyU / E.massU) n 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_three_two_window hn' h_half E.h_takahashi

/-! ### Iteration 37: commutator `δ(4)` sandwiched by the commutator `δ(2)` -/

/-- **Conditional** (`n/2 ≤ λ₁` is a hypothesis; `λ₁ ≤ n` is the Takahashi field): with
`q = ‖[D,u]‖²/‖u‖²`, `(2/n²) δ_q(2) ≤ δ_q(4) ≤ (5/n²) δ_q(2)`.
Algebra; proves nothing about Yau. -/
theorem commutator_zeta_four_two_window {n : ℕ} (E : ConnesEigenData n) (hn : 0 < n)
    (h_half : (n : ℝ) / 2 ≤ E.lam1) :
    2 / (n : ℝ) ^ 2 * zetaExcess (E.commEnergyU / E.massU) n 2
        ≤ zetaExcess (E.commEnergyU / E.massU) n 4
      ∧ zetaExcess (E.commEnergyU / E.massU) n 4
        ≤ 5 / (n : ℝ) ^ 2 * zetaExcess (E.commEnergyU / E.massU) n 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_four_two_window hn' h_half E.h_takahashi

/-! ### Iteration 38: commutator `δ(4)` sandwiched by the commutator `δ(3)` -/

/-- **Conditional** (`n/2 ≤ λ₁` is a hypothesis; `λ₁ ≤ n` is the Takahashi field): with
`q = ‖[D,u]‖²/‖u‖²`, `(4/(3n)) δ_q(3) ≤ δ_q(4) ≤ (15/(7n)) δ_q(3)`.
Algebra; proves nothing about Yau. -/
theorem commutator_zeta_four_three_window {n : ℕ} (E : ConnesEigenData n) (hn : 0 < n)
    (h_half : (n : ℝ) / 2 ≤ E.lam1) :
    4 / (3 * (n : ℝ)) * zetaExcess (E.commEnergyU / E.massU) n 3
        ≤ zetaExcess (E.commEnergyU / E.massU) n 4
      ∧ zetaExcess (E.commEnergyU / E.massU) n 4
        ≤ 15 / (7 * (n : ℝ)) * zetaExcess (E.commEnergyU / E.massU) n 3 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_four_three_window hn' h_half E.h_takahashi

/-! ### Iteration 39: commutator `δ(4)` sandwiched by the commutator `δ(1)` -/

/-- **Conditional** (`n/2 ≤ λ₁` is a hypothesis; `λ₁ ≤ n` is the Takahashi field): with
`q = ‖[D,u]‖²/‖u‖²`, `(4/n³) δ_q(1) ≤ δ_q(4) ≤ (15/n³) δ_q(1)`.
Algebra; proves nothing about Yau. -/
theorem commutator_zeta_four_one_window {n : ℕ} (E : ConnesEigenData n) (hn : 0 < n)
    (h_half : (n : ℝ) / 2 ≤ E.lam1) :
    4 / (n : ℝ) ^ 3 * zetaExcess (E.commEnergyU / E.massU) n 1
        ≤ zetaExcess (E.commEnergyU / E.massU) n 4
      ∧ zetaExcess (E.commEnergyU / E.massU) n 4
        ≤ 15 / (n : ℝ) ^ 3 * zetaExcess (E.commEnergyU / E.massU) n 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_four_one_window hn' h_half E.h_takahashi

/-! ### Iteration 40: commutator `δ(5)` sandwiched by the commutator `δ(4)` -/

/-- **Conditional** (`n/2 ≤ λ₁` is a hypothesis; `λ₁ ≤ n` is the Takahashi field): with
`q = ‖[D,u]‖²/‖u‖²`, `(5/(4n)) δ_q(4) ≤ δ_q(5) ≤ (31/(15n)) δ_q(4)`.
Algebra; proves nothing about Yau. -/
theorem commutator_zeta_five_four_window {n : ℕ} (E : ConnesEigenData n) (hn : 0 < n)
    (h_half : (n : ℝ) / 2 ≤ E.lam1) :
    5 / (4 * (n : ℝ)) * zetaExcess (E.commEnergyU / E.massU) n 4
        ≤ zetaExcess (E.commEnergyU / E.massU) n 5
      ∧ zetaExcess (E.commEnergyU / E.massU) n 5
        ≤ 31 / (15 * (n : ℝ)) * zetaExcess (E.commEnergyU / E.massU) n 4 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_five_four_window hn' h_half E.h_takahashi

/-! ### Iteration 41: commutator `δ(5)` sandwiched by the commutator `δ(1)` -/

/-- **Conditional** (`n/2 ≤ λ₁` is a hypothesis; `λ₁ ≤ n` is the Takahashi field): with
`q = ‖[D,u]‖²/‖u‖²`, `(5/n⁴) δ_q(1) ≤ δ_q(5) ≤ (31/n⁴) δ_q(1)`.
Algebra; proves nothing about Yau. -/
theorem commutator_zeta_five_one_window {n : ℕ} (E : ConnesEigenData n) (hn : 0 < n)
    (h_half : (n : ℝ) / 2 ≤ E.lam1) :
    5 / (n : ℝ) ^ 4 * zetaExcess (E.commEnergyU / E.massU) n 1
        ≤ zetaExcess (E.commEnergyU / E.massU) n 5
      ∧ zetaExcess (E.commEnergyU / E.massU) n 5
        ≤ 31 / (n : ℝ) ^ 4 * zetaExcess (E.commEnergyU / E.massU) n 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_five_one_window hn' h_half E.h_takahashi

/-! ### Iteration 42: commutator `δ(5)` sandwiched by the commutator `δ(2)` -/

/-- **Conditional** (`n/2 ≤ λ₁` is a hypothesis; `λ₁ ≤ n` is the Takahashi field): with
`q = ‖[D,u]‖²/‖u‖²`, `(5/(2n³)) δ_q(2) ≤ δ_q(5) ≤ (31/(3n³)) δ_q(2)`.
Algebra; proves nothing about Yau. -/
theorem commutator_zeta_five_two_window {n : ℕ} (E : ConnesEigenData n) (hn : 0 < n)
    (h_half : (n : ℝ) / 2 ≤ E.lam1) :
    5 / (2 * (n : ℝ) ^ 3) * zetaExcess (E.commEnergyU / E.massU) n 2
        ≤ zetaExcess (E.commEnergyU / E.massU) n 5
      ∧ zetaExcess (E.commEnergyU / E.massU) n 5
        ≤ 31 / (3 * (n : ℝ) ^ 3) * zetaExcess (E.commEnergyU / E.massU) n 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_five_two_window hn' h_half E.h_takahashi

/-! ### Iteration 43: commutator `δ(5)` sandwiched by the commutator `δ(3)` -/

/-- **Conditional** (`n/2 ≤ λ₁` is a hypothesis; `λ₁ ≤ n` is the Takahashi field): with
`q = ‖[D,u]‖²/‖u‖²`, `(5/(3n²)) δ_q(3) ≤ δ_q(5) ≤ (31/(7n²)) δ_q(3)`.
Algebra; proves nothing about Yau. -/
theorem commutator_zeta_five_three_window {n : ℕ} (E : ConnesEigenData n) (hn : 0 < n)
    (h_half : (n : ℝ) / 2 ≤ E.lam1) :
    5 / (3 * (n : ℝ) ^ 2) * zetaExcess (E.commEnergyU / E.massU) n 3
        ≤ zetaExcess (E.commEnergyU / E.massU) n 5
      ∧ zetaExcess (E.commEnergyU / E.massU) n 5
        ≤ 31 / (7 * (n : ℝ) ^ 2) * zetaExcess (E.commEnergyU / E.massU) n 3 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_five_three_window hn' h_half E.h_takahashi

/-! ### Iteration 44: commutator `δ(6)` sandwiched by the commutator `δ(5)` -/

/-- **Conditional** (`n/2 ≤ λ₁` is a hypothesis; `λ₁ ≤ n` is the Takahashi field): with
`q = ‖[D,u]‖²/‖u‖²`, `(6/(5n)) δ_q(5) ≤ δ_q(6) ≤ (63/(31n)) δ_q(5)`.
Algebra; proves nothing about Yau. -/
theorem commutator_zeta_six_five_window {n : ℕ} (E : ConnesEigenData n) (hn : 0 < n)
    (h_half : (n : ℝ) / 2 ≤ E.lam1) :
    6 / (5 * (n : ℝ)) * zetaExcess (E.commEnergyU / E.massU) n 5
        ≤ zetaExcess (E.commEnergyU / E.massU) n 6
      ∧ zetaExcess (E.commEnergyU / E.massU) n 6
        ≤ 63 / (31 * (n : ℝ)) * zetaExcess (E.commEnergyU / E.massU) n 5 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_six_five_window hn' h_half E.h_takahashi

/-! ### Iteration 45: commutator `δ(6)` sandwiched by the commutator `δ(1)` -/

/-- **Conditional** (`n/2 ≤ λ₁` is a hypothesis; `λ₁ ≤ n` is the Takahashi field): with
`q = ‖[D,u]‖²/‖u‖²`, `(6/n⁵) δ_q(1) ≤ δ_q(6) ≤ (63/n⁵) δ_q(1)`.
Algebra; proves nothing about Yau. -/
theorem commutator_zeta_six_one_window {n : ℕ} (E : ConnesEigenData n) (hn : 0 < n)
    (h_half : (n : ℝ) / 2 ≤ E.lam1) :
    6 / (n : ℝ) ^ 5 * zetaExcess (E.commEnergyU / E.massU) n 1
        ≤ zetaExcess (E.commEnergyU / E.massU) n 6
      ∧ zetaExcess (E.commEnergyU / E.massU) n 6
        ≤ 63 / (n : ℝ) ^ 5 * zetaExcess (E.commEnergyU / E.massU) n 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_six_one_window hn' h_half E.h_takahashi

/-! ### Iteration 46: commutator `δ(6)` sandwiched by the commutator `δ(2)` -/

/-- **Conditional** (`n/2 ≤ λ₁` is a hypothesis; `λ₁ ≤ n` is the Takahashi field): with
`q = ‖[D,u]‖²/‖u‖²`, `(3/n⁴) δ_q(2) ≤ δ_q(6) ≤ (21/n⁴) δ_q(2)`.
Algebra; proves nothing about Yau. -/
theorem commutator_zeta_six_two_window {n : ℕ} (E : ConnesEigenData n) (hn : 0 < n)
    (h_half : (n : ℝ) / 2 ≤ E.lam1) :
    3 / (n : ℝ) ^ 4 * zetaExcess (E.commEnergyU / E.massU) n 2
        ≤ zetaExcess (E.commEnergyU / E.massU) n 6
      ∧ zetaExcess (E.commEnergyU / E.massU) n 6
        ≤ 21 / (n : ℝ) ^ 4 * zetaExcess (E.commEnergyU / E.massU) n 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_six_two_window hn' h_half E.h_takahashi

/-! ### Iteration 47: commutator `δ(6)` sandwiched by the commutator `δ(3)` -/

/-- **Conditional** (`n/2 ≤ λ₁` is a hypothesis; `λ₁ ≤ n` is the Takahashi field): with
`q = ‖[D,u]‖²/‖u‖²`, `(2/n³) δ_q(3) ≤ δ_q(6) ≤ (9/n³) δ_q(3)`.
Algebra; proves nothing about Yau. -/
theorem commutator_zeta_six_three_window {n : ℕ} (E : ConnesEigenData n) (hn : 0 < n)
    (h_half : (n : ℝ) / 2 ≤ E.lam1) :
    2 / (n : ℝ) ^ 3 * zetaExcess (E.commEnergyU / E.massU) n 3
        ≤ zetaExcess (E.commEnergyU / E.massU) n 6
      ∧ zetaExcess (E.commEnergyU / E.massU) n 6
        ≤ 9 / (n : ℝ) ^ 3 * zetaExcess (E.commEnergyU / E.massU) n 3 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_six_three_window hn' h_half E.h_takahashi

/-! ### Iteration 48: commutator `δ(6)` sandwiched by the commutator `δ(4)` -/

/-- **Conditional** (`n/2 ≤ λ₁` is a hypothesis; `λ₁ ≤ n` is the Takahashi field): with
`q = ‖[D,u]‖²/‖u‖²`, `(3/(2n²)) δ_q(4) ≤ δ_q(6) ≤ (21/(5n²)) δ_q(4)`.
Algebra; proves nothing about Yau. -/
theorem commutator_zeta_six_four_window {n : ℕ} (E : ConnesEigenData n) (hn : 0 < n)
    (h_half : (n : ℝ) / 2 ≤ E.lam1) :
    3 / (2 * (n : ℝ) ^ 2) * zetaExcess (E.commEnergyU / E.massU) n 4
        ≤ zetaExcess (E.commEnergyU / E.massU) n 6
      ∧ zetaExcess (E.commEnergyU / E.massU) n 6
        ≤ 21 / (5 * (n : ℝ) ^ 2) * zetaExcess (E.commEnergyU / E.massU) n 4 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_six_four_window hn' h_half E.h_takahashi

/-! ### Iteration 49: commutator `δ(7)` sandwiched by the commutator `δ(6)` -/

/-- **Conditional** (`n/2 ≤ λ₁` is a hypothesis; `λ₁ ≤ n` is the Takahashi field): with
`q = ‖[D,u]‖²/‖u‖²`, `(7/(6n)) δ_q(6) ≤ δ_q(7) ≤ (127/(63n)) δ_q(6)`.
Algebra; proves nothing about Yau. -/
theorem commutator_zeta_seven_six_window {n : ℕ} (E : ConnesEigenData n) (hn : 0 < n)
    (h_half : (n : ℝ) / 2 ≤ E.lam1) :
    7 / (6 * (n : ℝ)) * zetaExcess (E.commEnergyU / E.massU) n 6
        ≤ zetaExcess (E.commEnergyU / E.massU) n 7
      ∧ zetaExcess (E.commEnergyU / E.massU) n 7
        ≤ 127 / (63 * (n : ℝ)) * zetaExcess (E.commEnergyU / E.massU) n 6 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_seven_six_window hn' h_half E.h_takahashi

/-! ### Iteration 50: commutator `δ(8)` sandwiched by the commutator `δ(7)` -/

/-- **Conditional** (`n/2 ≤ λ₁` is a hypothesis; `λ₁ ≤ n` is the Takahashi field): with
`q = ‖[D,u]‖²/‖u‖²`, `(8/(7n)) δ_q(7) ≤ δ_q(8) ≤ (255/(127n)) δ_q(7)`.
Algebra; proves nothing about Yau. -/
theorem commutator_zeta_eight_seven_window {n : ℕ} (E : ConnesEigenData n) (hn : 0 < n)
    (h_half : (n : ℝ) / 2 ≤ E.lam1) :
    8 / (7 * (n : ℝ)) * zetaExcess (E.commEnergyU / E.massU) n 7
        ≤ zetaExcess (E.commEnergyU / E.massU) n 8
      ∧ zetaExcess (E.commEnergyU / E.massU) n 8
        ≤ 255 / (127 * (n : ℝ)) * zetaExcess (E.commEnergyU / E.massU) n 7 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_eight_seven_window hn' h_half E.h_takahashi


/-! ### Iteration 51: commutator `δ(9)` sandwiched by the commutator `δ(8)` -/

/-- **Conditional** (`n/2 ≤ λ₁` is a hypothesis; `λ₁ ≤ n` is the Takahashi field): with
`q = ‖[D,u]‖²/‖u‖²`, `(9/(8n)) δ_q(8) ≤ δ_q(9) ≤ (511/(255n)) δ_q(8)`.
Algebra; proves nothing about Yau. -/
theorem commutator_zeta_nine_eight_window {n : ℕ} (E : ConnesEigenData n) (hn : 0 < n)
    (h_half : (n : ℝ) / 2 ≤ E.lam1) :
    9 / (8 * (n : ℝ)) * zetaExcess (E.commEnergyU / E.massU) n 8
        ≤ zetaExcess (E.commEnergyU / E.massU) n 9
      ∧ zetaExcess (E.commEnergyU / E.massU) n 9
        ≤ 511 / (255 * (n : ℝ)) * zetaExcess (E.commEnergyU / E.massU) n 8 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_nine_eight_window hn' h_half E.h_takahashi

/-! ### Iteration 52: commutator `δ(10)` sandwiched by the commutator `δ(9)` -/

/-- **Conditional** (`n/2 ≤ λ₁` is a hypothesis; `λ₁ ≤ n` is the Takahashi field): with
`q = ‖[D,u]‖²/‖u‖²`, `(10/(9n)) δ_q(9) ≤ δ_q(10) ≤ (1023/(511n)) δ_q(9)`.
Algebra; proves nothing about Yau. -/
theorem commutator_zeta_ten_nine_window {n : ℕ} (E : ConnesEigenData n) (hn : 0 < n)
    (h_half : (n : ℝ) / 2 ≤ E.lam1) :
    10 / (9 * (n : ℝ)) * zetaExcess (E.commEnergyU / E.massU) n 9
        ≤ zetaExcess (E.commEnergyU / E.massU) n 10
      ∧ zetaExcess (E.commEnergyU / E.massU) n 10
        ≤ 1023 / (511 * (n : ℝ)) * zetaExcess (E.commEnergyU / E.massU) n 9 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_ten_nine_window hn' h_half E.h_takahashi

/-! ### Iteration 53: commutator `δ(11)` sandwiched by the commutator `δ(10)` -/

/-- **Conditional** (`n/2 ≤ λ₁` is a hypothesis; `λ₁ ≤ n` is the Takahashi field): with
`q = ‖[D,u]‖²/‖u‖²`, `(11/(10n)) δ_q(10) ≤ δ_q(11) ≤ (2047/(1023n)) δ_q(10)`.
Algebra; proves nothing about Yau. -/
theorem commutator_zeta_eleven_ten_window {n : ℕ} (E : ConnesEigenData n) (hn : 0 < n)
    (h_half : (n : ℝ) / 2 ≤ E.lam1) :
    11 / (10 * (n : ℝ)) * zetaExcess (E.commEnergyU / E.massU) n 10
        ≤ zetaExcess (E.commEnergyU / E.massU) n 11
      ∧ zetaExcess (E.commEnergyU / E.massU) n 11
        ≤ 2047 / (1023 * (n : ℝ)) * zetaExcess (E.commEnergyU / E.massU) n 10 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_eleven_ten_window hn' h_half E.h_takahashi

/-! ### Iteration 54: commutator lower window for every natural `k ≥ 1` -/

/-- **All `k ≥ 1`** (uses only positivity of `λ₁` and `n`): with `q = ‖[D,u]‖²/‖u‖²`,
`((k+1)/(k n)) δ_q(k) ≤ δ_q(k+1)`. Algebra; proves nothing about Yau. -/
theorem commutator_zeta_succ_lower_window {n : ℕ} (E : ConnesEigenData n) (hn : 0 < n)
    (h1 : 0 < E.lam1) {k : ℕ} (hk : 0 < k) :
    ((k : ℝ) + 1) / (k * (n : ℝ)) * zetaExcess (E.commEnergyU / E.massU) n k
      ≤ zetaExcess (E.commEnergyU / E.massU) n ((k : ℝ) + 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_succ_lower_window h1 hn' hk

/-! ### Iteration 487: commutator geometric window and absolute bound -/

/-- **Conditional** (`n/2 ≤ λ₁` is a hypothesis; `λ₁ ≤ n` is the Takahashi field): with
`q = ‖[D,u]‖²/‖u‖²`, for every natural `k`,
`k n^{-(k-1)} δ_q(1) ≤ δ_q(k) ≤ k (2/n)^(k-1) δ_q(1)` and `δ_q(k) ≤ k (2/n)^(k-1)/n`.
Algebra; proves nothing about Yau. -/
theorem commutator_zeta_geom_window {n : ℕ} (E : ConnesEigenData n) (hn : 0 < n)
    (h_half : (n : ℝ) / 2 ≤ E.lam1) (k : ℕ) :
    ((k : ℝ) * (n : ℝ)⁻¹ ^ (k - 1) * zetaExcess (E.commEnergyU / E.massU) n 1
        ≤ zetaExcess (E.commEnergyU / E.massU) n k
      ∧ zetaExcess (E.commEnergyU / E.massU) n k
        ≤ (k : ℝ) * (2 / (n : ℝ)) ^ (k - 1) * zetaExcess (E.commEnergyU / E.massU) n 1)
    ∧ zetaExcess (E.commEnergyU / E.massU) n k
        ≤ (k : ℝ) * (2 / (n : ℝ)) ^ (k - 1) * (n : ℝ)⁻¹ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact ⟨zetaExcess_geom_window hn' h_half E.h_takahashi k,
    (zetaExcess_abs_geom_bound hn' h_half E.h_takahashi k).2⟩

/-! ### Iteration 488: decay of the commutator excess -/

/-- **Conditional** (`n/2 ≤ λ₁` is a hypothesis; `λ₁ ≤ n` is the Takahashi field): for
`n > 2`, with `q = ‖[D,u]‖²/‖u‖²`, `δ_q(k) → 0` as `k → ∞`. Proves nothing about Yau. -/
theorem commutator_zeta_tendsto_zero {n : ℕ} (E : ConnesEigenData n) (hn : 2 < n)
    (h_half : (n : ℝ) / 2 ≤ E.lam1) :
    Filter.Tendsto (fun k : ℕ => zetaExcess (E.commEnergyU / E.massU) n k) Filter.atTop
      (nhds 0) := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tendsto_zero hn' h_half E.h_takahashi

/-! ### Iteration 489: summed commutator excess -/

/-- **Conditional** (`n/2 ≤ λ₁` hypothesis): for `n > 2`, with `q = ‖[D,u]‖²/‖u‖²`,
`∑_k δ_q(k) = 1/(q-1) - 1/(n-1)`, and it is `> 0` iff `λ₁ < n`. Proves nothing about Yau. -/
theorem commutator_zeta_hasSum {n : ℕ} (E : ConnesEigenData n) (hn : 2 < n)
    (h_half : (n : ℝ) / 2 ≤ E.lam1) :
    HasSum (fun k : ℕ => zetaExcess (E.commEnergyU / E.massU) n k)
        (1 / (E.lam1 - 1) - 1 / ((n : ℝ) - 1))
      ∧ (0 < ∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k ↔ E.lam1 < n) := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact ⟨zetaExcess_hasSum hn' h_half, zetaExcess_tsum_pos_iff hn' h_half⟩

/-! ### Iteration 490: summed commutator excess vs. the gap -/

/-- **Conditional** (`n/2 ≤ λ₁` hypothesis, `λ₁ ≤ n` from `ConnesEigenData`): with
`q = ‖[D,u]‖²/‖u‖²`, `(n-λ₁)/(n-1)² ≤ ∑_k δ_q(k) ≤ 2(n-λ₁)/((n-2)(n-1))`. Proves nothing
about Yau. -/
theorem commutator_zeta_tsum_gap_bounds {n : ℕ} (E : ConnesEigenData n) (hn : 2 < n)
    (h_half : (n : ℝ) / 2 ≤ E.lam1) :
    ((n : ℝ) - E.lam1) / ((n : ℝ) - 1) ^ 2
        ≤ ∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k
      ∧ ∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k
        ≤ 2 * ((n : ℝ) - E.lam1) / (((n : ℝ) - 2) * ((n : ℝ) - 1)) := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tsum_gap_bounds hn' h_half E.h_takahashi

/-! ### Iteration 491: conditional rigidity from vanishing summed commutator excess -/

/-- **Conditional** (hypotheses `n/2 ≤ λ₁` and `∑_k δ_q(k) = 0`, `q = ‖[D,u]‖²/‖u‖²`):
then `λ₁ = n`. The vanishing hypothesis is exactly the missing analytic input; proves
nothing about Yau unconditionally. -/
theorem commutator_zeta_tsum_zero_closes_gap {n : ℕ} (E : ConnesEigenData n) (hn : 2 < n)
    (h_half : (n : ℝ) / 2 ≤ E.lam1)
    (h_zero : ∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k = 0) :
    E.lam1 = n := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient] at h_zero
  exact (zetaExcess_tsum_eq_zero_iff hn' h_half).1 h_zero

/-! ### Iteration 492: commutator data recovers `λ₁` from the summed excess -/

/-- With `q = ‖[D,u]‖²/‖u‖²` and `S = ∑_k δ_q(k)` (hypotheses `n > 2`, `λ₁ ≥ n/2`):
`λ₁ = 1 + (n-1)/(1 + (n-1) S)`. Bookkeeping only; does not close the gap. -/
theorem commutator_zeta_tsum_inversion {n : ℕ} (E : ConnesEigenData n) (hn : 2 < n)
    (h_half : (n : ℝ) / 2 ≤ E.lam1) :
    E.lam1 = 1 + ((n : ℝ) - 1) /
      (1 + ((n : ℝ) - 1) * ∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k) := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tsum_inversion hn' h_half

/-! ### Iteration 493: exact gap from commutator data -/

/-- With `q = ‖[D,u]‖²/‖u‖²`, `S = ∑_k δ_q(k)`, `n > 2`, `λ₁ ≥ n/2`:
`n - λ₁ = (n-1)² S/(1 + (n-1) S)`. Bookkeeping only; does not close the gap. -/
theorem commutator_zeta_tsum_gap_formula {n : ℕ} (E : ConnesEigenData n) (hn : 2 < n)
    (h_half : (n : ℝ) / 2 ≤ E.lam1) :
    (n : ℝ) - E.lam1 = ((n : ℝ) - 1) ^ 2 * (∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k)
      / (1 + ((n : ℝ) - 1) * ∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k) := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tsum_gap_formula hn' h_half

/-! ### Iteration 494: uniform window bound from commutator data -/

/-- With `q = ‖[D,u]‖²/‖u‖²`, `n > 2`, `λ₁ ≥ n/2`: `∑_k δ_q(k) ≤ n/((n-2)(n-1))`.
A priori bound only; does not close the gap. -/
theorem commutator_zeta_tsum_le_half_window {n : ℕ} (E : ConnesEigenData n) (hn : 2 < n)
    (h_half : (n : ℝ) / 2 ≤ E.lam1) :
    ∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k
      ≤ (n : ℝ) / (((n : ℝ) - 2) * ((n : ℝ) - 1)) := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tsum_le_half_window hn' h_half

/-! ### Iteration 495: linear gap control from commutator data -/

/-- With `q = ‖[D,u]‖²/‖u‖²`, `n > 2`, `λ₁ ≥ n/2`: `n - λ₁ ≤ (n-1)² ∑_k δ_q(k)`.
Bookkeeping only; does not close the gap. -/
theorem commutator_zeta_tsum_linear_gap {n : ℕ} (E : ConnesEigenData n) (hn : 2 < n)
    (h_half : (n : ℝ) / 2 ≤ E.lam1) :
    (n : ℝ) - E.lam1
      ≤ ((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tsum_linear_gap hn' h_half

/-! ### Iteration 496: quadratic upper control from commutator data -/

/-- With `q = ‖[D,u]‖²/‖u‖²`, `n > 2`, `λ₁ ≥ n/2`:
`(n-1)² ∑_k δ_q(k) ≤ (n - λ₁) + 2(n - λ₁)²/(n - 2)`. Bookkeeping only; does not close the gap. -/
theorem commutator_zeta_tsum_quadratic_upper {n : ℕ} (E : ConnesEigenData n) (hn : 2 < n)
    (h_half : (n : ℝ) / 2 ≤ E.lam1) :
    ((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k
      ≤ ((n : ℝ) - E.lam1) + 2 * ((n : ℝ) - E.lam1) ^ 2 / ((n : ℝ) - 2) := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tsum_quadratic_upper hn' h_half

/-! ### Iteration 497: commutator form of the quadratic-saturation rigidity -/

/-- With `q = ‖[D,u]‖²/‖u‖²`, `n > 2`, `λ₁ > n/2`: if the quadratic upper bound is saturated
(an explicit **hypothesis**), then `λ₁ = n`. Conditional only; does not prove Yau. -/
theorem commutator_zeta_tsum_quadratic_rigidity {n : ℕ} (E : ConnesEigenData n) (hn : 2 < n)
    (h_half : (n : ℝ) / 2 < E.lam1)
    (h_sat : ((n : ℝ) - E.lam1) + 2 * ((n : ℝ) - E.lam1) ^ 2 / ((n : ℝ) - 2)
      ≤ ((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k) :
    E.lam1 = n := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient] at h_sat
  exact zetaExcess_tsum_quadratic_rigidity hn' h_half h_sat

/-! ### Iteration 500: commutator form of the cubic lower bound and cubic rigidity -/

/-- With `q = ‖[D,u]‖²/‖u‖²`, `n > 2`, `n/2 ≤ λ₁ ≤ n`, `g = n - λ₁`:
`g + g²/(n-1) + g³/(n-1)² ≤ (n-1)² ∑_k δ_q(k)`. Bookkeeping only; does not close the gap. -/
theorem commutator_zeta_tsum_cubic_lower {n : ℕ} (E : ConnesEigenData n) (hn : 2 < n)
    (h_half : (n : ℝ) / 2 ≤ E.lam1) (h_le : E.lam1 ≤ n) :
    ((n : ℝ) - E.lam1) + ((n : ℝ) - E.lam1) ^ 2 / ((n : ℝ) - 1)
        + ((n : ℝ) - E.lam1) ^ 3 / ((n : ℝ) - 1) ^ 2
      ≤ ((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tsum_cubic_lower hn' h_half h_le

/-- With `q = ‖[D,u]‖²/‖u‖²`, `n > 2`, `λ₁ ≥ n/2`: if the cubic lower bound is saturated
(an explicit **hypothesis**), then `λ₁ = n`. Conditional only; does not prove Yau. -/
theorem commutator_zeta_tsum_cubic_rigidity {n : ℕ} (E : ConnesEigenData n) (hn : 2 < n)
    (h_half : (n : ℝ) / 2 ≤ E.lam1)
    (h_sat : ((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k
      ≤ ((n : ℝ) - E.lam1) + ((n : ℝ) - E.lam1) ^ 2 / ((n : ℝ) - 1)
        + ((n : ℝ) - E.lam1) ^ 3 / ((n : ℝ) - 1) ^ 2) :
    E.lam1 = n := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient] at h_sat
  exact zetaExcess_tsum_cubic_rigidity hn' h_half h_sat

/-! ### Iteration 501: commutator form of the quartic lower bound -/

/-- With `q = ‖[D,u]‖²/‖u‖²`, `n > 2`, `n/2 ≤ λ₁ ≤ n`, `g = n - λ₁`:
`g + g²/(n-1) + g³/(n-1)² + g⁴/(n-1)³ ≤ (n-1)² ∑_k δ_q(k)`.
Bookkeeping only; does not close the gap. -/
theorem commutator_zeta_tsum_quartic_lower {n : ℕ} (E : ConnesEigenData n) (hn : 2 < n)
    (h_half : (n : ℝ) / 2 ≤ E.lam1) (h_le : E.lam1 ≤ n) :
    ((n : ℝ) - E.lam1) + ((n : ℝ) - E.lam1) ^ 2 / ((n : ℝ) - 1)
        + ((n : ℝ) - E.lam1) ^ 3 / ((n : ℝ) - 1) ^ 2
        + ((n : ℝ) - E.lam1) ^ 4 / ((n : ℝ) - 1) ^ 3
      ≤ ((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tsum_quartic_lower hn' h_half h_le

/-! ### Iteration 502: commutator form of the quintic lower bound -/

/-- With `q = ‖[D,u]‖²/‖u‖²`, `n > 2`, `n/2 ≤ λ₁ ≤ n`, `g = n - λ₁`:
`g + g²/(n-1) + g³/(n-1)² + g⁴/(n-1)³ + g⁵/(n-1)⁴ ≤ (n-1)² ∑_k δ_q(k)`.
Bookkeeping only; does not close the gap. -/
theorem commutator_zeta_tsum_quintic_lower {n : ℕ} (E : ConnesEigenData n) (hn : 2 < n)
    (h_half : (n : ℝ) / 2 ≤ E.lam1) (h_le : E.lam1 ≤ n) :
    ((n : ℝ) - E.lam1) + ((n : ℝ) - E.lam1) ^ 2 / ((n : ℝ) - 1)
        + ((n : ℝ) - E.lam1) ^ 3 / ((n : ℝ) - 1) ^ 2
        + ((n : ℝ) - E.lam1) ^ 4 / ((n : ℝ) - 1) ^ 3
        + ((n : ℝ) - E.lam1) ^ 5 / ((n : ℝ) - 1) ^ 4
      ≤ ((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tsum_quintic_lower hn' h_half h_le

/-! ### Iteration 503: commutator form of the all-order lower bound -/

/-- With `q = ‖[D,u]‖²/‖u‖²`, `n > 2`, `n/2 ≤ λ₁ ≤ n`, `g = n - λ₁`, for every `m`:
`∑_{j<m} g^{j+1}/(n-1)^j ≤ (n-1)² ∑_k δ_q(k)`. Bookkeeping only; does not close the gap. -/
theorem commutator_zeta_tsum_allorder_lower {n : ℕ} (E : ConnesEigenData n) (hn : 2 < n)
    (h_half : (n : ℝ) / 2 ≤ E.lam1) (h_le : E.lam1 ≤ n) (m : ℕ) :
    ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j
      ≤ ((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tsum_allorder_lower hn' h_half h_le m

/-! ### Iteration 504: commutator form of the exact geometric series -/

/-- With `q = ‖[D,u]‖²/‖u‖²`, `n > 2`, `n/2 ≤ λ₁ ≤ n`, `g = n - λ₁`:
`∑_{j≥0} g^{j+1}/(n-1)^j = (n-1)² ∑_k δ_q(k)` (HasSum). Bookkeeping only; not Yau. -/
theorem commutator_zeta_geometric_hasSum {n : ℕ} (E : ConnesEigenData n) (hn : 2 < n)
    (h_half : (n : ℝ) / 2 ≤ E.lam1) (h_le : E.lam1 ≤ n) :
    HasSum (fun j : ℕ => ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j)
      (((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k) := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tsum_geometric_hasSum hn' h_half h_le

/-! ### Iteration 505: commutator form of all-order rigidity -/

/-- With `q = ‖[D,u]‖²/‖u‖²`, `n > 2`, `n/2 ≤ λ₁ ≤ n`: if some truncation
`∑_{j<m} g^{j+1}/(n-1)^j` saturates `(n-1)² ∑_k δ_q(k)`, then `λ₁ = n`.
Conditional on `h_sat`; it does not prove Yau. -/
theorem commutator_zeta_allorder_rigidity {n : ℕ} (E : ConnesEigenData n) (hn : 2 < n)
    (h_half : (n : ℝ) / 2 ≤ E.lam1) (h_le : E.lam1 ≤ n) (m : ℕ)
    (h_sat : ((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k
      ≤ ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j) :
    E.lam1 = n := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient] at h_sat
  exact zetaExcess_tsum_allorder_rigidity hn' h_half h_le m h_sat

/-! ### Iteration 506: commutator form of geometric remainder decay -/

/-- With `q = ‖[D,u]‖²/‖u‖²`, `n > 2`, `n/2 ≤ λ₁ ≤ n`: the order-`m` remainder decays at
rate `(n/(2(n-1)))^m`. Elementary; it does not prove Yau. -/
theorem commutator_zeta_remainder_geometric_decay {n : ℕ} (E : ConnesEigenData n)
    (hn : 2 < n) (h_half : (n : ℝ) / 2 ≤ E.lam1) (h_le : E.lam1 ≤ n) (m : ℕ) :
    ((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k
        - ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j
      ≤ ((n : ℝ) - 1) ^ 2 * (∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k)
          * ((n : ℝ) / (2 * ((n : ℝ) - 1))) ^ m := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tsum_remainder_geometric_decay hn' h_half h_le m

/-! ### Iteration 507: commutator form of the one-step remainder recursion -/

/-- With `q = ‖[D,u]‖²/‖u‖²`, `n > 2`, `n/2 ≤ λ₁`: `R_{m+1} = R_m · (n - λ₁)/(n - 1)`.
Elementary; it does not prove Yau. -/
theorem commutator_zeta_remainder_step {n : ℕ} (E : ConnesEigenData n)
    (hn : 2 < n) (h_half : (n : ℝ) / 2 ≤ E.lam1) (m : ℕ) :
    ((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k
        - ∑ j ∈ Finset.range (m + 1), ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j
      = (((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k
          - ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j)
        * (((n : ℝ) - E.lam1) / ((n : ℝ) - 1)) := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tsum_remainder_step hn' h_half m

/-! ### Iteration 508: commutator form of strict remainder decrease -/

/-- With `q = ‖[D,u]‖²/‖u‖²`, `n > 2`, `n/2 ≤ λ₁ < n`: `R_{m+1} < R_m`.
Elementary; it does not prove Yau. -/
theorem commutator_zeta_remainder_strict_decrease {n : ℕ} (E : ConnesEigenData n)
    (hn : 2 < n) (h_half : (n : ℝ) / 2 ≤ E.lam1) (h_lt : E.lam1 < n) (m : ℕ) :
    ((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k
        - ∑ j ∈ Finset.range (m + 1), ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j
      < ((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k
          - ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tsum_remainder_strict_decrease hn' h_half h_lt m

/-! ### Iteration 509: commutator form of strict antitonicity -/

/-- With `q = ‖[D,u]‖²/‖u‖²`, `n > 2`, `n/2 ≤ λ₁ < n`: `m ↦ R_m` is `StrictAnti`.
Elementary; it does not prove Yau. -/
theorem commutator_zeta_remainder_strictAnti {n : ℕ} (E : ConnesEigenData n)
    (hn : 2 < n) (h_half : (n : ℝ) / 2 ≤ E.lam1) (h_lt : E.lam1 < n) :
    StrictAnti fun m : ℕ =>
      ((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k
        - ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j :=
  strictAnti_nat_of_succ_lt fun m => commutator_zeta_remainder_strict_decrease E hn h_half h_lt m

/-! ### Iteration 510: commutator form of remainder convergence -/

/-- With `q = ‖[D,u]‖²/‖u‖²`, `n > 2`, `n/2 ≤ λ₁ ≤ n`: `R_m → 0`.
Elementary; it does not prove Yau. -/
theorem commutator_zeta_remainder_tendsto_zero {n : ℕ} (E : ConnesEigenData n)
    (hn : 2 < n) (h_half : (n : ℝ) / 2 ≤ E.lam1) (h_le : E.lam1 ≤ n) :
    Filter.Tendsto (fun m : ℕ =>
      ((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k
        - ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j)
      Filter.atTop (nhds 0) := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tsum_remainder_tendsto_zero hn' h_half h_le

/-! ### Iteration 511: commutator form of remainder rigidity -/

/-- With `q = ‖[D,u]‖²/‖u‖²`, `n > 2`, `n/2 ≤ λ₁ ≤ n`: `R_m = 0 ↔ λ₁ = n`.
Elementary; it does not prove Yau. -/
theorem commutator_zeta_remainder_eq_zero_iff {n : ℕ} (E : ConnesEigenData n)
    (hn : 2 < n) (h_half : (n : ℝ) / 2 ≤ E.lam1) (h_le : E.lam1 ≤ n) (m : ℕ) :
    ((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k
        - ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j = 0
      ↔ E.lam1 = n := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tsum_remainder_eq_zero_iff hn' h_half h_le m

/-! ### Iteration 512: commutator form of the uniform remainder bound -/

/-- With `q = ‖[D,u]‖²/‖u‖²`, `n > 2`, `n/2 ≤ λ₁ ≤ n`:
`R_m ≤ 2(n-1)(n-λ₁)^{m+1}/((n-1)^m (n-2))`. Elementary; it does not prove Yau. -/
theorem commutator_zeta_remainder_uniform_bound {n : ℕ} (E : ConnesEigenData n)
    (hn : 2 < n) (h_half : (n : ℝ) / 2 ≤ E.lam1) (h_le : E.lam1 ≤ n) (m : ℕ) :
    ((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k
        - ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j
      ≤ 2 * ((n : ℝ) - 1) * ((n : ℝ) - E.lam1) ^ (m + 1)
          / (((n : ℝ) - 1) ^ m * ((n : ℝ) - 2)) := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tsum_remainder_uniform_bound hn' h_half h_le m

/-! ### Iteration 513: commutator form of the remainder lower bound -/

/-- With `q = ‖[D,u]‖²/‖u‖²`, `n > 2`, `n/2 ≤ λ₁ ≤ n`: `(n-λ₁)^{m+1}/(n-1)^m ≤ R_m`.
Elementary; it does not prove Yau. -/
theorem commutator_zeta_remainder_lower_bound {n : ℕ} (E : ConnesEigenData n)
    (hn : 2 < n) (h_half : (n : ℝ) / 2 ≤ E.lam1) (h_le : E.lam1 ≤ n) (m : ℕ) :
    ((n : ℝ) - E.lam1) ^ (m + 1) / ((n : ℝ) - 1) ^ m
      ≤ ((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k
        - ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tsum_remainder_lower_bound hn' h_half h_le m

/-! ### Iteration 514: commutator form of the exact remainder ratio -/

/-- With `q = ‖[D,u]‖²/‖u‖²`, `n > 2`, `λ₁ ≥ n/2`: `(λ₁-1) R_m = (n-1)(n-λ₁)^{m+1}/(n-1)^m`.
Elementary; it does not prove Yau. -/
theorem commutator_zeta_remainder_ratio {n : ℕ} (E : ConnesEigenData n)
    (hn : 2 < n) (h_half : (n : ℝ) / 2 ≤ E.lam1) (m : ℕ) :
    (E.lam1 - 1) * (((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k
        - ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j)
      = ((n : ℝ) - 1) * (((n : ℝ) - E.lam1) ^ (m + 1) / ((n : ℝ) - 1) ^ m) := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tsum_remainder_ratio hn' h_half m

/-! ### Iteration 515: commutator form of the remainder-lower gap rigidity -/

/-- With `q = ‖[D,u]‖²/‖u‖²`, `n > 2`, `λ₁ ≥ n/2`: the remainder lower bound
`R_m = (n-λ₁)^{m+1}/(n-1)^m` is attained iff `λ₁ = n`. Elementary; it does not prove Yau. -/
theorem commutator_zeta_remainder_eq_lower_iff {n : ℕ} (E : ConnesEigenData n)
    (hn : 2 < n) (h_half : (n : ℝ) / 2 ≤ E.lam1) (m : ℕ) :
    ((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k
        - ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j
        = ((n : ℝ) - E.lam1) ^ (m + 1) / ((n : ℝ) - 1) ^ m ↔ E.lam1 = n := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tsum_remainder_eq_lower_iff hn' h_half m

/-! ### Iteration 516: commutator form of the uniform-bound equality case -/

/-- With `q = ‖[D,u]‖²/‖u‖²`, `n > 2`, `λ₁ ≥ n/2`: the uniform bound
`R_m ≤ 2(n-1)(n-λ₁)^{m+1}/((n-1)^m (n-2))` is attained iff `λ₁ = n/2` or `λ₁ = n`.
Elementary; it does not prove Yau. -/
theorem commutator_zeta_remainder_eq_uniform_iff {n : ℕ} (E : ConnesEigenData n)
    (hn : 2 < n) (h_half : (n : ℝ) / 2 ≤ E.lam1) (m : ℕ) :
    ((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k
        - ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j
        = 2 * ((n : ℝ) - 1) * ((n : ℝ) - E.lam1) ^ (m + 1)
          / (((n : ℝ) - 1) ^ m * ((n : ℝ) - 2))
      ↔ E.lam1 = (n : ℝ) / 2 ∨ E.lam1 = n := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tsum_remainder_eq_uniform_iff hn' h_half m

/-! ### Iteration 517: commutator form of remainder antitonicity -/

/-- For two eigendata `E, F` with `n > 2` and `n/2 ≤ λ₁(E) ≤ λ₁(F) ≤ n`, the all-order
remainder of `q_F = ‖[D,u]‖²/‖u‖²` is at most that of `q_E`. Elementary; it does not prove Yau. -/
theorem commutator_zeta_remainder_antitone {n : ℕ} (E F : ConnesEigenData n)
    (hn : 2 < n) (h_half : (n : ℝ) / 2 ≤ E.lam1) (hEF : E.lam1 ≤ F.lam1) (hF : F.lam1 ≤ n)
    (m : ℕ) :
    ((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess (F.commEnergyU / F.massU) n k
        - ∑ j ∈ Finset.range m, ((n : ℝ) - F.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j
      ≤ ((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k
        - ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient, commutator_rayleigh_quotient]
  exact zetaExcess_tsum_remainder_antitone hn' h_half hEF hF m

/-! ### Iteration 518: commutator form of strict remainder antitonicity -/

/-- For eigendata `E, F` with `n > 2` and `n/2 ≤ λ₁(E) < λ₁(F) ≤ n`, the all-order remainder
of `q_F = ‖[D,u]‖²/‖u‖²` is strictly below that of `q_E`. Elementary; it does not prove Yau. -/
theorem commutator_zeta_remainder_strictAnti_lam {n : ℕ} (E F : ConnesEigenData n)
    (hn : 2 < n) (h_half : (n : ℝ) / 2 ≤ E.lam1) (hEF : E.lam1 < F.lam1) (hF : F.lam1 ≤ n)
    (m : ℕ) :
    ((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess (F.commEnergyU / F.massU) n k
        - ∑ j ∈ Finset.range m, ((n : ℝ) - F.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j
      < ((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k
        - ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient, commutator_rayleigh_quotient]
  exact zetaExcess_tsum_remainder_strictAnti_lam hn' h_half hEF hF m

/-! ### Iteration 519: commutator remainder determines `λ₁` -/

/-- For eigendata `E, F` with `n > 2` and `λ₁(E), λ₁(F) ∈ [n/2, n]`, equal all-order remainders
of the commutator quotients force `λ₁(E) = λ₁(F)`. Elementary; it does not prove Yau. -/
theorem commutator_zeta_remainder_inj_lam {n : ℕ} (E F : ConnesEigenData n) (hn : 2 < n)
    (hE : (n : ℝ) / 2 ≤ E.lam1) (hE' : E.lam1 ≤ n) (hF : (n : ℝ) / 2 ≤ F.lam1)
    (hF' : F.lam1 ≤ n) (m : ℕ)
    (h : ((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k
        - ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j
      = ((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess (F.commEnergyU / F.massU) n k
        - ∑ j ∈ Finset.range m, ((n : ℝ) - F.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j) :
    E.lam1 = F.lam1 := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient, commutator_rayleigh_quotient] at h
  exact zetaExcess_tsum_remainder_inj_lam hn' hE hE' hF hF' m h

/-! ### Iteration 521: commutator remainder order reflects `λ₁` order -/

/-- For eigendata `E, F` with `n > 2` and `λ₁(E), λ₁(F) ∈ [n/2, n]`, the all-order remainder of
`q_E` is below that of `q_F` iff `λ₁(F) < λ₁(E)`. Elementary; it does not prove Yau. -/
theorem commutator_zeta_remainder_lt_iff {n : ℕ} (E F : ConnesEigenData n) (hn : 2 < n)
    (hE : (n : ℝ) / 2 ≤ E.lam1) (hE' : E.lam1 ≤ n) (hF : (n : ℝ) / 2 ≤ F.lam1)
    (hF' : F.lam1 ≤ n) (m : ℕ) :
    ((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k
        - ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j
      < ((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess (F.commEnergyU / F.massU) n k
        - ∑ j ∈ Finset.range m, ((n : ℝ) - F.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j
      ↔ F.lam1 < E.lam1 := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient, commutator_rayleigh_quotient]
  exact zetaExcess_tsum_remainder_lt_iff hn' hE hE' hF hF' m

/-! ### Iteration 522: non-strict commutator remainder order reflects `λ₁` order -/

/-- For eigendata `E, F` with `n > 2` and `λ₁(E), λ₁(F) ∈ [n/2, n]`, the all-order remainder of
`q_E` is at most that of `q_F` iff `λ₁(F) ≤ λ₁(E)`. Elementary; it does not prove Yau. -/
theorem commutator_zeta_remainder_le_iff {n : ℕ} (E F : ConnesEigenData n) (hn : 2 < n)
    (hE : (n : ℝ) / 2 ≤ E.lam1) (hE' : E.lam1 ≤ n) (hF : (n : ℝ) / 2 ≤ F.lam1)
    (hF' : F.lam1 ≤ n) (m : ℕ) :
    ((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k
        - ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j
      ≤ ((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess (F.commEnergyU / F.massU) n k
        - ∑ j ∈ Finset.range m, ((n : ℝ) - F.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j
      ↔ F.lam1 ≤ E.lam1 := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient, commutator_rayleigh_quotient]
  exact zetaExcess_tsum_remainder_le_iff hn' hE hE' hF hF' m

/-! ### Iteration 523: commutator remainder bounded by its value at `λ₁ = n/2` -/

/-- For eigendata `E` with `n > 2` and `λ₁(E) ∈ [n/2, n]`, the all-order remainder of `q_E` is at
most the remainder at the window endpoint `n/2`. Elementary; it does not prove Yau. -/
theorem commutator_zeta_remainder_le_half {n : ℕ} (E : ConnesEigenData n) (hn : 2 < n)
    (hE : (n : ℝ) / 2 ≤ E.lam1) (hE' : E.lam1 ≤ n) (m : ℕ) :
    ((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k
        - ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j
      ≤ ((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess ((n : ℝ) / 2) n k
        - ∑ j ∈ Finset.range m, ((n : ℝ) - n / 2) ^ (j + 1) / ((n : ℝ) - 1) ^ j := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tsum_remainder_le_half hn' hE hE' m

/-! ### Iteration 524: strict commutator remainder bound off `λ₁ = n/2` -/

/-- For eigendata `E` with `n > 2` and `λ₁(E) ∈ (n/2, n]`, the all-order remainder of `q_E` is
strictly below the remainder at `n/2`. Elementary; it does not prove Yau. -/
theorem commutator_zeta_remainder_lt_half {n : ℕ} (E : ConnesEigenData n) (hn : 2 < n)
    (hE : (n : ℝ) / 2 < E.lam1) (hE' : E.lam1 ≤ n) (m : ℕ) :
    ((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k
        - ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j
      < ((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess ((n : ℝ) / 2) n k
        - ∑ j ∈ Finset.range m, ((n : ℝ) - n / 2) ^ (j + 1) / ((n : ℝ) - 1) ^ j := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tsum_remainder_lt_half hn' hE hE' m

/-! ### Iteration 530: commutator form of the endpoint remainder rigidity -/

/-- For eigendata `E` with `n > 2` and `λ₁(E) ∈ [n/2, n]`, the all-order remainder of
`q_E = ‖[D,u]‖²/‖u‖²` equals its value at the window endpoint `n/2` iff `λ₁ = n/2`.
Elementary; it does not prove Yau. -/
theorem commutator_zeta_remainder_eq_half_iff {n : ℕ} (E : ConnesEigenData n) (hn : 2 < n)
    (hE : (n : ℝ) / 2 ≤ E.lam1) (m : ℕ) :
    ((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k
        - ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j
      = ((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess ((n : ℝ) / 2) n k
        - ∑ j ∈ Finset.range m, ((n : ℝ) - n / 2) ^ (j + 1) / ((n : ℝ) - 1) ^ j
      ↔ E.lam1 = (n : ℝ) / 2 := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tsum_remainder_eq_half_iff hn' hE E.h_takahashi m

/-! ### Iteration 531: commutator remainder bracketed by its endpoint values -/

/-- For eigendata `E` with `n > 2` and `λ₁(E) ∈ [n/2, n]`, the all-order remainder of
`q_E = ‖[D,u]‖²/‖u‖²` lies in `[R_m(n), R_m(n/2)]`. Elementary; it does not prove Yau. -/
theorem commutator_zeta_remainder_mem_Icc {n : ℕ} (E : ConnesEigenData n) (hn : 2 < n)
    (hE : (n : ℝ) / 2 ≤ E.lam1) (m : ℕ) :
    ((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k
        - ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j
      ∈ Set.Icc
        (((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess (n : ℝ) n k
          - ∑ j ∈ Finset.range m, ((n : ℝ) - n) ^ (j + 1) / ((n : ℝ) - 1) ^ j)
        (((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess ((n : ℝ) / 2) n k
          - ∑ j ∈ Finset.range m, ((n : ℝ) - n / 2) ^ (j + 1) / ((n : ℝ) - 1) ^ j) := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tsum_remainder_mem_Icc hn' hE E.h_takahashi m

/-! ### Iteration 532: strict bracketing of the commutator remainder off the endpoints -/

/-- For eigendata `E` with `n > 2` and `λ₁(E) ∈ (n/2, n)` (the strict gap regime), the all-order
remainder of `q_E = ‖[D,u]‖²/‖u‖²` lies strictly in `(R_m(n), R_m(n/2))`. The strict inequality
`λ₁ < n` is a hypothesis. Elementary; it does not prove Yau. -/
theorem commutator_zeta_remainder_mem_Ioo {n : ℕ} (E : ConnesEigenData n) (hn : 2 < n)
    (hE : (n : ℝ) / 2 < E.lam1) (hE' : E.lam1 < n) (m : ℕ) :
    ((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k
        - ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j
      ∈ Set.Ioo
        (((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess (n : ℝ) n k
          - ∑ j ∈ Finset.range m, ((n : ℝ) - n) ^ (j + 1) / ((n : ℝ) - 1) ^ j)
        (((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess ((n : ℝ) / 2) n k
          - ∑ j ∈ Finset.range m, ((n : ℝ) - n / 2) ^ (j + 1) / ((n : ℝ) - 1) ^ j) := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tsum_remainder_mem_Ioo hn' hE hE' m

/-! ### Iteration 533: commutator remainder attains its minimum exactly at the Yau point -/

/-- For eigendata `E` with `n > 2` and `λ₁(E) ∈ [n/2, n]`, the all-order remainder of
`q_E = ‖[D,u]‖²/‖u‖²` equals its value at the Yau point `n` iff `λ₁ = n`. This is a
reformulation, not a proof: deciding the remainder equality is equivalent to Yau.
Elementary; it does not prove Yau. -/
theorem commutator_zeta_remainder_eq_right_iff {n : ℕ} (E : ConnesEigenData n) (hn : 2 < n)
    (hE : (n : ℝ) / 2 ≤ E.lam1) (m : ℕ) :
    ((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k
        - ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j
      = ((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess (n : ℝ) n k
        - ∑ j ∈ Finset.range m, ((n : ℝ) - n) ^ (j + 1) / ((n : ℝ) - 1) ^ j
      ↔ E.lam1 = (n : ℝ) := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tsum_remainder_eq_right_iff hn' hE E.h_takahashi m

/-! ### Iteration 534: the commutator remainder is strictly positive off the Yau point -/

/-- For eigendata `E` with `n > 2` and `λ₁(E) ∈ [n/2, n)` (strictness is a hypothesis), the
all-order remainder of `q_E = ‖[D,u]‖²/‖u‖²` is strictly positive. Elementary; it does not
prove Yau. -/
theorem commutator_zeta_remainder_pos {n : ℕ} (E : ConnesEigenData n) (hn : 2 < n)
    (hE : (n : ℝ) / 2 ≤ E.lam1) (hlt : E.lam1 < n) (m : ℕ) :
    0 < ((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k
        - ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tsum_remainder_pos hn' hE hlt m

/-! ### Iteration 535: commutator remainder positivity criterion -/

/-- For eigendata `E` with `n > 2` and `λ₁(E) ≥ n/2` (a hypothesis), the all-order remainder of
`q_E = ‖[D,u]‖²/‖u‖²` is positive iff `λ₁(E) < n`. Restates the gap; it does not prove Yau. -/
theorem commutator_zeta_remainder_pos_iff {n : ℕ} (E : ConnesEigenData n) (hn : 2 < n)
    (hE : (n : ℝ) / 2 ≤ E.lam1) (m : ℕ) :
    0 < ((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k
        - ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j
      ↔ E.lam1 < n := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tsum_remainder_pos_iff hn' hE E.h_takahashi m

/-! ### Iteration 536: recovering λ₁ from commutator remainders -/

/-- For eigendata `E` with `n > 2` and `n/2 ≤ λ₁(E) < n` (hypotheses), `λ₁ = n - (n-1)R_{m+1}/R_m`
for the remainders of `q_E = ‖[D,u]‖²/‖u‖²`. Elementary; it does not prove Yau. -/
theorem commutator_zeta_remainder_recover_lam {n : ℕ} (E : ConnesEigenData n) (hn : 2 < n)
    (hE : (n : ℝ) / 2 ≤ E.lam1) (hlt : E.lam1 < n) (m : ℕ) :
    E.lam1 = n - ((n : ℝ) - 1) * (((n : ℝ) - 1) ^ 2
        * ∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k
        - ∑ j ∈ Finset.range (m + 1), ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j)
      / (((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k
        - ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j) := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tsum_remainder_recover_lam hn' hE hlt m

/-! ### Iteration 537: geometric commutator remainders -/

/-- For eigendata `E` with `n > 2` and `n/2 ≤ λ₁(E)` (hypotheses), the remainders of
`q_E = ‖[D,u]‖²/‖u‖²` satisfy `R_{m+1}^2 = R_m R_{m+2}`. Elementary; it does not prove Yau. -/
theorem commutator_zeta_remainder_sq_eq_mul {n : ℕ} (E : ConnesEigenData n) (hn : 2 < n)
    (hE : (n : ℝ) / 2 ≤ E.lam1) (m : ℕ) :
    (((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k
        - ∑ j ∈ Finset.range (m + 1), ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j) ^ 2
      = (((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k
          - ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j)
        * (((n : ℝ) - 1) ^ 2 * ∑' k : ℕ, zetaExcess (E.commEnergyU / E.massU) n k
          - ∑ j ∈ Finset.range (m + 2), ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j) := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tsum_remainder_sq_eq_mul hn' hE m

/-! ### Iteration 538: multi-step shift of commutator remainders -/

/-- For eigendata `E` with `n > 2` and `n/2 ≤ λ₁(E)` (hypotheses), the remainders of
`q_E = ‖[D,u]‖²/‖u‖²` satisfy `(n-1)^k R_{m+k} = (n-λ₁)^k R_m`. It does not prove Yau. -/
theorem commutator_zeta_remainder_shift {n : ℕ} (E : ConnesEigenData n) (hn : 2 < n)
    (hE : (n : ℝ) / 2 ≤ E.lam1) (m k : ℕ) :
    ((n : ℝ) - 1) ^ k * (((n : ℝ) - 1) ^ 2 * ∑' i : ℕ, zetaExcess (E.commEnergyU / E.massU) n i
        - ∑ j ∈ Finset.range (m + k), ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j)
      = ((n : ℝ) - E.lam1) ^ k
        * (((n : ℝ) - 1) ^ 2 * ∑' i : ℕ, zetaExcess (E.commEnergyU / E.massU) n i
          - ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j) := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tsum_remainder_shift hn' hE m k

/-! ### Iteration 539: product law for commutator remainders -/

/-- For eigendata `E` with `n > 2` and `n/2 ≤ λ₁(E)` (hypotheses), the remainders of
`q_E = ‖[D,u]‖²/‖u‖²` satisfy `R_a R_b = R_c R_d` when `a + b = c + d`. It does not prove Yau. -/
theorem commutator_zeta_remainder_mul_eq_of_add_eq {n : ℕ} (E : ConnesEigenData n) (hn : 2 < n)
    (hE : (n : ℝ) / 2 ≤ E.lam1) {a b c d : ℕ} (h : a + b = c + d) :
    (((n : ℝ) - 1) ^ 2 * ∑' i : ℕ, zetaExcess (E.commEnergyU / E.massU) n i
        - ∑ j ∈ Finset.range a, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j)
      * (((n : ℝ) - 1) ^ 2 * ∑' i : ℕ, zetaExcess (E.commEnergyU / E.massU) n i
        - ∑ j ∈ Finset.range b, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j)
      = (((n : ℝ) - 1) ^ 2 * ∑' i : ℕ, zetaExcess (E.commEnergyU / E.massU) n i
        - ∑ j ∈ Finset.range c, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j)
      * (((n : ℝ) - 1) ^ 2 * ∑' i : ℕ, zetaExcess (E.commEnergyU / E.massU) n i
        - ∑ j ∈ Finset.range d, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j) := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tsum_remainder_mul_eq_of_add_eq hn' hE h

/-! ### Iteration 540: summable commutator remainders -/

/-- For eigendata `E` with `n > 2` and `n/2 ≤ λ₁(E)` (hypotheses; `λ₁ ≤ n` is the structure
field `h_takahashi`), the remainders of `q_E = ‖[D,u]‖²/‖u‖²` sum to
`(n-1)²(n-λ₁)/(λ₁-1)²`. It does not prove Yau. -/
theorem commutator_zeta_remainder_hasSum {n : ℕ} (E : ConnesEigenData n) (hn : 2 < n)
    (hE : (n : ℝ) / 2 ≤ E.lam1) :
    HasSum (fun m : ℕ => ((n : ℝ) - 1) ^ 2 * ∑' i : ℕ, zetaExcess (E.commEnergyU / E.massU) n i
        - ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j)
      (((n : ℝ) - 1) ^ 2 * ((n : ℝ) - E.lam1) / (E.lam1 - 1) ^ 2) := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tsum_remainder_hasSum hn' hE E.h_takahashi

/-! ### Iteration 541: vanishing total commutator remainder characterises `λ₁ = n` -/

/-- For eigendata `E` with `n > 2` and `n/2 ≤ λ₁(E)` (hypotheses), the total of the
remainders of `q_E = ‖[D,u]‖²/‖u‖²` vanishes iff `λ₁(E) = n`. Conditional on the
`ConnesEigenData` fields; it does not prove Yau. -/
theorem commutator_zeta_remainder_tsum_eq_zero_iff {n : ℕ} (E : ConnesEigenData n)
    (hn : 2 < n) (hE : (n : ℝ) / 2 ≤ E.lam1) :
    (∑' m : ℕ, (((n : ℝ) - 1) ^ 2 * ∑' i : ℕ, zetaExcess (E.commEnergyU / E.massU) n i
        - ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j)) = 0
      ↔ E.lam1 = n := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tsum_remainder_tsum_eq_zero_iff hn' hE E.h_takahashi

/-! ### Iteration 542: uniform bound on the total commutator remainder -/

/-- For eigendata `E` with `n > 2` and `n/2 ≤ λ₁(E)` (hypotheses), the total of the
remainders of `q_E = ‖[D,u]‖²/‖u‖²` is at most `2n(n-1)²/(n-2)²`. Conditional on the
`ConnesEigenData` fields; it does not prove Yau. -/
theorem commutator_zeta_remainder_tsum_le {n : ℕ} (E : ConnesEigenData n)
    (hn : 2 < n) (hE : (n : ℝ) / 2 ≤ E.lam1) :
    (∑' m : ℕ, (((n : ℝ) - 1) ^ 2 * ∑' i : ℕ, zetaExcess (E.commEnergyU / E.massU) n i
        - ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j))
      ≤ 2 * (n : ℝ) * ((n : ℝ) - 1) ^ 2 / ((n : ℝ) - 2) ^ 2 := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tsum_remainder_tsum_le hn' hE E.h_takahashi

/-! ### Iteration 543: comparison of total commutator remainders -/

/-- For eigendata `E, E'` with `n > 2` and `n/2 ≤ λ₁(E) ≤ λ₁(E')` (hypotheses), the total
remainder of `q_{E'}` is at most that of `q_E`. Conditional on the `ConnesEigenData` fields;
it does not prove Yau. -/
theorem commutator_zeta_remainder_tsum_antitone {n : ℕ} (E E' : ConnesEigenData n)
    (hn : 2 < n) (hE : (n : ℝ) / 2 ≤ E.lam1) (hEE' : E.lam1 ≤ E'.lam1) :
    (∑' m : ℕ, (((n : ℝ) - 1) ^ 2 * ∑' i : ℕ, zetaExcess (E'.commEnergyU / E'.massU) n i
        - ∑ j ∈ Finset.range m, ((n : ℝ) - E'.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j))
      ≤ ∑' m : ℕ, (((n : ℝ) - 1) ^ 2 * ∑' i : ℕ, zetaExcess (E.commEnergyU / E.massU) n i
        - ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j) := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient, commutator_rayleigh_quotient]
  exact zetaExcess_tsum_remainder_tsum_antitone hn' hE hEE' E'.h_takahashi

/-! ### Iteration 544: the total commutator remainder dominates the gap -/

/-- For eigendata with `n > 2` and `n/2 ≤ λ₁` (hypotheses), `n - λ₁` is at most the total
remainder of `q_E`. Conditional on the `ConnesEigenData` fields; it does not prove Yau. -/
theorem commutator_zeta_remainder_tsum_ge_gap {n : ℕ} (E : ConnesEigenData n)
    (hn : 2 < n) (hE : (n : ℝ) / 2 ≤ E.lam1) :
    (n : ℝ) - E.lam1 ≤ ∑' m : ℕ, (((n : ℝ) - 1) ^ 2
        * ∑' i : ℕ, zetaExcess (E.commEnergyU / E.massU) n i
        - ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j) := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tsum_remainder_tsum_ge_gap hn' hE E.h_takahashi

/-! ### Iteration 545: the total commutator remainder is O(gap) -/

/-- For eigendata with `n > 2` and `n/2 ≤ λ₁` (hypotheses), the total remainder of `q_E` is at
most `4(n-1)²(n-λ₁)/(n-2)²`. Conditional on the `ConnesEigenData` fields; it does not prove Yau. -/
theorem commutator_zeta_remainder_tsum_le_gap {n : ℕ} (E : ConnesEigenData n)
    (hn : 2 < n) (hE : (n : ℝ) / 2 ≤ E.lam1) :
    ∑' m : ℕ, (((n : ℝ) - 1) ^ 2
        * ∑' i : ℕ, zetaExcess (E.commEnergyU / E.massU) n i
        - ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j)
      ≤ 4 * ((n : ℝ) - 1) ^ 2 * ((n : ℝ) - E.lam1) / ((n : ℝ) - 2) ^ 2 := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tsum_remainder_tsum_le_gap hn' hE E.h_takahashi

/-! ### Iteration 546: the total commutator remainder determines `λ₁` -/

/-- Two eigendata with `n > 2`, `n/2 ≤ λ₁` (hypotheses) and equal total commutator remainders
have equal `λ₁`. Conditional on the `ConnesEigenData` fields; it does not prove Yau. -/
theorem commutator_zeta_remainder_tsum_injective {n : ℕ} (E E' : ConnesEigenData n)
    (hn : 2 < n) (hE : (n : ℝ) / 2 ≤ E.lam1) (hE' : (n : ℝ) / 2 ≤ E'.lam1)
    (h : (∑' m : ℕ, (((n : ℝ) - 1) ^ 2
        * ∑' i : ℕ, zetaExcess (E.commEnergyU / E.massU) n i
        - ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j))
      = ∑' m : ℕ, (((n : ℝ) - 1) ^ 2
        * ∑' i : ℕ, zetaExcess (E'.commEnergyU / E'.massU) n i
        - ∑ j ∈ Finset.range m, ((n : ℝ) - E'.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j)) :
    E.lam1 = E'.lam1 := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient, commutator_rayleigh_quotient] at h
  exact zetaExcess_tsum_remainder_tsum_injective hn' hE E.h_takahashi hE' E'.h_takahashi h

/-! ### Iteration 547: the total commutator remainder separates `λ₁` linearly -/

/-- For eigendata with `n > 2`, `n/2 ≤ E.λ₁ ≤ E'.λ₁` (hypotheses), the total commutator
remainder drops by at least `E'.λ₁ - E.λ₁`. Conditional on the `ConnesEigenData` fields;
it does not prove Yau. -/
theorem commutator_zeta_remainder_tsum_sub_ge {n : ℕ} (E E' : ConnesEigenData n)
    (hn : 2 < n) (hE : (n : ℝ) / 2 ≤ E.lam1) (hlm : E.lam1 ≤ E'.lam1) :
    E'.lam1 - E.lam1 ≤ (∑' m : ℕ, (((n : ℝ) - 1) ^ 2
        * ∑' i : ℕ, zetaExcess (E.commEnergyU / E.massU) n i
        - ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j))
      - ∑' m : ℕ, (((n : ℝ) - 1) ^ 2
        * ∑' i : ℕ, zetaExcess (E'.commEnergyU / E'.massU) n i
        - ∑ j ∈ Finset.range m, ((n : ℝ) - E'.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j) := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient, commutator_rayleigh_quotient]
  exact zetaExcess_tsum_remainder_tsum_sub_ge hn' hE hlm E'.h_takahashi


/-! ### Iteration 548: the total commutator remainder drop is Lipschitz in `λ₁` -/

/-- For eigendata with `n > 2`, `n/2 ≤ E.λ₁ ≤ E'.λ₁` (hypotheses), the total commutator
remainder drops by at most `4(n-1)²(3n-2)(E'.λ₁ - E.λ₁)/(n-2)³`. Conditional on the
`ConnesEigenData` fields; it does not prove Yau. -/
theorem commutator_zeta_remainder_tsum_sub_le {n : ℕ} (E E' : ConnesEigenData n)
    (hn : 2 < n) (hE : (n : ℝ) / 2 ≤ E.lam1) (hlm : E.lam1 ≤ E'.lam1) :
    (∑' m : ℕ, (((n : ℝ) - 1) ^ 2
        * ∑' i : ℕ, zetaExcess (E.commEnergyU / E.massU) n i
        - ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j))
      - ∑' m : ℕ, (((n : ℝ) - 1) ^ 2
        * ∑' i : ℕ, zetaExcess (E'.commEnergyU / E'.massU) n i
        - ∑ j ∈ Finset.range m, ((n : ℝ) - E'.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j)
      ≤ 4 * ((n : ℝ) - 1) ^ 2 * (3 * n - 2) * (E'.lam1 - E.lam1) / ((n : ℝ) - 2) ^ 3 := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient, commutator_rayleigh_quotient]
  exact zetaExcess_tsum_remainder_tsum_sub_le hn' hE hlm E'.h_takahashi

/-! ### Iteration 549: the total commutator remainder is midpoint-convex in `λ₁` -/

/-- For eigendata with `n > 2` and `E.λ₁, E'.λ₁ ≥ n/2` (hypotheses), the total remainder at the
midpoint `(E.λ₁ + E'.λ₁)/2` is at most the average of the two commutator totals. Conditional on
the `ConnesEigenData` fields; it does not prove Yau. -/
theorem commutator_zeta_remainder_tsum_midpoint_convex {n : ℕ} (E E' : ConnesEigenData n)
    (hn : 2 < n) (hE : (n : ℝ) / 2 ≤ E.lam1) (hE' : (n : ℝ) / 2 ≤ E'.lam1) :
    (∑' m : ℕ, (((n : ℝ) - 1) ^ 2
        * ∑' i : ℕ, zetaExcess ((E.lam1 + E'.lam1) / 2) n i
        - ∑ j ∈ Finset.range m,
          ((n : ℝ) - (E.lam1 + E'.lam1) / 2) ^ (j + 1) / ((n : ℝ) - 1) ^ j))
      ≤ ((∑' m : ℕ, (((n : ℝ) - 1) ^ 2
          * ∑' i : ℕ, zetaExcess (E.commEnergyU / E.massU) n i
          - ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j))
        + ∑' m : ℕ, (((n : ℝ) - 1) ^ 2
          * ∑' i : ℕ, zetaExcess (E'.commEnergyU / E'.massU) n i
          - ∑ j ∈ Finset.range m, ((n : ℝ) - E'.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j)) / 2 := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient, commutator_rayleigh_quotient]
  exact zetaExcess_tsum_remainder_tsum_midpoint_convex hn' hE E.h_takahashi hE' E'.h_takahashi

/-! ### Iteration 550: the total commutator remainder is convex in `λ₁` -/

/-- For eigendata with `n > 2`, `E.λ₁, E'.λ₁ ≥ n/2` (hypotheses) and `t ∈ [0, 1]`, the total
remainder at `t E.λ₁ + (1-t) E'.λ₁` is at most the `t`-weighted average of the commutator totals.
Conditional on the `ConnesEigenData` fields; it does not prove Yau. -/
theorem commutator_zeta_remainder_tsum_convex {n : ℕ} (E E' : ConnesEigenData n) {t : ℝ}
    (hn : 2 < n) (hE : (n : ℝ) / 2 ≤ E.lam1) (hE' : (n : ℝ) / 2 ≤ E'.lam1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (∑' m : ℕ, (((n : ℝ) - 1) ^ 2
        * ∑' i : ℕ, zetaExcess (t * E.lam1 + (1 - t) * E'.lam1) n i
        - ∑ j ∈ Finset.range m,
          ((n : ℝ) - (t * E.lam1 + (1 - t) * E'.lam1)) ^ (j + 1) / ((n : ℝ) - 1) ^ j))
      ≤ t * (∑' m : ℕ, (((n : ℝ) - 1) ^ 2
          * ∑' i : ℕ, zetaExcess (E.commEnergyU / E.massU) n i
          - ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j))
        + (1 - t) * ∑' m : ℕ, (((n : ℝ) - 1) ^ 2
          * ∑' i : ℕ, zetaExcess (E'.commEnergyU / E'.massU) n i
          - ∑ j ∈ Finset.range m, ((n : ℝ) - E'.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j) := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient, commutator_rayleigh_quotient]
  exact zetaExcess_tsum_remainder_tsum_convex hn' hE E.h_takahashi hE' E'.h_takahashi ht0 ht1

/-! ### Iteration 551: chord bound for the total commutator remainder -/

/-- For eigendata with `n > 2` and `E.λ₁ ≥ n/2` (hypothesis), the total commutator remainder is
at most `4(n-1)²(n-λ₁)/(n-2)²`. Conditional on the `ConnesEigenData` fields; not Yau. -/
theorem commutator_zeta_remainder_tsum_le_chord {n : ℕ} (E : ConnesEigenData n)
    (hn : 2 < n) (hE : (n : ℝ) / 2 ≤ E.lam1) :
    (∑' m : ℕ, (((n : ℝ) - 1) ^ 2 * ∑' i : ℕ, zetaExcess (E.commEnergyU / E.massU) n i
        - ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j))
      ≤ 4 * ((n : ℝ) - 1) ^ 2 * ((n : ℝ) - E.lam1) / ((n : ℝ) - 2) ^ 2 := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tsum_remainder_tsum_le_chord hn' hE E.h_takahashi

/-! ### Iteration 552: strict gap lower bound for the total commutator remainder -/

/-- For eigendata with `n > 2` and `n/2 ≤ E.λ₁ < n` (hypotheses), the total commutator remainder
strictly exceeds the gap `n - λ₁`. Conditional on the `ConnesEigenData` fields; not Yau. -/
theorem commutator_zeta_remainder_tsum_gt_gap {n : ℕ} (E : ConnesEigenData n)
    (hn : 2 < n) (hE : (n : ℝ) / 2 ≤ E.lam1) (hlt : E.lam1 < n) :
    (n : ℝ) - E.lam1 < ∑' m : ℕ, (((n : ℝ) - 1) ^ 2 * ∑' i : ℕ,
        zetaExcess (E.commEnergyU / E.massU) n i
        - ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j) := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tsum_remainder_tsum_gt_gap hn' hE hlt

/-! ### Iteration 553: strict chord bound for the total commutator remainder -/

/-- For eigendata with `n > 2` and `n/2 < E.λ₁ < n` (hypotheses), the total commutator remainder
is strictly below the chord `4(n-1)²(n-λ₁)/(n-2)²`. Conditional on the `ConnesEigenData`
fields; not Yau. -/
theorem commutator_zeta_remainder_tsum_lt_chord {n : ℕ} (E : ConnesEigenData n)
    (hn : 2 < n) (hE : (n : ℝ) / 2 < E.lam1) (hlt : E.lam1 < n) :
    (∑' m : ℕ, (((n : ℝ) - 1) ^ 2 * ∑' i : ℕ, zetaExcess (E.commEnergyU / E.massU) n i
        - ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j))
      < 4 * ((n : ℝ) - 1) ^ 2 * ((n : ℝ) - E.lam1) / ((n : ℝ) - 2) ^ 2 := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tsum_remainder_tsum_lt_chord hn' hE hlt

/-! ### Iteration 554: quadratic lower bound for the total commutator remainder -/

/-- For eigendata with `n > 2` and `n/2 ≤ E.λ₁ ≤ n` (hypotheses), the total commutator remainder
is at least `(n-λ₁) + 2(n-λ₁)²/(n-1)`. Conditional on the `ConnesEigenData` fields; not Yau. -/
theorem commutator_zeta_remainder_tsum_ge_quadratic {n : ℕ} (E : ConnesEigenData n)
    (hn : 2 < n) (hE : (n : ℝ) / 2 ≤ E.lam1) (hle : E.lam1 ≤ n) :
    ((n : ℝ) - E.lam1) + 2 * ((n : ℝ) - E.lam1) ^ 2 / ((n : ℝ) - 1)
      ≤ ∑' m : ℕ, (((n : ℝ) - 1) ^ 2 * ∑' i : ℕ, zetaExcess (E.commEnergyU / E.massU) n i
        - ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j) := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tsum_remainder_tsum_ge_quadratic hn' hE hle

/-! ### Iteration 555: strict quadratic lower bound for the total commutator remainder -/

/-- For eigendata with `n > 2` and `n/2 ≤ E.λ₁ < n` (hypotheses), the total commutator remainder
strictly exceeds `(n-λ₁) + 2(n-λ₁)²/(n-1)`. Conditional on the `ConnesEigenData` fields;
not Yau. -/
theorem commutator_zeta_remainder_tsum_gt_quadratic {n : ℕ} (E : ConnesEigenData n)
    (hn : 2 < n) (hE : (n : ℝ) / 2 ≤ E.lam1) (hlt : E.lam1 < n) :
    ((n : ℝ) - E.lam1) + 2 * ((n : ℝ) - E.lam1) ^ 2 / ((n : ℝ) - 1)
      < ∑' m : ℕ, (((n : ℝ) - 1) ^ 2 * ∑' i : ℕ, zetaExcess (E.commEnergyU / E.massU) n i
        - ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j) := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tsum_remainder_tsum_gt_quadratic hn' hE hlt

/-! ### Iteration 556: cubic lower bound for the total commutator remainder -/

/-- For eigendata with `n > 2` and `n/2 ≤ E.λ₁ ≤ n` (hypotheses), the total commutator
remainder dominates `(n-λ₁) + 2(n-λ₁)²/(n-1) + 3(n-λ₁)³/(n-1)²`. Conditional on the
`ConnesEigenData` fields; not Yau. -/
theorem commutator_zeta_remainder_tsum_ge_cubic {n : ℕ} (E : ConnesEigenData n)
    (hn : 2 < n) (hE : (n : ℝ) / 2 ≤ E.lam1) (hle : E.lam1 ≤ n) :
    ((n : ℝ) - E.lam1) + 2 * ((n : ℝ) - E.lam1) ^ 2 / ((n : ℝ) - 1)
        + 3 * ((n : ℝ) - E.lam1) ^ 3 / ((n : ℝ) - 1) ^ 2
      ≤ ∑' m : ℕ, (((n : ℝ) - 1) ^ 2 * ∑' i : ℕ, zetaExcess (E.commEnergyU / E.massU) n i
        - ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j) := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tsum_remainder_tsum_ge_cubic hn' hE hle

/-! ### Iteration 557: quartic lower bound for the total commutator remainder -/

/-- For eigendata with `n > 2` and `n/2 ≤ E.λ₁ ≤ n` (hypotheses), the total commutator
remainder dominates `d + 2d²/(n-1) + 3d³/(n-1)² + 4d⁴/(n-1)³`, `d = n-λ₁`. Conditional on
the `ConnesEigenData` fields; not Yau. -/
theorem commutator_zeta_remainder_tsum_ge_quartic {n : ℕ} (E : ConnesEigenData n)
    (hn : 2 < n) (hE : (n : ℝ) / 2 ≤ E.lam1) (hle : E.lam1 ≤ n) :
    ((n : ℝ) - E.lam1) + 2 * ((n : ℝ) - E.lam1) ^ 2 / ((n : ℝ) - 1)
        + 3 * ((n : ℝ) - E.lam1) ^ 3 / ((n : ℝ) - 1) ^ 2
        + 4 * ((n : ℝ) - E.lam1) ^ 4 / ((n : ℝ) - 1) ^ 3
      ≤ ∑' m : ℕ, (((n : ℝ) - 1) ^ 2 * ∑' i : ℕ, zetaExcess (E.commEnergyU / E.massU) n i
        - ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j) := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tsum_remainder_tsum_ge_quartic hn' hE hle

/-! ### Iteration 558: strict quartic lower bound for the total commutator remainder -/

/-- For eigendata with `n > 2` and `n/2 ≤ E.λ₁ < n` (hypotheses), the total commutator
remainder strictly dominates `d + 2d²/(n-1) + 3d³/(n-1)² + 4d⁴/(n-1)³`, `d = n-λ₁`.
Conditional on the `ConnesEigenData` fields; not Yau. -/
theorem commutator_zeta_remainder_tsum_gt_quartic {n : ℕ} (E : ConnesEigenData n)
    (hn : 2 < n) (hE : (n : ℝ) / 2 ≤ E.lam1) (hlt : E.lam1 < n) :
    ((n : ℝ) - E.lam1) + 2 * ((n : ℝ) - E.lam1) ^ 2 / ((n : ℝ) - 1)
        + 3 * ((n : ℝ) - E.lam1) ^ 3 / ((n : ℝ) - 1) ^ 2
        + 4 * ((n : ℝ) - E.lam1) ^ 4 / ((n : ℝ) - 1) ^ 3
      < ∑' m : ℕ, (((n : ℝ) - 1) ^ 2 * ∑' i : ℕ, zetaExcess (E.commEnergyU / E.massU) n i
        - ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j) := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tsum_remainder_tsum_gt_quartic hn' hE hlt

/-- Iteration 559: Connes-side strict quintic bound. With the Rayleigh quotient
`commEnergyU / massU = λ₁` (proved from the structure fields), the total commutator-zeta
remainder strictly exceeds `d + 2d²/a + 3d³/a² + 4d⁴/a³ + 5d⁵/a⁴` for `n/2 ≤ λ₁ < n`.
Elementary consequence of `zetaExcess_tsum_remainder_tsum_gt_quintic`; not Yau. -/
theorem commutator_zeta_remainder_tsum_gt_quintic {n : ℕ} (E : ConnesEigenData n)
    (hn : 2 < n) (hE : (n : ℝ) / 2 ≤ E.lam1) (hlt : E.lam1 < n) :
    ((n : ℝ) - E.lam1) + 2 * ((n : ℝ) - E.lam1) ^ 2 / ((n : ℝ) - 1)
        + 3 * ((n : ℝ) - E.lam1) ^ 3 / ((n : ℝ) - 1) ^ 2
        + 4 * ((n : ℝ) - E.lam1) ^ 4 / ((n : ℝ) - 1) ^ 3
        + 5 * ((n : ℝ) - E.lam1) ^ 5 / ((n : ℝ) - 1) ^ 4
      < ∑' m : ℕ, (((n : ℝ) - 1) ^ 2 * ∑' i : ℕ, zetaExcess (E.commEnergyU / E.massU) n i
        - ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j) := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tsum_remainder_tsum_gt_quintic hn' hE hlt

/-- Iteration 560: Connes-side strict bound by every order-`K` partial sum
`Σ_{k<K} (k+1) dᵏ⁺¹/aᵏ`, via the proved Rayleigh quotient `commEnergyU / massU = λ₁`.
Elementary consequence of `zetaExcess_tsum_remainder_tsum_gt_partial`; not Yau. -/
theorem commutator_zeta_remainder_tsum_gt_partial {n : ℕ} (E : ConnesEigenData n)
    (hn : 2 < n) (hE : (n : ℝ) / 2 ≤ E.lam1) (hlt : E.lam1 < n) (K : ℕ) :
    ∑ k ∈ Finset.range K, ((k : ℝ) + 1) * ((n : ℝ) - E.lam1) ^ (k + 1) / ((n : ℝ) - 1) ^ k
      < ∑' m : ℕ, (((n : ℝ) - 1) ^ 2 * ∑' i : ℕ, zetaExcess (E.commEnergyU / E.massU) n i
        - ∑ j ∈ Finset.range m, ((n : ℝ) - E.lam1) ^ (j + 1) / ((n : ℝ) - 1) ^ j) := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rw [commutator_rayleigh_quotient]
  exact zetaExcess_tsum_remainder_tsum_gt_partial hn' hE hlt K

end YauFirstEigenvalue.ZetaNoncommutative
