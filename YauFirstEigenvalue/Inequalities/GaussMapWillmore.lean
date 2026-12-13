/-
Copyright (c) 2026 Monodeep Mukherjee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import YauFirstEigenvalue.Submanifold.JacobiOperator
public import YauFirstEigenvalue.Inequalities.CoordinateIntegral
public import YauFirstEigenvalue.Inequalities.YangYauGap

/-!
# Gauss map energy, Willmore energy and Li–Yau conformal volume

Let `Σⁿ ⊂ Sⁿ⁺¹ ⊂ ℝⁿ⁺²` be a closed minimal hypersurface with unit normal (Gauss map)
`ν : Σ → Sⁿ⁺¹`, and write `νₐ = ⟨ν, bₐ⟩` for an orthonormal basis `b` of `ℝⁿ⁺²`.

* **Gauss map energy.** Pointwise `∑ₐ νₐ² = 1` and, by Weingarten `D_{eᵢ}ν = -∑ₖ hᵢₖ eₖ`
  (`FrameJet.gw_nu`), `∑ₐ |∇νₐ|² = |A|²` (`gauss_map_energy`, `gauss_map_energy_jet`). If the
  normal coordinates are balanced (`∫ νₐ = 0`), each is admissible for `λ₁`, and summing the
  Rayleigh inequalities gives `λ₁ |Σ| ≤ ∫ |A|²` (`lambda1_le_total_curvature`). On a Clifford
  hypersurface `|A|² = n` (`g = 2` in `|A|² = (g-1)n`), so this bound is `λ₁ ≤ n`, saturated.
* **Willmore energy.** `W(Σ) = ∫ (1 + H²)`; for `H = 0` it equals `|Σ|`.
* **Li–Yau conformal volume.** Li–Yau / El Soufi–Ilias: `λ₁ |Σ|^{2/n} ≤ n V_c(n, Σ)^{2/n}`
  (a hypothesis here). This is an **upper** bound: with `V_c = |Σ|` (true for minimal
  submanifolds of spheres) it gives `λ₁ ≤ n`. **Correction:** it cannot yield `λ₁ ≥ n` from
  `|Σ| / V_c ≤ 1`; `not_liYau_lower_bound` is a counter-witness to that inference.
* **Surfaces in `S³`.** Gauss: `K = 1 - |A|²/2` (proved from `gaussR`); with Gauss–Bonnet
  `∫ K = 4π(1-g)` (hypothesis), `∫ |A|² = 2|Σ| + 8π(g-1)`. Coupled with the Gauss map bound,
  Choi–Wang and Yang–Yau, this bounds the defect `2 - λ₁` and the total curvature.

The analytic inputs (Rayleigh inequality, Gauss–Bonnet, Li–Yau, El Soufi–Ilias, area
rigidity, Urbano) are hypotheses; none of this proves Yau's conjecture.
-/

@[expose] public section

namespace YauFirstEigenvalue.Inequalities.GaussMap

open MeasureTheory Finset YauFirstEigenvalue.Submanifold

/-! ### Pointwise Gauss map identities -/

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]
  {n : ℕ}

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- **`∑ₐ νₐ² = 1`**: the Gauss map takes values in the unit sphere. -/
theorem gauss_map_sphere (b : OrthonormalBasis ι ℝ E) {ν : E} (hν : ‖ν‖ = 1) :
    ∑ a, ⟪ν, b a⟫ ^ 2 = 1 :=
  sum_sq_coord b hν

/-- Parseval for a frame combination: `∑ₐ (∑ₖ cₖ ⟨eₖ, bₐ⟩)² = ∑ₖ cₖ²`. -/
theorem sum_sq_frame_comb (b : OrthonormalBasis ι ℝ E) (e : Fin n → E)
    (he : Orthonormal ℝ e) (c : Fin n → ℝ) :
    ∑ a, (∑ k, c k * ⟪e k, b a⟫) ^ 2 = ∑ k, c k ^ 2 := by
  set v : E := ∑ k, c k • e k
  have hv : ∀ a, ∑ k, c k * ⟪e k, b a⟫ = ⟪v, b a⟫ := fun a => by
    simp [v, sum_inner, real_inner_smul_left]
  have hpars := b.sum_inner_mul_inner v v
  have hnorm : ⟪v, v⟫ = ∑ k, c k ^ 2 := by
    rw [he.inner_sum c c Finset.univ]
    simp [pow_two]
  simp only [hv]
  rw [← hnorm, ← hpars]
  refine sum_congr rfl fun a _ => ?_
  rw [real_inner_comm (b a) v, pow_two]

/-- **Gauss map energy `∑ₐ |∇νₐ|² = |A|²`.** By Weingarten, `eᵢ νₐ = -∑ₖ hᵢₖ ⟨eₖ, bₐ⟩`. -/
theorem gauss_map_energy (b : OrthonormalBasis ι ℝ E) (e : Fin n → E)
    (he : Orthonormal ℝ e) (h : Fin n → Fin n → ℝ) :
    ∑ a, ∑ i, (-∑ k, h i k * ⟪e k, b a⟫) ^ 2 = normSq h := by
  rw [sum_comm]
  simp only [neg_sq]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_sq_frame_comb b e he (h i)]
  simp [pow_two]

/-- **Gauss map energy from the jets.** If `J a` is the frame jet of `⟨·, bₐ⟩` (common `A`,
`(J a).ea k = ⟨eₖ, bₐ⟩`), then `∑ₐ ∑ᵢ (eᵢ νₐ)² = |A|²`, using the Weingarten field `gw_nu`. -/
theorem gauss_map_energy_jet (b : OrthonormalBasis ι ℝ E) (e : Fin n → E)
    (he : Orthonormal ℝ e) (h : Fin n → Fin n → ℝ) (J : ι → FrameJet n)
    (hh : ∀ a, (J a).h = h) (hea : ∀ a k, (J a).ea k = ⟪e k, b a⟫) :
    ∑ a, ∑ i, (J a).dnu i ^ 2 = normSq h := by
  rw [← gauss_map_energy b e he h]
  refine sum_congr rfl fun a _ => sum_congr rfl fun i _ => ?_
  rw [(J a).gw_nu i, hh a]
  simp only [hea]

/-- `Δνₐ = -|A|² νₐ` on a minimal hypersurface (from `FrameJet.lap_normal`): the normal
coordinates are eigenfunctions of `Δ` with the **non-constant** potential `|A|²`. -/
theorem lap_gauss_map_minimal (J : FrameJet n) (hmin : trace J.h = 0)
    (hdH : ∀ k, J.gradH k = 0) : J.lapNu = -normSq J.h * J.nua := by
  rw [J.lap_normal, hmin]; simp [hdH]

end Pointwise

/-! ### Clifford hypersurfaces saturate the Gauss map bound -/

/-- Clifford `S^k(√(k/n)) × S^m(√(m/n))`, `n = k + m`: principal curvatures `√(m/k)`
(multiplicity `k`) and `-√(k/m)` (multiplicity `m`). It is minimal and `|A|² = n`, which is
`(g - 1) n` with `g = 2`. -/
theorem clifford_curvature (k m : ℕ) (hk : 0 < k) (hm : 0 < m) :
    (k : ℝ) * Real.sqrt ((m : ℝ) / k) + m * (-Real.sqrt ((k : ℝ) / m)) = 0 ∧
      (k : ℝ) * Real.sqrt ((m : ℝ) / k) ^ 2 + m * (-Real.sqrt ((k : ℝ) / m)) ^ 2 =
        ((2 : ℕ) - 1 : ℝ) * ((k + m : ℕ) : ℝ) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set s := Real.sqrt ((m : ℝ) / k)
  set t := Real.sqrt ((k : ℝ) / m)
  have hs : (k : ℝ) * s ^ 2 = m := by
    rw [Real.sq_sqrt (by positivity)]; field_simp
  have ht : (m : ℝ) * t ^ 2 = k := by
    rw [Real.sq_sqrt (by positivity)]; field_simp
  have hst : s * t = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    rw [show (m : ℝ) / k * (k / m) = 1 by field_simp, Real.sqrt_one]
  refine ⟨?_, ?_⟩
  · linear_combination (-(k : ℝ) * s) * hst + t * hs
  · push_cast; rw [neg_sq]; linarith

/-! ### Integrated Gauss map Rayleigh bound -/

section Integral

variable {X : Type*} [MeasurableSpace X] {ι : Type*} [Fintype ι]

/-- **`λ₁ |Σ| ≤ ∫ |A|²`** from balanced normal coordinates. `nu a` are the normal coordinates,
`g a = |∇νₐ|²`; pointwise `∑ νₐ² = 1`, `∑ |∇νₐ|² = |A|²`, and the Rayleigh inequality for each
`νₐ` (admissible since `∫ νₐ = 0`) is the hypothesis. -/
theorem lambda1_le_total_curvature (μ : Measure X) [IsFiniteMeasure μ] (nu g : ι → X → ℝ)
    (Asq : X → ℝ) (lam : ℝ) (hx : ∀ a, Integrable (fun p => nu a p ^ 2) μ)
    (hg : ∀ a, Integrable (g a) μ)
    (hray : ∀ a, lam * ∫ p, nu a p ^ 2 ∂μ ≤ ∫ p, g a p ∂μ)
    (hsphere : ∀ p, ∑ a, nu a p ^ 2 = 1) (henergy : ∀ p, ∑ a, g a p = Asq p) :
    lam * μ.real Set.univ ≤ ∫ p, Asq p ∂μ := by
  have h := summed_rayleigh μ nu g lam hx hg hray
  simp only [hsphere, henergy, integral_const, smul_eq_mul, mul_one] at h
  exact h

/-- **`λ₁ ≤ (∫ |A|²) / |Σ|`** for balanced normal coordinates on `Σ` of positive volume. -/
theorem lambda1_le_avg_total_curvature (μ : Measure X) [IsFiniteMeasure μ]
    (hvol : μ Set.univ ≠ 0) (nu g : ι → X → ℝ) (Asq : X → ℝ) (lam : ℝ)
    (hx : ∀ a, Integrable (fun p => nu a p ^ 2) μ) (hg : ∀ a, Integrable (g a) μ)
    (hray : ∀ a, lam * ∫ p, nu a p ^ 2 ∂μ ≤ ∫ p, g a p ∂μ)
    (hsphere : ∀ p, ∑ a, nu a p ^ 2 = 1) (henergy : ∀ p, ∑ a, g a p = Asq p) :
    lam ≤ (∫ p, Asq p ∂μ) / μ.real Set.univ := by
  have hpos : 0 < μ.real Set.univ := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hvol (measure_ne_top μ _)
  rw [le_div_iff₀ hpos]
  exact lambda1_le_total_curvature μ nu g Asq lam hx hg hray hsphere henergy

/-- Under Simons pinching `|A|² ≤ n`, the Gauss map bound recovers `λ₁ ≤ n`. -/
theorem lambda1_le_n_of_pinched (μ : Measure X) [IsFiniteMeasure μ]
    (hvol : μ Set.univ ≠ 0) (n : ℕ) (nu g : ι → X → ℝ) (Asq : X → ℝ) (lam : ℝ)
    (hx : ∀ a, Integrable (fun p => nu a p ^ 2) μ) (hg : ∀ a, Integrable (g a) μ)
    (hA : Integrable Asq μ)
    (hray : ∀ a, lam * ∫ p, nu a p ^ 2 ∂μ ≤ ∫ p, g a p ∂μ)
    (hsphere : ∀ p, ∑ a, nu a p ^ 2 = 1) (henergy : ∀ p, ∑ a, g a p = Asq p)
    (hpinch : ∀ p, Asq p ≤ n) : lam ≤ n := by
  have hpos : 0 < μ.real Set.univ := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hvol (measure_ne_top μ _)
  have h := lambda1_le_total_curvature μ nu g Asq lam hx hg hray hsphere henergy
  have hle : ∫ p, Asq p ∂μ ≤ ∫ _p, (n : ℝ) ∂μ :=
    integral_mono hA (integrable_const _) hpinch
  rw [integral_const, smul_eq_mul] at hle
  nlinarith

/-- A totally geodesic hypersurface (`|A|² ≡ 0`) has **unbalanced** normal coordinates: the
Rayleigh sum would force `λ₁ ≤ 0`. (On the equator `ν` is constant.) -/
theorem not_balanced_of_totally_geodesic (μ : Measure X) [IsFiniteMeasure μ]
    (hvol : μ Set.univ ≠ 0) (nu g : ι → X → ℝ) (Asq : X → ℝ) (lam : ℝ) (hlam : 0 < lam)
    (hx : ∀ a, Integrable (fun p => nu a p ^ 2) μ) (hg : ∀ a, Integrable (g a) μ)
    (hsphere : ∀ p, ∑ a, nu a p ^ 2 = 1) (henergy : ∀ p, ∑ a, g a p = Asq p)
    (htg : ∀ p, Asq p = 0) :
    ¬ ∀ a, lam * ∫ p, nu a p ^ 2 ∂μ ≤ ∫ p, g a p ∂μ := by
  intro hray
  have hpos : 0 < μ.real Set.univ := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hvol (measure_ne_top μ _)
  have h := lambda1_le_total_curvature μ nu g Asq lam hx hg hray hsphere henergy
  simp only [htg, integral_zero] at h
  nlinarith

/-! ### Willmore energy -/

/-- Willmore energy `W(Σ) = ∫ (1 + H²)` of a hypersurface of the unit sphere. -/
noncomputable def willmore (μ : Measure X) (H : X → ℝ) : ℝ := ∫ p, (1 + H p ^ 2) ∂μ

/-- **`W(Σ) = |Σ|` for minimal `Σ`** (`H ≡ 0`). -/
theorem willmore_minimal (μ : Measure X) (H : X → ℝ) (hH : ∀ p, H p = 0) :
    willmore μ H = μ.real Set.univ := by
  simp [willmore, hH]

/-- `W(Σ) ≥ |Σ|` for every hypersurface with `H² ∈ L¹`. -/
theorem area_le_willmore (μ : Measure X) [IsFiniteMeasure μ] (H : X → ℝ)
    (hH : Integrable (fun p => H p ^ 2) μ) : μ.real Set.univ ≤ willmore μ H := by
  have : ∫ _p, (1 : ℝ) ∂μ ≤ willmore μ H :=
    integral_mono (integrable_const 1) ((integrable_const 1).add hH)
      fun p => by simp only; nlinarith [sq_nonneg (H p)]
  simpa using this

/-! ### Gauss–Bonnet for minimal surfaces in `S³` -/

/-- **Integrated Gauss equation.** If `K = 1 - |A|²/2` pointwise and `∫ K = 4π(1 - g)`
(Gauss–Bonnet, `χ = 2 - 2g`), then `∫ |A|² = 2|Σ| + 8π(g - 1)`. -/
theorem total_curvature_gauss_bonnet (μ : Measure X) [IsFiniteMeasure μ] (K Asq : X → ℝ)
    (genus : ℝ) (hA : Integrable Asq μ) (hK : ∀ p, K p = 1 - Asq p / 2)
    (hGB : ∫ p, K p ∂μ = 4 * Real.pi * (1 - genus)) :
    ∫ p, Asq p ∂μ = 2 * μ.real Set.univ + 8 * Real.pi * (genus - 1) := by
  have hK' : K = fun p => 1 - Asq p / 2 := funext hK
  rw [hK', integral_sub (integrable_const 1) (hA.div_const 2), integral_div,
    integral_const, smul_eq_mul, mul_one] at hGB
  linarith

/-- **Gauss map bound for surfaces in `S³`.** Balanced normal coordinates and Gauss–Bonnet
give `λ₁ |Σ| ≤ 2|Σ| + 8π(g - 1)`. For `g = 0` this would force `λ₁ < 2`; the only minimal
sphere is the equator, whose normal coordinates are unbalanced. -/
theorem lambda1_area_le_genus (μ : Measure X) [IsFiniteMeasure μ] (nu gr : ι → X → ℝ)
    (K Asq : X → ℝ) (genus lam : ℝ) (hx : ∀ a, Integrable (fun p => nu a p ^ 2) μ)
    (hg : ∀ a, Integrable (gr a) μ) (hA : Integrable Asq μ)
    (hray : ∀ a, lam * ∫ p, nu a p ^ 2 ∂μ ≤ ∫ p, gr a p ∂μ)
    (hsphere : ∀ p, ∑ a, nu a p ^ 2 = 1) (henergy : ∀ p, ∑ a, gr a p = Asq p)
    (hK : ∀ p, K p = 1 - Asq p / 2) (hGB : ∫ p, K p ∂μ = 4 * Real.pi * (1 - genus)) :
    lam * μ.real Set.univ ≤ 2 * μ.real Set.univ + 8 * Real.pi * (genus - 1) := by
  rw [← total_curvature_gauss_bonnet μ K Asq genus hA hK hGB]
  exact lambda1_le_total_curvature μ nu gr Asq lam hx hg hray hsphere henergy

end Integral

/-- **Gauss equation in `S³`.** For a symmetric traceless `2 × 2` second fundamental form, the
Gauss curvature `K = R₀₁₀₁ = 1 + det A` equals `1 - |A|²/2`. -/
theorem gauss_curvature_minimal (h : Fin 2 → Fin 2 → ℝ) (hs : ∀ i j, h i j = h j i)
    (hmin : trace h = 0) : gaussR h 0 1 0 1 = 1 - normSq h / 2 := by
  simp only [trace, Fin.sum_univ_two] at hmin
  have h10 := hs 1 0
  simp only [gaussR, normSq, δ, Fin.sum_univ_two]
  norm_num
  rw [h10]
  have : h 1 1 = -h 0 0 := by linarith
  rw [this]; ring

/-! ### Li–Yau conformal volume -/

/-- Li–Yau / El Soufi–Ilias inequality `λ₁ |Σ|^{2/n} ≤ n V_c(n, Σ)^{2/n}`. -/
def LiYau (n : ℕ) (lam area Vc : ℝ) : Prop :=
  lam * area ^ ((2 : ℝ) / n) ≤ n * Vc ^ ((2 : ℝ) / n)

/-- **Li–Yau upper bound.** For minimal `Σ ⊂ Sⁿ⁺¹`, `V_c(n, Σ) = |Σ|` (El Soufi–Ilias,
hypothesis), and Li–Yau gives `λ₁ ≤ n`. -/
theorem lambda1_le_n_of_liYau (n : ℕ) (lam area Vc : ℝ) (harea : 0 < area)
    (hLY : LiYau n lam area Vc) (hVc : Vc = area) : lam ≤ n := by
  unfold LiYau at hLY
  rw [hVc] at hLY
  have : 0 < area ^ ((2 : ℝ) / n) := Real.rpow_pos_of_pos harea _
  nlinarith

/-- **Correction.** The Li–Yau inequality with conformal area ratio `|Σ| / V_c ≤ 1` does **not**
give `λ₁ ≥ n`: `n = 2`, `|Σ| = V_c = 1`, `λ₁ = 1` satisfies both and `λ₁ < 2`. -/
theorem not_liYau_lower_bound :
    ¬ ∀ lam area Vc : ℝ, 0 < area → LiYau 2 lam area Vc → area / Vc ≤ 1 → (2 : ℝ) ≤ lam := by
  intro h
  have := h 1 1 1 one_pos (by simp [LiYau]) (by norm_num)
  norm_num at this

/-- **Equality case.** With `V_c = |Σ|` (El Soufi–Ilias) and area rigidity
`|Σ| = |Sⁿ| ↔ Σ totally geodesic` (hypothesis), `V_c = |Sⁿ|` characterizes equators; there
`λ₁ = n` (hypothesis `hEq`), and Li–Yau is an equality. -/
theorem liYau_equality_equator (n : ℕ) (hn : 0 < n) (lam area Vc areaSn : ℝ)
    (totallyGeodesic : Prop) (hVc : Vc = area)
    (hrigid : area = areaSn ↔ totallyGeodesic) (hEq : totallyGeodesic → lam = n) :
    (Vc = areaSn ↔ totallyGeodesic) ∧
      (Vc = areaSn → lam * area ^ ((2 : ℝ) / n) = n * Vc ^ ((2 : ℝ) / n)) := by
  have _ := hn
  refine ⟨by rw [hVc]; exact hrigid, fun h => ?_⟩
  rw [hEq (hrigid.mp (hVc ▸ h)), hVc]

/-! ### Genus–area spectral coupling in `S³` -/

/-- **Sub-2 defect bounds.** For a minimal surface in `S³` with defect `δ = 2 - λ₁`:
Choi–Wang `λ₁ ≥ 1` and the coordinate bound `λ₁ ≤ 2` give `0 ≤ δ ≤ 1`; Yang–Yau
`λ₁ |Σ| ≤ 8π(g+1)` gives `|Σ| ≤ 8π(g+1)/(2-δ)`; with `∫|A|² = 2|Σ| + 8π(g-1)`,
`∫|A|² ≤ 16π(g+1)/(2-δ) + 8π(g-1)`. -/
theorem defect_coupling (lam area totA genus : ℝ) (harea : 0 ≤ area)
    (hcw : 1 ≤ lam) (hup : lam ≤ 2) (hYY : lam * area ≤ 8 * Real.pi * (genus + 1))
    (hGB : totA = 2 * area + 8 * Real.pi * (genus - 1)) :
    0 ≤ 2 - lam ∧ 2 - lam ≤ 1 ∧ area ≤ 8 * Real.pi * (genus + 1) / (2 - (2 - lam)) ∧
      totA ≤ 2 * (8 * Real.pi * (genus + 1) / (2 - (2 - lam))) + 8 * Real.pi * (genus - 1) := by
  have hA : area ≤ 8 * Real.pi * (genus + 1) / (2 - (2 - lam)) := by
    rw [show 2 - (2 - lam) = lam by ring]
    exact YangYau.area_le_of_lambda_ge (by linarith) harea le_rfl hYY
  refine ⟨by linarith, by linarith, hA, by rw [hGB]; linarith⟩

/-- **Urbano-type index constraint.** Urbano: `index(Σ) ≥ 5`, with `index = 5` only for the
Clifford torus, where `λ₁ = 2`. Hence a positive sub-2 defect forces `index ≥ 6`. -/
theorem urbano_defect_index (idx : ℕ) (lam : ℝ) (hUrbano : 5 ≤ idx)
    (hClifford : idx = 5 → lam = 2) (hdefect : 0 < 2 - lam) : 6 ≤ idx := by
  by_contra h
  have : idx = 5 := by omega
  have := hClifford this
  linarith

end YauFirstEigenvalue.Inequalities.GaussMap
