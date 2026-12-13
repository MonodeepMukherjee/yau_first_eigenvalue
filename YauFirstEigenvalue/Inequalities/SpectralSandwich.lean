module

public import YauFirstEigenvalue.Inequalities.SimonsIdentity
public import YauFirstEigenvalue.Inequalities.CheegerNodal
public import YauFirstEigenvalue.Inequalities.UpperBounds
public import YauFirstEigenvalue.Inequalities.CoordinateIntegral
public import YauFirstEigenvalue.Inequalities.SteklovEigenspace
public import YauFirstEigenvalue.Inequalities.FraserSchoenCone
public import YauFirstEigenvalue.Inequalities.MicrolocalSheafSpectrum
public import YauFirstEigenvalue.Inequalities.PerverseNodalSheaf
public import YauFirstEigenvalue.Inequalities.CechHemisphereSheaf
public import YauFirstEigenvalue.Inequalities.GaussMapWillmore
public import YauFirstEigenvalue.ChoiWang.VerdierBoundaryDuality
public import YauFirstEigenvalue.Inequalities.BakryEmeryGamma2

/-!
# Unified Yau Conjecture Spectral Sandwich
Combines Choi-Wang, Cheeger, Coordinate Upper Bound, and Simons gap closure to isolate λ₁ = n.
-/

namespace YauFirstEigenvalue.Inequalities

/--
Unified Spectral Sandwich for Minimal Hypersurfaces Σ^n ⊂ S^{n+1}:
Combines Choi-Wang (λ₁ ≥ n/2), Cheeger (λ₁ ≥ h^2/4), Coordinate Upper Bound (λ₁ ≤ n),
and Simons/Tang-Yan gap closure to isolate λ₁ = n.
-/
public theorem unified_yau_spectral_sandwich
    (n : ℕ) (_hn : 2 ≤ n)
    (lambda1 cheeger_h norm_A_sq grad_A_sq : ℝ)
    (h_choi_wang : (n : ℝ) / 2 ≤ lambda1)
    (h_cheeger : cheeger_h ^ 2 ≤ 4 * lambda1)
    (h_upper : lambda1 ≤ n)
    (h_nonneg_A : 0 ≤ norm_A_sq)
    (h_nonneg_grad : 0 ≤ grad_A_sq)
    (h_simons : grad_A_sq + ((n : ℝ) - norm_A_sq) * norm_A_sq = 0)
    (h_pinched : norm_A_sq ≤ n)
    (h_rigidity_to_n : (norm_A_sq = 0 ∨ norm_A_sq = n) → (n : ℝ) ≤ lambda1) :
    lambda1 = n ∧ (cheeger_h ^ 2) / 4 ≤ lambda1 ∧ (n : ℝ) / 2 ≤ lambda1 := by
  have h_dichotomy :=
    simons_gap_dichotomy n norm_A_sq grad_A_sq h_nonneg_A h_nonneg_grad h_simons h_pinched
  have h_lower_n := h_rigidity_to_n h_dichotomy
  have h_cheeger_bound := cheeger_lower_bound lambda1 cheeger_h h_cheeger
  refine ⟨?_, h_cheeger_bound, h_choi_wang⟩
  linarith

/-- **Steklov gap closure.** With `σ₁(C(Σ)) = steklovOf n λ₁` (separation of variables on the
cone), `σ₁(C(Σ)) ≥ 1` together with the coordinate upper bound `λ₁ ≤ n` gives `λ₁ = n`. -/
public theorem steklov_gap_closure (n : ℕ) (lambda1 sigma1 : ℝ) (hpos : 0 < lambda1)
    (hsep : sigma1 = FraserSchoen.steklovOf n lambda1) (hsigma : 1 ≤ sigma1)
    (h_upper : lambda1 ≤ n) : lambda1 = n := by
  have := (FraserSchoen.fraser_schoen_yau_ge_iff_steklov_ge_one n lambda1 sigma1 hpos hsep).mpr
    hsigma
  linarith

/-- **Fraser–Schoen extremal closure.** If the coordinate extensions `r xₐ` are first Steklov
eigenfunctions of `C(Σ)` (the extremal condition `σ₁(C(Σ)) = 1`), then `λ₁(Σ) = n`. -/
public theorem fraser_schoen_extremal_gap_closure (n : ℕ) (lambda1 sigma1 : ℝ)
    (hpos : 0 < lambda1) (hsep : sigma1 = FraserSchoen.steklovOf n lambda1)
    (hextremal : sigma1 = 1) : lambda1 = n :=
  (FraserSchoen.fraser_schoen_yau_iff_steklov_one n lambda1 sigma1 hpos hsep).mpr hextremal

open MeasureTheory in
/-- **Coordinate bound + Steklov bridge ⇒ `λ₁ = n`.** `λ₁ ≤ n` comes from
`coordinate_upper_bound_frame` (frame identities discharged); `λ₁ ≥ n` from
`Steklov.lambda1_ge_n_of_frankel_side`, i.e. `σ₁(Ω±) ≥ 1` on one Frankel side **plus** the
assumed Steklov–Hessian comparison there. -/
public theorem lambda1_eq_n_of_steklov {X : Type*} [MeasurableSpace X] {ι : Type*} [Fintype ι]
    (μ : Measure X) [IsFiniteMeasure μ] (hvol : μ Set.univ ≠ 0) (n : ℕ)
    (x : X → EuclideanSpace ℝ ι) (e : X → Fin n → EuclideanSpace ℝ ι)
    (hsph : ∀ p, ‖x p‖ = 1) (he : ∀ p, Orthonormal ℝ (e p))
    (hx : ∀ i, Integrable (fun p => x p i ^ 2) μ)
    (hg : ∀ i, Integrable (fun p => ∑ k, e p k i ^ 2) μ)
    (Rp Rm : Steklov.ReillySteklovData n) (hlam : Rp.lambda1 = Rm.lambda1)
    (hray : ∀ i, Rp.lambda1 * ∫ p, x p i ^ 2 ∂μ ≤ ∫ p, (∑ k, e p k i ^ 2) ∂μ)
    (σp σm : ℝ) (hside : (1 ≤ σp ∧ Rp.SteklovHessianComparison σp) ∨
      (1 ≤ σm ∧ Rm.SteklovHessianComparison σm)) :
    Rp.lambda1 = n := by
  have hup := coordinate_upper_bound_frame μ hvol n x e Rp.lambda1 hsph he hx hg hray
  have hlo := Steklov.lambda1_ge_n_of_frankel_side Rp Rm hlam σp σm hside
  linarith

/-- The Steklov bridge discharges the gap-closure hypothesis `h_rigidity_to_n` of
`unified_yau_spectral_sandwich`, so the sandwich closes with no Simons-rigidity input. -/
public theorem unified_sandwich_of_steklov
    (n : ℕ) (hn : 2 ≤ n) (cheeger_h norm_A_sq grad_A_sq : ℝ)
    (Rp Rm : Steklov.ReillySteklovData n) (hlam : Rp.lambda1 = Rm.lambda1)
    (hopp : Rp.bII + Rm.bII = 0)
    (h_cheeger : cheeger_h ^ 2 ≤ 4 * Rp.lambda1) (h_upper : Rp.lambda1 ≤ n)
    (h_nonneg_A : 0 ≤ norm_A_sq) (h_nonneg_grad : 0 ≤ grad_A_sq)
    (h_simons : grad_A_sq + ((n : ℝ) - norm_A_sq) * norm_A_sq = 0)
    (h_pinched : norm_A_sq ≤ n) (σp σm : ℝ)
    (hside : (1 ≤ σp ∧ Rp.SteklovHessianComparison σp) ∨
      (1 ≤ σm ∧ Rm.SteklovHessianComparison σm)) :
    Rp.lambda1 = n ∧ (cheeger_h ^ 2) / 4 ≤ Rp.lambda1 ∧ (n : ℝ) / 2 ≤ Rp.lambda1 := by
  have hcw : (n : ℝ) / 2 ≤ Rp.lambda1 := by
    have := Steklov.choi_wang_of_frankel Rp Rm hlam hopp; linarith
  exact unified_yau_spectral_sandwich n hn Rp.lambda1 cheeger_h norm_A_sq grad_A_sq hcw
    h_cheeger h_upper h_nonneg_A h_nonneg_grad h_simons h_pinched
    (fun _ => Steklov.lambda1_ge_n_of_frankel_side Rp Rm hlam σp σm hside)

/-- **Four-pillar sheaf sandwich.** Choi–Wang `λ₁ ≥ n/2` and the coordinate bound `λ₁ ≤ n` bracket
`λ₁`; the window closes to `λ₁ = n` as soon as **any one** pillar supplies `λ₁ ≥ n`:
(2) two-piece perverse equatorial cuts plus the assumed oscillation principle,
(3) the vanishing Čech obstruction `d₂ = 0` with its assumed consequence, or
(4) Verdier flux coercivity (Reilly with vanishing Hessian defect and nonnegative flux).
Pillar (1) enters through ellipticity, recorded as `Char(Δ + λ₁) = 0-section`. The lower bound
inputs are hypotheses: this theorem does **not** prove Yau's conjecture. -/
public theorem four_pillar_sheaf_sandwich {ι : Type*} (n : ℕ) (lambda1 : ℝ)
    (h_choi_wang : (n : ℝ) / 2 ≤ lambda1) (h_upper : lambda1 ≤ n)
    (cut : ι → PerverseNodal.IntermediateExtension) (d2zero : Prop)
    (W hessDefect bdry : ℝ)
    (hpillar : ((∀ a, (cut a).ih0 = 2) ∧ (lambda1 < n → ∃ a, 3 ≤ (cut a).ih0)) ∨
      (d2zero ∧ (d2zero → (n : ℝ) ≤ lambda1)) ∨
      (0 < W ∧ (lambda1 - n) * W = hessDefect + bdry ∧ hessDefect = 0 ∧ 0 ≤ bdry)) :
    lambda1 = n ∧ (n : ℝ) / 2 ≤ lambda1 ∧
      ∀ ξ : EuclideanSpace ℝ (Fin n), Microlocal.principalSymbol lambda1 ξ = 0 ↔ ξ = 0 := by
  refine ⟨?_, h_choi_wang, fun ξ => Microlocal.char_eq_zero_section lambda1 ξ⟩
  rcases hpillar with ⟨h2, hosc⟩ | ⟨hd, hc⟩ | ⟨hW, hr, hd, hb⟩
  · exact le_antisymm h_upper
      (PerverseNodal.lambda1_ge_n_of_two_piece_equators n lambda1 cut h2 hosc)
  · exact CechHemisphere.lambda1_eq_n_of_cech lambda1 d2zero hd hc h_upper
  · exact le_antisymm h_upper
      (ChoiWang.Verdier.lambda_ge_n_of_verdier_coercive n lambda1 W hessDefect bdry hW hr hd hb)

open MeasureTheory in
/-- **Gauss map sandwich.** Choi–Wang `λ₁ ≥ n/2` and the balanced Gauss map Rayleigh bound
`λ₁ ≤ (∫ |A|²)/|Σ|` (`GaussMap.lambda1_le_avg_total_curvature`) bracket `λ₁`; under Simons
pinching `|A|² ≤ n` the upper end is `n`, and any lower pillar `λ₁ ≥ n` closes it. -/
public theorem gauss_map_sandwich {X : Type*} [MeasurableSpace X] {ι : Type*} [Fintype ι]
    (μ : Measure X) [IsFiniteMeasure μ] (hvol : μ Set.univ ≠ 0) (n : ℕ)
    (nu g : ι → X → ℝ) (Asq : X → ℝ) (lambda1 : ℝ)
    (hx : ∀ a, Integrable (fun p => nu a p ^ 2) μ) (hg : ∀ a, Integrable (g a) μ)
    (hA : Integrable Asq μ)
    (hray : ∀ a, lambda1 * ∫ p, nu a p ^ 2 ∂μ ≤ ∫ p, g a p ∂μ)
    (hsphere : ∀ p, ∑ a, nu a p ^ 2 = 1) (henergy : ∀ p, ∑ a, g a p = Asq p)
    (h_choi_wang : (n : ℝ) / 2 ≤ lambda1) (hpinch : ∀ p, Asq p ≤ n)
    (h_lower : (n : ℝ) ≤ lambda1) :
    lambda1 = n ∧ (n : ℝ) / 2 ≤ lambda1 ∧ lambda1 ≤ (∫ p, Asq p ∂μ) / μ.real Set.univ := by
  have hup := GaussMap.lambda1_le_n_of_pinched μ hvol n nu g Asq lambda1 hx hg hA hray
    hsphere henergy hpinch
  exact ⟨le_antisymm hup h_lower, h_choi_wang,
    GaussMap.lambda1_le_avg_total_curvature μ hvol nu g Asq lambda1 hx hg hray hsphere henergy⟩

/-- **Li–Yau sandwich.** Li–Yau with `V_c(n, Σ) = |Σ|` (El Soufi–Ilias) supplies the upper
bound `λ₁ ≤ n`, so Choi–Wang plus any lower pillar `λ₁ ≥ n` gives `λ₁ = n`. Li–Yau alone
cannot supply the lower bound (`GaussMap.not_liYau_lower_bound`). -/
public theorem liYau_sandwich (n : ℕ) (lambda1 area Vc : ℝ) (harea : 0 < area)
    (hLY : GaussMap.LiYau n lambda1 area Vc) (hVc : Vc = area)
    (h_choi_wang : (n : ℝ) / 2 ≤ lambda1) (h_lower : (n : ℝ) ≤ lambda1) :
    lambda1 = n ∧ (n : ℝ) / 2 ≤ lambda1 :=
  ⟨le_antisymm (GaussMap.lambda1_le_n_of_liYau n lambda1 area Vc harea hLY hVc) h_lower,
    h_choi_wang⟩

/-- **Bakry–Émery sandwich.** Choi–Wang, the Lichnerowicz bound `λ₁ ≥ n(n-1-κ)/(n-1)` for
`|A|² ≤ κ` (`BakryEmery.MinimalEigenData.lichnerowicz_minimal`) and the coordinate bound give
`max(n/2, n(n-1-κ)/(n-1)) ≤ λ₁ ≤ n`; for `κ = 0` (totally geodesic) the window closes. -/
public theorem bakry_emery_sandwich (n : ℕ) (hn : 2 ≤ n) (lambda1 κ : ℝ)
    (h_choi_wang : (n : ℝ) / 2 ≤ lambda1)
    (h_be : (n : ℝ) / (n - 1) * (((n : ℝ) - 1) - κ) ≤ lambda1) (h_upper : lambda1 ≤ n) :
    max ((n : ℝ) / 2) ((n : ℝ) / (n - 1) * (((n : ℝ) - 1) - κ)) ≤ lambda1 ∧ lambda1 ≤ n ∧
      (κ = 0 → lambda1 = n) := by
  refine ⟨max_le h_choi_wang h_be, h_upper, fun hκ => le_antisymm h_upper ?_⟩
  have h1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [hκ, sub_zero, div_mul_cancel₀ _ h1] at h_be
  exact h_be

/-- **Obata closure.** An eigenfunction on minimal `Σ` with `Hess u + u g = 0` and `A∇u = 0`
a.e. (`BakryEmery.MinimalEigenData.obata_saturation_iff`) has `λ = n`; with Choi–Wang the
sandwich closes. Saturation is a hypothesis: `λ₁ = n` does not imply it (Clifford torus). -/
public theorem obata_sandwich {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    (n : ℕ) (hn : 0 < n) (D : BakryEmery.MinimalEigenData X n)
    (hu : 0 < ∫ p, D.u p ^ 2 ∂μ)
    (hH : ∀ᵐ p ∂μ, ∀ i j, D.hess p i j + D.u p * Submanifold.δ i j = 0)
    (hA : ∀ᵐ p ∂μ, ∀ i, BakryEmery.Av (D.A p) (D.grad p) i = 0) :
    D.lam = n ∧ (n : ℝ) / 2 ≤ D.lam := by
  have h := ((D.obata_saturation_iff μ hn hu).2 ⟨hH, hA⟩).1
  refine ⟨h, ?_⟩
  rw [h]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

end YauFirstEigenvalue.Inequalities
