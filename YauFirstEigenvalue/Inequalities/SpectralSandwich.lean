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
public import YauFirstEigenvalue.Inequalities.SpectralHeatTrace
public import YauFirstEigenvalue.Inequalities.GaussMapWillmore
public import YauFirstEigenvalue.ChoiWang.VerdierBoundaryDuality
public import YauFirstEigenvalue.Inequalities.BakryEmeryGamma2
public import YauFirstEigenvalue.Inequalities.CheegerBuserFaberKrahn
public import YauFirstEigenvalue.Inequalities.DiameterBettiSpectral
public import YauFirstEigenvalue.GMT.CalibratedCones
public import YauFirstEigenvalue.GMT.SpecialLagrangianSYZ
public import YauFirstEigenvalue.Submanifold.TwistorHarmonicMaps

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

/-- **Cheeger–Buser / Faber–Krahn sandwich.** Under `λ₁ = n`: the Cheeger constant lies in the
window `n / (C₁ √κ + 2 C₂ √n) ≤ h ≤ 2 √n`, and under strict Faber–Krahn rigidity on both nodal
domains, `min(|U₊|, |U₋|) = |Sⁿ|/2`. -/
public theorem cheeger_buser_faber_krahn_sandwich (n : ℕ) (hn : 0 < n)
    (lambda1 h kappa C1 C2 areaS volP volM : ℝ) (hh : 0 ≤ h) (hC1 : 0 ≤ C1) (hC2 : 0 < C2)
    (h_cheeger : h ^ 2 ≤ 4 * lambda1)
    (h_buser : lambda1 ≤ C1 * Real.sqrt kappa * h + C2 * h ^ 2)
    (ballEig : ℝ → ℝ) (hanti : StrictAnti ballEig) (hhemi : ballEig (areaS / 2) = n)
    (h_yau : lambda1 = n) (hrigP : ballEig volP = lambda1) (hrigM : ballEig volM = lambda1) :
    min volP volM = areaS / 2 ∧ h ≤ 2 * Real.sqrt n ∧
      (n : ℝ) / (C1 * Real.sqrt kappa + 2 * C2 * Real.sqrt n) ≤ h := by
  obtain ⟨hup, -, hlo⟩ :=
    cheeger_buser_window n hn lambda1 h kappa C1 C2 hh hC1 hC2 h_cheeger h_buser h_yau
  have hP := faber_krahn_rigid_half n areaS ballEig hanti hhemi lambda1 volP h_yau hrigP
  have hM := faber_krahn_rigid_half n areaS ballEig hanti hhemi lambda1 volM h_yau hrigM
  refine ⟨?_, hup, hlo⟩
  rw [hP, hM, min_self]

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

namespace YauFirstEigenvalue.Inequalities

/-- **Diameter–Betti sandwich.** Cheng rigidity (`DiameterBetti.cheng_diameter_rigidity`)
gives `D_int = π` and `λ₁ = n`; Bochner (`DiameterBetti.bochner_betti_threshold`) gives
`b₁ ≥ 1 → sup|A|² ≥ n-1`. -/
public theorem diameter_betti_sandwich {Ω : Type*} (n : ℕ) (hn : 1 ≤ n)
    (lambda1 Dext Dint C area_pow s : ℝ) (b1 : ℕ) (hD : 0 < Dint)
    (h_ext : Dext ≤ Dint) (h_topping : Dint ≤ C * area_pow)
    (h_cheng : lambda1 ≤ n * (Real.pi / Dint) ^ 2) (h_lich : (n : ℝ) ≤ lambda1)
    (h_max : Real.pi ≤ Dint) (gradSq ric normSq : Ω → ℝ)
    (h_grad : ∀ ω, 0 ≤ gradSq ω) (h_norm : ∀ ω, 0 ≤ normSq ω)
    (h_ric : ∀ ω, ((n : ℝ) - 1 - s) * normSq ω ≤ ric ω)
    (h_bochner : ∀ ω, gradSq ω + ric ω = 0)
    (h_hodge : 1 ≤ b1 → ∃ ω, 0 < normSq ω) :
    Dint = Real.pi ∧ lambda1 = n ∧ (1 ≤ b1 → (n : ℝ) - 1 ≤ s) := by
  obtain ⟨h1, -, -, h2⟩ := DiameterBetti.cheng_diameter_rigidity n hn lambda1 Dext Dint C
    area_pow hD h_ext h_topping h_cheng h_lich h_max
  exact ⟨h1, h2, (DiameterBetti.bochner_betti_threshold n s b1 gradSq ric normSq h_grad
    h_norm h_ric h_bochner h_hodge).2⟩

end YauFirstEigenvalue.Inequalities

namespace YauFirstEigenvalue.Inequalities

/-- **Heat-trace / Cheng–Yang sandwich.** Choi–Wang `λ₁ ≥ n/2` and the coordinate bound
`λ₁ ≤ n` bracket `λ₁ = λ_{i₀}`. If the partial heat trace does not exceed the equatorial model
`1 + (n+3) e^{-nt}` at some `t > 0` (heat-trace gap criterion), then `λ₁ = n`; independently the
Cheng–Yang inequality bounds the next eigenvalue by `(1 + 4/n)` times the mean of the first `m`.
The heat-trace and Cheng–Yang inputs are hypotheses: this does **not** prove Yau's conjecture. -/
public theorem heat_trace_cheng_yang_sandwich {M n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (lam : Fin M → ℝ) {t : ℝ} (ht : 0 < t) (i₀ : Fin M) (c : Fin (n + 2) → Fin M)
    (hc : Function.Injective c) (hcoord : ∀ j, lam (c j) = n) (horth : ∀ j, c j ≠ i₀)
    (h_choi_wang : (n : ℝ) / 2 ≤ lam i₀) (h_upper : lam i₀ ≤ n)
    (hZ : HeatTrace.heatSum lam t ≤ 1 + (n + 3) * Real.exp (-n * t))
    (l : Fin m → ℝ) (lnext : ℝ) (hnext : 0 ≤ lnext)
    (hCY : ∑ k, (lnext - l k) ^ 2 ≤ 4 / n * ∑ k, l k * (lnext - l k)) :
    lam i₀ = n ∧ (n : ℝ) / 2 ≤ lam i₀ ∧ lnext ≤ (1 + 4 / n) * (∑ k, l k) / m :=
  ⟨le_antisymm h_upper (HeatTrace.le_lambda_of_heatSum_le lam ht i₀ c hc hcoord horth hZ),
    h_choi_wang, HeatTrace.cheng_yang_step hm (by exact_mod_cast hn) l hnext hCY⟩

end YauFirstEigenvalue.Inequalities

namespace YauFirstEigenvalue.Inequalities

/-- **Calibrated-cone sandwich.** For a calibrated (hence area-minimizing, `H = 0`) cone
`C(Σ)`, a nonnegative second variation `Q_{C(Σ)} ≥ 0` gives Morse index `0`; with
`σ₁(C(Σ)) = steklovOf n λ₁` (`FraserSchoenCone`) and the extremal condition `σ₁ = 1`,
`λ₁(Σ) = n`; sharp Hardy plus radial stability give the Jacobi bound `μ ≥ -(n-1)²/4`.
Calibration, minimality and stability enter as hypotheses. -/
public theorem calibrated_cone_sandwich {V : Type*} [AddCommGroup V] [Module ℝ V]
    (n : ℕ) (lambda1 sigma1 μ H : ℝ) (Q : LinearMap.BilinForm ℝ V)
    (_hH : H = 0) (hQ : ∀ x, 0 ≤ Q x x) (hpos : 0 < lambda1)
    (hsep : sigma1 = FraserSchoen.steklovOf n lambda1) (hext : sigma1 = 1)
    (hsharp : GMT.Calibrated.HardySharp n) (hst : GMT.Calibrated.RadiallyStable n μ) :
    lambda1 = n ∧ JacobiIndex.morseIndex Q = 0 ∧ -GMT.Calibrated.hardyConst n ≤ μ := by
  obtain ⟨h1, h2⟩ :=
    GMT.Calibrated.calibrated_cone_lambda1 n lambda1 sigma1 μ hpos hsep hext hsharp hst
  exact ⟨h1, GMT.Calibrated.morseIndex_eq_zero_of_nonneg Q hQ, h2⟩

end YauFirstEigenvalue.Inequalities

namespace YauFirstEigenvalue.Inequalities

/-- **Special Lagrangian SYZ sandwich.** For a Legendrian `Σᵐ ⊂ S²ᵐ⁺¹` fibred over `B` with
fiber `Tᵐ`, let `λ₁` be the eigenvalue of a Fourier mode `k` splitting as `λ_B + m|k|²`. If the
base gap `λ_B ≥ m` holds for invariant modes and the coordinate bound gives `λ₁ ≤ m`, then
`λ₁ = m`; McLean deformations and Killing fields give `dim ker L ≥ b₁ + d`. The splitting,
the base gap and McLean's isomorphism enter as hypotheses. -/
public theorem special_lagrangian_syz_sandwich {N H : Type*} [AddCommGroup N] [Module ℝ N]
    [FiniteDimensional ℝ N] [AddCommGroup H] [Module ℝ H] (m : ℕ) (k : Fin m → ℤ)
    (lambda1 lamB : ℝ) (hB : 0 ≤ lamB)
    (hsplit : lambda1 = lamB + GMT.SpecialLagrangian.fiberEigenvalue m k)
    (hbase : k = 0 → (m : ℝ) ≤ lamB) (h_upper : lambda1 ≤ m)
    (kerL A B : Submodule ℝ N) (e : A ≃ₗ[ℝ] H) (b1 d : ℕ)
    (hH : Module.finrank ℝ H = b1) (hBd : Module.finrank ℝ B = d) (hAK : A ≤ kerL)
    (hBK : B ≤ kerL) (hdisj : A ⊓ B = ⊥) (hTorus : b1 = m) :
    lambda1 = m ∧ b1 + d ≤ Module.finrank ℝ kerL := by
  obtain ⟨h0, hk, -⟩ := GMT.SpecialLagrangian.syz_fiber_gap k lambda1 lamB hB hsplit
  have hlow : (m : ℝ) ≤ lambda1 := by
    by_cases hk0 : k = 0
    · rw [h0 hk0]; exact hbase hk0
    · exact hk hk0
  exact ⟨le_antisymm h_upper hlow, (GMT.SpecialLagrangian.mclean_nullity (m := m) kerL A B e
    b1 d hH hBd hAK hBK hdisj hTorus (lamB + m) lamB rfl).1⟩

end YauFirstEigenvalue.Inequalities

namespace YauFirstEigenvalue.Inequalities

open MeasureTheory Submanifold.Twistor in
/-- **Twistor superminimal sandwich** for a minimal surface `Σ² ⊂ S⁴` with `λ₁ = 2` pinned by
`2 ≤ λ₁ ≤ 2`. If the twistor lift `J₋` is horizontal at every point (Eells–Salamon), then
`Σ` is superminimal and `K + K⊥ = 1` pointwise; Codazzi makes the Gauss lift harmonic
(Ruh–Vilms); and Bryant's quantization gives `|Σ| = 4πd ≥ 4π`. If in addition the Gauss map
energy bound `λ₁|Σ| ≤ ∫|A|²` holds, then `χ ≤ 0`, so `Σ` is not a sphere. Gauss–Bonnet, the
degree identity and the energy bound are hypotheses. -/
public theorem twistor_superminimal_sandwich {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (μ : Measure X) [IsFiniteMeasure μ]
    (T : X → TwistorLiftData E) (C : X → CodazziJet) (lambda1 χ χp d : ℝ)
    (h_lower : 2 ≤ lambda1) (h_upper : lambda1 ≤ 2)
    (hhor : ∀ p, (T p).Vm = 0) (hHpar : ∀ p α k, (C p).gradH α k = 0)
    (hKi : Integrable (fun p => (T p).gaussK) μ) (hKpi : Integrable (fun p => (T p).Kperp) μ)
    (hGB : ∫ p, (T p).gaussK ∂μ = 2 * Real.pi * χ)
    (hN : ∫ p, (T p).Kperp ∂μ = 2 * Real.pi * χp) (hdeg : 2 * d = χ + χp) (hd : 1 ≤ d)
    (h_energy : lambda1 * μ.real Set.univ ≤ ∫ p, (T p).normSqA ∂μ) :
    lambda1 = 2 ∧ (∀ p, (T p).Superminimal) ∧ (∀ p α k, (C p).tension α k = 0) ∧
      μ.real Set.univ = 4 * Real.pi * d ∧ 4 * Real.pi ≤ μ.real Set.univ ∧ χ ≤ 0 := by
  have hsm : ∀ p, (T p).Superminimal := fun p => ((T p).eells_salamon.2).2 (Or.inr (hhor p))
  have hgr := fun p => (T p).gauss_ricci
  have hpt : ∀ p, (T p).gaussK + (T p).Kperp = 1 := fun p => ((hgr p).2.2.1 (hhor p)).1
  obtain ⟨harea, hge, -⟩ := Submanifold.Twistor.bryant_area μ (fun p => (T p).gaussK)
    (fun p => (T p).Kperp) χ χp d hKi hKpi hpt hGB hN hdeg hd
  have hA : ∫ p, (T p).normSqA ∂μ = 2 * μ.real Set.univ - 2 * (2 * Real.pi * χ) := by
    have h1 : ∫ p, (T p).normSqA ∂μ = ∫ p, (2 - 2 * (T p).gaussK) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun p => by
        change (T p).normSqA = 2 - 2 * (T p).gaussK
        rw [(hgr p).1]; ring)
    rw [h1, integral_sub (integrable_const 2) (hKi.const_mul 2), integral_const_mul, hGB,
      integral_const, smul_eq_mul, mul_comm]
  have hl : lambda1 = 2 := le_antisymm h_upper h_lower
  refine ⟨hl, hsm, fun p α k => ?_, harea, hge, ?_⟩
  · rw [((C p).ruh_vilms).1]; exact hHpar p α k
  · rw [hA, hl] at h_energy
    nlinarith [Real.pi_pos]

end YauFirstEigenvalue.Inequalities
