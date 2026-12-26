module

public import YauFirstEigenvalue.Inequalities.BakryEmeryGamma2
public import YauFirstEigenvalue.Inequalities.OrbitRayleigh
public import YauFirstEigenvalue.Inequalities.SimonsIdentity
public import YauFirstEigenvalue.Inequalities.YangYauGap

/-!
# Which invariants shrink the window `[n/2, n]` for `n = 2, 3`

* **Curvature pinching does not** (`normSq_ae_zero_of_pinching_helps`). The Lichnerowicz bound for
  `|A|² ≤ κ` beats `n/2` only for `κ < (n-1)/2`, and then Simons' gap makes `Σ` totally geodesic. So
  for every `n ≥ 2` this route has content only for the equator.
* **Area and genus bound `λ₁` from above only**, for `n = 2` (`lam_lt_two_of_area`). With the
  theorem of Yang and Yau this is a falsification test: an embedded minimal surface in `S³` of genus
  `g` with   area above `4π(g + 1)` would be a counterexample. The strict Choi–Wang bound of `ReillyIdentity`
  gives the strict area bound `area_lt_of_one_lt`.
* **Symmetry closes it**: `isLeast_rayleigh_hypertorus_S4` is `λ₁ = 3` for the minimal `T³ ⊂ S⁴` of
  Carlotto and Schulz, over all test functions.

The Hessian of the harmonic extension also improves the lower end, by
`Reilly.HarmonicFilling.half_dim_add_le_of_hessian`.
-/

@[expose] public section

open MeasureTheory Set

namespace YauFirstEigenvalue.LowDimWindow

/-- **Pinching never helps.** If `|A|² ≤ κ` and the Lichnerowicz bound for `κ` is better than `n/2`,
then `|A|² = 0` almost everywhere. `simons` is the integrated Simons identity, with `g = |∇A|²`. -/
theorem normSq_ae_zero_of_pinching_helps {X : Type*} [MeasurableSpace X] {μ : Measure X} {n : ℕ}
    (hn : 2 ≤ n) {a g : X → ℝ} {κ : ℝ} (hg : ∀ p, 0 ≤ g p) (ha0 : ∀ p, 0 ≤ a p)
    (haκ : ∀ p, a p ≤ κ)
    (better : (n : ℝ) / 2 < (n : ℝ) / (n - 1) * (((n : ℝ) - 1) - κ)) (i₁ : Integrable g μ)
    (i₂ : Integrable (fun p => ((n : ℝ) - a p) * a p) μ)
    (simons : ∫ p, g p ∂μ + ∫ p, ((n : ℝ) - a p) * a p ∂μ = 0) : ∀ᵐ p ∂μ, a p = 0 := by
  have hκ := (Inequalities.BakryEmery.lichnerowicz_beats_choi_wang_iff n hn κ).1 better
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h := (Inequalities.simons_gap_ae μ a g hg ha0 (fun p => by linarith [haκ p]) i₁ i₂ simons).2
  filter_upwards [h] with p hp
  exact (mul_eq_zero.1 hp).resolve_left (by linarith [haκ p])

/-- **Area test, `n = 2`.** With the bound of Yang and Yau, area above `4π(g + 1)` forces
`λ₁ < 2`. -/
theorem lam_lt_two_of_area {lam area genus : ℝ} (hA : 0 < area)
    (yang_yau : lam * area ≤ 8 * Real.pi * (genus + 1))
    (large : 4 * Real.pi * (genus + 1) < area) : lam < 2 := by
  by_contra! h
  nlinarith

/-- **Strict area bound, `n = 2`**, from `λ₁ > 1`. -/
theorem area_lt_of_one_lt {lam area genus : ℝ} (hA : 0 < area)
    (yang_yau : lam * area ≤ 8 * Real.pi * (genus + 1)) (strict : 1 < lam) :
    area < 8 * Real.pi * (genus + 1) := by
  nlinarith

open CohomogeneityOne CohomogeneityOne.MinimalProfile in
/-- **`λ₁ = 3` for the minimal hypertorus `T³ ⊂ S⁴`** of Carlotto and Schulz, over all test
functions of mean zero. -/
theorem isLeast_rayleigh_hypertorus_S4 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L : ℝ} (C : MinimalProfile ![1, 1, 0] L) (O : OrbitForm ![1, 1, 0] H) (hC : C.IsHalfCurve 2)
    (hinj : InjOn (fun s i => C.γ i s) (Icc 0 L))
    (hsym : ∀ s ∈ Icc 0 L, C.γ 0 (L - s) = C.γ 1 s ∧ C.γ 2 (L - s) = C.γ 2 s) :
    IsLeast {R : ℝ | ∃ u du v dv, C.IsTest O u du ∧ C.IsTest O v dv ∧ u 0 = v 0 ∧ u L = v L ∧
      C.mean O u + C.mean O v = 0 ∧ 0 < C.mass u + C.mass v ∧
      R = (C.energy O u du + C.energy O v dv) / (C.mass u + C.mass v)} 3 := by
  have h := C.isLeast_rayleigh_of_exchange one_ne_zero O hC hinj hsym
  have e : 2 * ((1 : ℕ) : ℝ) + 1 = 3 := by norm_num
  rwa [e] at h

end YauFirstEigenvalue.LowDimWindow
