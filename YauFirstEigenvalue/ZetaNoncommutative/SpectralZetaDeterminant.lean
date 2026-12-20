module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-!
# Spectral zeta function and zeta-regularised determinant (conditional)

For a closed minimal hypersurface `Σⁿ ⊂ Sⁿ⁺¹` with nonzero Laplace eigenvalues
`0 < λ₁ ≤ λ₂ ≤ …`, `ζ(s) = Σ λₖ^{-s}` and `log det' Δ = -ζ'(0)`.
Takahashi/coordinate functions give `λ₁ ≤ n`. This module proves only elementary facts:

* `zeta_excess_pos`: the excess `δ(s) = λ₁^{-s} - n^{-s}` is positive when `λ₁ < n`, `s > 0`;
* `logdet_shift_pos`: the log-determinant shift `log (n / λ₁)` is positive when `λ₁ < n`;
* `zeta_of_mellin_heat`: from the Mellin-heat identity `Γ(s) ζ(s) = ∫ t^{s-1} (Z(t) - 1) dt`
  (a **hypothesis**, not proved here) one solves for `ζ(s)`;
* `zeta_determinant_yau_rigidity`: if the *assumed* comparison `ζ(s) ≤ ζ_model(s)` holds,
  where the model replaces the `λ₁`-block by `n` and keeps the same tail, then `λ₁ = n`.

The comparison hypothesis is not known to hold; it is equivalent in strength to the
conjecture. Nothing here proves Yau's conjecture.
-/

namespace YauFirstEigenvalue.ZetaNoncommutative

open Real

/-- Truncated spectral zeta function on finitely many eigenvalues. -/
noncomputable def zetaTrunc {N : ℕ} (lam : Fin N → ℝ) (s : ℝ) : ℝ :=
  ∑ k, lam k ^ (-s)

/-- Each term of a truncated zeta sum with positive eigenvalues is positive. -/
theorem zetaTrunc_pos {N : ℕ} (lam : Fin N → ℝ) (hN : 0 < N)
    (hpos : ∀ k, 0 < lam k) (s : ℝ) : 0 < zetaTrunc lam s := by
  unfold zetaTrunc
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  exact Finset.sum_pos (fun k _ => Real.rpow_pos_of_pos (hpos k) _) hne

/-- Truncated zeta is antitone in the eigenvalues for `s ≥ 0`. -/
theorem zetaTrunc_anti {N : ℕ} (lam mu : Fin N → ℝ) (hpos : ∀ k, 0 < lam k)
    (hle : ∀ k, lam k ≤ mu k) {s : ℝ} (hs : 0 ≤ s) :
    zetaTrunc mu s ≤ zetaTrunc lam s := by
  unfold zetaTrunc
  exact Finset.sum_le_sum fun k _ =>
    Real.rpow_le_rpow_of_nonpos (hpos k) (hle k) (by linarith)

/-- Zeta excess `δ(s) = λ₁^{-s} - n^{-s}`. -/
noncomputable def zetaExcess (lam1 n s : ℝ) : ℝ := lam1 ^ (-s) - n ^ (-s)

theorem zeta_excess_pos {lam1 n s : ℝ} (h1 : 0 < lam1) (hlt : lam1 < n) (hs : 0 < s) :
    0 < zetaExcess lam1 n s := by
  unfold zetaExcess
  have := Real.rpow_lt_rpow_of_neg h1 hlt (by linarith : -s < 0)
  linarith

theorem zeta_excess_eq_zero_of_eq {n s : ℝ} : zetaExcess n n s = 0 := by
  simp [zetaExcess]

/-- Nonpositive excess at some `s > 0` forces `λ₁ ≥ n`. -/
theorem le_of_zeta_excess_nonpos {lam1 n s : ℝ} (h1 : 0 < lam1) (hn : 0 < n) (hs : 0 < s)
    (h : zetaExcess lam1 n s ≤ 0) : n ≤ lam1 := by
  unfold zetaExcess at h
  exact (Real.rpow_le_rpow_iff_of_neg h1 hn (by linarith : -s < 0)).1 (by linarith)

/-- Log-determinant shift: replacing `n` by `λ₁` in the spectrum shifts `log det'`
by `-log (n/λ₁)` per unit multiplicity. -/
theorem logdet_shift_eq {lam1 n : ℝ} (h1 : 0 < lam1) (hn : 0 < n) :
    Real.log (n / lam1) = Real.log n - Real.log lam1 :=
  Real.log_div hn.ne' h1.ne'

theorem logdet_shift_pos {lam1 n : ℝ} (h1 : 0 < lam1) (hlt : lam1 < n) :
    0 < Real.log (n / lam1) :=
  Real.log_pos ((one_lt_div h1).2 hlt)

/-- Mellin-heat identity solved for `ζ(s)`; the identity itself is a hypothesis. -/
theorem zeta_of_mellin_heat {s zeta heatMellin : ℝ} (hs : 0 < s)
    (h_mellin : Real.Gamma s * zeta = heatMellin) :
    zeta = heatMellin / Real.Gamma s := by
  have hG := Real.Gamma_pos_of_pos hs
  rw [← h_mellin]; field_simp

/-- Data for the conditional zeta-determinant rigidity argument. All analytic input
is in the fields `h_split`, `h_model` (shared tail) and the hypothesis `h_cmp`. -/
structure ZetaDeterminantData where
  n : ℝ
  lam1 : ℝ
  mult : ℝ
  s : ℝ
  zeta : ℝ
  zetaModel : ℝ
  tail : ℝ
  hn : 0 < n
  h1 : 0 < lam1
  hmult : 0 < mult
  hs : 0 < s
  h_takahashi : lam1 ≤ n
  h_split : zeta = mult * lam1 ^ (-s) + tail
  h_model : zetaModel = mult * n ^ (-s) + tail

/-- Excess of zeta over its model is `mult · δ(s)`. -/
theorem zeta_minus_model (D : ZetaDeterminantData) :
    D.zeta - D.zetaModel = D.mult * zetaExcess D.lam1 D.n D.s := by
  rw [D.h_split, D.h_model, zetaExcess]; ring

/-- If `λ₁ < n` the spectral zeta strictly exceeds the model. -/
theorem zeta_gt_model_of_gap (D : ZetaDeterminantData) (hlt : D.lam1 < D.n) :
    D.zetaModel < D.zeta := by
  have := zeta_minus_model D
  have := mul_pos D.hmult (zeta_excess_pos D.h1 hlt D.hs)
  linarith

/-- **Conditional** rigidity: under the *assumed* bound `ζ(s) ≤ ζ_model(s)`, `λ₁ = n`. -/
theorem zeta_determinant_yau_rigidity (D : ZetaDeterminantData)
    (h_cmp : D.zeta ≤ D.zetaModel) : D.lam1 = D.n := by
  have hm := zeta_minus_model D
  have hδ : zetaExcess D.lam1 D.n D.s ≤ 0 := by
    by_contra h
    push Not at h
    have := mul_pos D.hmult h
    linarith
  exact le_antisymm D.h_takahashi (le_of_zeta_excess_nonpos D.h1 D.hn D.hs hδ)

/-! ### Iteration 2: derivative of the truncated zeta and `log det'` -/

/-- Truncated log-determinant `Σ log λₖ`. -/
noncomputable def logdetTrunc {N : ℕ} (lam : Fin N → ℝ) : ℝ :=
  ∑ k, Real.log (lam k)

/-- `d/ds Σ λₖ^{-s} = -Σ log λₖ · λₖ^{-s}` for positive eigenvalues. -/
theorem hasDerivAt_zetaTrunc {N : ℕ} (lam : Fin N → ℝ) (hpos : ∀ k, 0 < lam k) (s : ℝ) :
    HasDerivAt (zetaTrunc lam) (-∑ k, Real.log (lam k) * lam k ^ (-s)) s := by
  have hfun : zetaTrunc lam = fun t => ∑ k, lam k ^ (-t) := rfl
  rw [hfun, ← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum fun k _ => ?_
  have h := ((Real.hasStrictDerivAt_const_rpow (hpos k) (-s)).hasDerivAt).comp s
    (hasDerivAt_neg s)
  convert h using 1 <;> first | rfl | ring

/-- For a finite spectrum, `-ζ'(0) = Σ log λₖ = log det'` (no regularisation needed). -/
theorem neg_zetaTrunc_deriv_zero {N : ℕ} (lam : Fin N → ℝ) (hpos : ∀ k, 0 < lam k) :
    -deriv (zetaTrunc lam) 0 = logdetTrunc lam := by
  rw [(hasDerivAt_zetaTrunc lam hpos 0).deriv]
  simp [logdetTrunc]

/-- Truncated `log det'` is monotone in the eigenvalues. -/
theorem logdetTrunc_mono {N : ℕ} (lam mu : Fin N → ℝ) (hpos : ∀ k, 0 < lam k)
    (hle : ∀ k, lam k ≤ mu k) : logdetTrunc lam ≤ logdetTrunc mu :=
  Finset.sum_le_sum fun k _ => Real.log_le_log (hpos k) (hle k)

/-- **Conditional** `log det'` rigidity: if the model `log det'` (λ₁-block replaced by `n`,
same tail) is *assumed* to be at most the actual one, then `λ₁ = n`. -/
theorem logdet_yau_rigidity {n lam1 mult tail ld ldModel : ℝ} (h1 : 0 < lam1)
    (hmult : 0 < mult) (h_tak : lam1 ≤ n)
    (h_split : ld = mult * Real.log lam1 + tail)
    (h_model : ldModel = mult * Real.log n + tail) (h_cmp : ldModel ≤ ld) : lam1 = n := by
  refine le_antisymm h_tak (not_lt.1 fun hlt => ?_)
  have hsh := logdet_shift_pos h1 hlt
  rw [logdet_shift_eq h1 (h1.trans hlt)] at hsh
  nlinarith

/-! ### Iteration 3: zeta excess controlled by the `log det'` shift -/

/-- Factorisation `δ(s) = λ₁^{-s} (1 - (λ₁/n)^s)`. -/
theorem zetaExcess_factor {lam1 n : ℝ} (h1 : 0 < lam1) (hn : 0 < n) (s : ℝ) :
    zetaExcess lam1 n s = lam1 ^ (-s) * (1 - (lam1 / n) ^ s) := by
  unfold zetaExcess
  rw [Real.div_rpow h1.le hn.le, mul_sub, mul_one, Real.rpow_neg h1.le, Real.rpow_neg hn.le]
  have ha : 0 < lam1 ^ s := Real.rpow_pos_of_pos h1 s
  have hb : 0 < n ^ s := Real.rpow_pos_of_pos hn s
  field_simp

/-- **Excess–determinant inequality** (unconditional, elementary):
`δ(s) ≤ s · log (n/λ₁) · λ₁^{-s}` for all real `s`. The zeta excess is at most linear in the
`log det'` shift; both vanish exactly when `λ₁ = n`. -/
theorem zetaExcess_le_logdet_shift {lam1 n s : ℝ} (h1 : 0 < lam1) (hn : 0 < n) :
    zetaExcess lam1 n s ≤ s * Real.log (n / lam1) * lam1 ^ (-s) := by
  rw [zetaExcess_factor h1 hn s]
  have hq : 0 < lam1 / n := div_pos h1 hn
  have hexp : (lam1 / n) ^ s = Real.exp (-(s * Real.log (n / lam1))) := by
    rw [Real.rpow_def_of_pos hq, ← inv_div, Real.log_inv]; ring_nf
  have key : 1 - (lam1 / n) ^ s ≤ s * Real.log (n / lam1) := by
    rw [hexp]; linarith [Real.add_one_le_exp (-(s * Real.log (n / lam1)))]
  have hp : 0 ≤ lam1 ^ (-s) := (Real.rpow_pos_of_pos h1 _).le
  nlinarith

/-- Strict antitonicity of the truncated zeta in the spectrum for `s > 0`: lowering any
single eigenvalue strictly raises `ζ_N(s)`. -/
theorem zetaTrunc_strict_anti {N : ℕ} (lam mu : Fin N → ℝ) (hpos : ∀ k, 0 < lam k)
    (hle : ∀ k, lam k ≤ mu k) (j : Fin N) (hj : lam j < mu j) {s : ℝ} (hs : 0 < s) :
    zetaTrunc mu s < zetaTrunc lam s := by
  unfold zetaTrunc
  exact Finset.sum_lt_sum
    (fun k _ => Real.rpow_le_rpow_of_nonpos (hpos k) (hle k) (by linarith))
    ⟨j, Finset.mem_univ _, Real.rpow_lt_rpow_of_neg (hpos j) hj (by linarith)⟩

/-! ### Iteration 4: two-sided excess/determinant sandwich -/

/-- Second factorisation `δ(s) = n^{-s} ((n/λ₁)^s - 1)`. -/
theorem zetaExcess_factor_n {lam1 n : ℝ} (h1 : 0 < lam1) (hn : 0 < n) (s : ℝ) :
    zetaExcess lam1 n s = n ^ (-s) * ((n / lam1) ^ s - 1) := by
  unfold zetaExcess
  rw [Real.div_rpow hn.le h1.le, mul_sub, mul_one, Real.rpow_neg h1.le, Real.rpow_neg hn.le]
  have ha : 0 < lam1 ^ s := Real.rpow_pos_of_pos h1 s
  have hb : 0 < n ^ s := Real.rpow_pos_of_pos hn s
  field_simp

/-- **Lower half of the sandwich** (unconditional): `s · log (n/λ₁) · n^{-s} ≤ δ(s)`.
Together with `zetaExcess_le_logdet_shift` this pins `δ(s)` between the `log det'` shift
weighted by `n^{-s}` and by `λ₁^{-s}`. -/
theorem logdet_shift_le_zetaExcess {lam1 n s : ℝ} (h1 : 0 < lam1) (hn : 0 < n) :
    s * Real.log (n / lam1) * n ^ (-s) ≤ zetaExcess lam1 n s := by
  rw [zetaExcess_factor_n h1 hn s]
  have hq : 0 < n / lam1 := div_pos hn h1
  have hexp : (n / lam1) ^ s = Real.exp (s * Real.log (n / lam1)) := by
    rw [Real.rpow_def_of_pos hq]; ring_nf
  have key : s * Real.log (n / lam1) ≤ (n / lam1) ^ s - 1 := by
    rw [hexp]; linarith [Real.add_one_le_exp (s * Real.log (n / lam1))]
  have hp : 0 ≤ n ^ (-s) := (Real.rpow_pos_of_pos hn _).le
  nlinarith

/-- **Conditional**: an upper bound `δ(s) ≤ ε` on the zeta excess (an analytic hypothesis)
forces `s · log (n/λ₁) ≤ ε · n^s`, i.e. quantitative closeness of `λ₁` to `n`. -/
theorem logdet_shift_le_of_excess_le {lam1 n s ε : ℝ} (h1 : 0 < lam1) (hn : 0 < n)
    (hε : zetaExcess lam1 n s ≤ ε) : s * Real.log (n / lam1) ≤ ε * n ^ s := by
  have h := (logdet_shift_le_zetaExcess (s := s) h1 hn).trans hε
  have hb : 0 < n ^ s := Real.rpow_pos_of_pos hn s
  rw [Real.rpow_neg hn.le] at h
  have : s * Real.log (n / lam1) * (n ^ s)⁻¹ * n ^ s ≤ ε * n ^ s :=
    mul_le_mul_of_nonneg_right h hb.le
  rwa [mul_assoc, inv_mul_cancel₀ hb.ne', mul_one] at this

/-- Tangent bound (unconditional, `s ≥ 0`): `s · (1 - λ₁/n) · n^{-s} ≤ δ(s)`, i.e.
`δ(s) ≥ s n^{-s-1} (n - λ₁)`, linear in the eigenvalue gap. -/
theorem zetaExcess_ge_tangent {lam1 n s : ℝ} (h1 : 0 < lam1) (hn : 0 < n) (hs : 0 ≤ s) :
    s * (1 - lam1 / n) * n ^ (-s) ≤ zetaExcess lam1 n s := by
  have hlog : 1 - lam1 / n ≤ Real.log (n / lam1) := by
    have := Real.one_sub_inv_le_log_of_pos (div_pos hn h1)
    rwa [inv_div] at this
  have hp : 0 ≤ n ^ (-s) := (Real.rpow_pos_of_pos hn _).le
  have : s * (1 - lam1 / n) * n ^ (-s) ≤ s * Real.log (n / lam1) * n ^ (-s) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hs) hp
  exact this.trans (logdet_shift_le_zetaExcess h1 hn)


/-! ### Iteration 5: explicit eigenvalue lower bound from a zeta-excess bound -/

/-- **Conditional** (`δ(s) ≤ ε` is the analytic hypothesis): for `s > 0`,
`λ₁ ≥ n · exp(-ε nˢ / s)`. As `ε → 0` this recovers `λ₁ → n`; it does not prove Yau. -/
theorem lam1_ge_of_excess_le {lam1 n s ε : ℝ} (h1 : 0 < lam1) (hn : 0 < n) (hs : 0 < s)
    (hε : zetaExcess lam1 n s ≤ ε) : n * Real.exp (-(ε * n ^ s / s)) ≤ lam1 := by
  have h := logdet_shift_le_of_excess_le h1 hn hε
  have hlog : Real.log n - Real.log lam1 ≤ ε * n ^ s / s := by
    rw [le_div_iff₀ hs, ← Real.log_div hn.ne' h1.ne']; linarith
  have hexp : Real.exp (Real.log n - ε * n ^ s / s) ≤ lam1 := by
    calc Real.exp (Real.log n - ε * n ^ s / s) ≤ Real.exp (Real.log lam1) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = lam1 := Real.exp_log h1
  rwa [sub_eq_add_neg, Real.exp_add, Real.exp_log hn] at hexp

/-! ### Iteration 6: uniform excess bound in the window `[n/2, n]` -/

/-- **Conditional** (`n/2 ≤ λ₁` is a hypothesis, e.g. Choi–Wang-type): for `s ≥ 0`,
`δ(s) ≤ (2ˢ - 1) n^{-s}`. A uniform ceiling on the zeta excess over the window. -/
theorem zetaExcess_le_half_window {lam1 n s : ℝ} (hn : 0 < n) (hs : 0 ≤ s)
    (h_half : n / 2 ≤ lam1) : zetaExcess lam1 n s ≤ ((2 : ℝ) ^ s - 1) * n ^ (-s) := by
  unfold zetaExcess
  have h2 : (0 : ℝ) < n / 2 := by linarith
  have hle : lam1 ^ (-s) ≤ (n / 2) ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos h2 h_half (by linarith)
  have heq : (n / 2) ^ (-s) = (2 : ℝ) ^ s * n ^ (-s) := by
    rw [Real.div_rpow hn.le (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      div_inv_eq_mul, mul_comm]
  rw [heq] at hle
  linarith

/-! ### Iteration 7: log-determinant shift in the window `[n/2, n]` -/

/-- **Conditional** (`n/2 ≤ λ₁` is a hypothesis; `λ₁ ≤ n` is Takahashi's bound): the
per-multiplicity `log det'` shift satisfies `0 ≤ log (n/λ₁) ≤ log 2`. -/
theorem logdet_shift_window {lam1 n : ℝ} (hn : 0 < n) (h_half : n / 2 ≤ lam1)
    (h_le : lam1 ≤ n) : 0 ≤ Real.log (n / lam1) ∧ Real.log (n / lam1) ≤ Real.log 2 := by
  have h1 : 0 < lam1 := by linarith
  refine ⟨Real.log_nonneg ((one_le_div h1).2 h_le), ?_⟩
  apply Real.log_le_log (div_pos hn h1)
  rw [div_le_iff₀ h1]; linarith

/-! ### Iteration 8: heat-trace excess (the `t`-side of the Mellin picture) -/

/-- Heat-trace excess of the `λ₁`-block over the model value `n`: `e^{-tλ₁} - e^{-tn}`. -/
noncomputable def heatExcess (lam1 n t : ℝ) : ℝ :=
  Real.exp (-(t * lam1)) - Real.exp (-(t * n))

/-- For `t > 0` and `λ₁ < n` the heat-trace excess is strictly positive. -/
theorem heatExcess_pos {lam1 n t : ℝ} (ht : 0 < t) (hlt : lam1 < n) :
    0 < heatExcess lam1 n t := by
  unfold heatExcess
  have : -(t * n) < -(t * lam1) := by nlinarith
  linarith [Real.exp_lt_exp.mpr this]

/-- **Conditional** (`heatExcess ≤ 0` at one `t > 0` is the analytic hypothesis): `n ≤ λ₁`.
Combined with Takahashi's `λ₁ ≤ n` this gives `λ₁ = n`; the hypothesis is not proved. -/
theorem le_of_heatExcess_nonpos {lam1 n t : ℝ} (ht : 0 < t)
    (h : heatExcess lam1 n t ≤ 0) : n ≤ lam1 := by
  by_contra hc
  exact absurd h (not_le.mpr (heatExcess_pos ht (lt_of_not_ge hc)))

/-- **Conditional** (`n/2 ≤ λ₁` is a hypothesis): `heatExcess ≤ e^{-tn/2} - e^{-tn}` for `t ≥ 0`. -/
theorem heatExcess_le_half_window {lam1 n t : ℝ} (ht : 0 ≤ t) (h_half : n / 2 ≤ lam1) :
    heatExcess lam1 n t ≤ Real.exp (-(t * (n / 2))) - Real.exp (-(t * n)) := by
  unfold heatExcess
  have : -(t * lam1) ≤ -(t * (n / 2)) := by nlinarith
  linarith [Real.exp_le_exp.mpr this]

/-! ### Iteration 9: tangent sandwich for the heat-trace excess -/

/-- Unconditional lower bound from `1 + x ≤ eˣ`: `t(n-λ₁)e^{-tn} ≤ heatExcess`. -/
theorem heatExcess_ge_tangent (lam1 n t : ℝ) :
    t * (n - lam1) * Real.exp (-(t * n)) ≤ heatExcess lam1 n t := by
  unfold heatExcess
  have h := Real.add_one_le_exp (t * (n - lam1))
  have he : Real.exp (-(t * lam1)) = Real.exp (-(t * n)) * Real.exp (t * (n - lam1)) := by
    rw [← Real.exp_add]; ring_nf
  rw [he]
  nlinarith [Real.exp_pos (-(t * n))]

/-- Unconditional upper bound from `1 - x ≤ e^{-x}`: `heatExcess ≤ t(n-λ₁)e^{-tλ₁}`. -/
theorem heatExcess_le_tangent (lam1 n t : ℝ) :
    heatExcess lam1 n t ≤ t * (n - lam1) * Real.exp (-(t * lam1)) := by
  unfold heatExcess
  have h := Real.add_one_le_exp (-(t * (n - lam1)))
  have he : Real.exp (-(t * n)) = Real.exp (-(t * lam1)) * Real.exp (-(t * (n - lam1))) := by
    rw [← Real.exp_add]; ring_nf
  rw [he]
  nlinarith [Real.exp_pos (-(t * lam1))]

/-- **Conditional** (`heatExcess ≤ ε` at some `t > 0` is a hypothesis): `n - ε e^{tn}/t ≤ λ₁`. -/
theorem lam1_ge_of_heatExcess_le {lam1 n t ε : ℝ} (ht : 0 < t)
    (h : heatExcess lam1 n t ≤ ε) : n - ε * Real.exp (t * n) / t ≤ lam1 := by
  have h1 := heatExcess_ge_tangent lam1 n t
  have hE : Real.exp (-(t * n)) * Real.exp (t * n) = 1 := by
    rw [← Real.exp_add]; simp
  have hpos := Real.exp_pos (t * n)
  have key : t * (n - lam1) ≤ ε * Real.exp (t * n) := by
    have := mul_le_mul_of_nonneg_right (h1.trans h) hpos.le
    calc t * (n - lam1) = t * (n - lam1) * Real.exp (-(t * n)) * Real.exp (t * n) := by
          rw [mul_assoc _ (Real.exp _), hE, mul_one]
      _ ≤ ε * Real.exp (t * n) := this
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ ht]
  linarith

/-! ### Iteration 10: exponential window from the `log det'` shift -/

/-- **Conditional** (`log (n/λ₁) ≤ ε` is a hypothesis): `n e^{-ε} ≤ λ₁`. -/
theorem lam1_ge_of_logdet_shift_le {lam1 n ε : ℝ} (h1 : 0 < lam1) (hn : 0 < n)
    (h : Real.log (n / lam1) ≤ ε) : n * Real.exp (-ε) ≤ lam1 := by
  rw [Real.log_div hn.ne' h1.ne'] at h
  have hpos : 0 < n * Real.exp (-ε) := mul_pos hn (Real.exp_pos _)
  rw [← Real.log_le_log_iff hpos h1, Real.log_mul hn.ne' (Real.exp_pos _).ne', Real.log_exp]
  linarith

/-! ### Iteration 11: relative upper bound for the `log det'` shift -/

/-- Unconditional: `log (n/λ₁) ≤ (n - λ₁)/λ₁` for `λ₁, n > 0` (from `log x ≤ x - 1`). -/
theorem logdet_shift_le_relative {lam1 n : ℝ} (h1 : 0 < lam1) (hn : 0 < n) :
    Real.log (n / lam1) ≤ (n - lam1) / lam1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hn h1)
  rw [sub_div, div_self h1.ne']
  exact h

/-! ### Iteration 12: relative lower bound for the `log det'` shift -/

/-- Unconditional: `(n - λ₁)/n ≤ log (n/λ₁)` for `λ₁, n > 0` (from `log x ≤ x - 1` at
`x = λ₁/n`). With `logdet_shift_le_relative` this sandwiches the shift. -/
theorem relative_le_logdet_shift {lam1 n : ℝ} (h1 : 0 < lam1) (hn : 0 < n) :
    (n - lam1) / n ≤ Real.log (n / lam1) := by
  have h := Real.log_le_sub_one_of_pos (div_pos h1 hn)
  rw [Real.log_div h1.ne' hn.ne'] at h
  rw [Real.log_div hn.ne' h1.ne', sub_div, div_self hn.ne']
  linarith

/-! ### Iteration 13: linear comparability of the `log det'` shift on `[n/2, n]` -/

/-- **Conditional** (`n/2 ≤ λ₁ ≤ n` are hypotheses): `log (n/λ₁) ≤ 2 (n - λ₁)/n`.
With `relative_le_logdet_shift` the shift is within a factor 2 of `(n - λ₁)/n`. -/
theorem logdet_shift_le_two_relative {lam1 n : ℝ} (hn : 0 < n) (h_half : n / 2 ≤ lam1)
    (h_le : lam1 ≤ n) : Real.log (n / lam1) ≤ 2 * (n - lam1) / n := by
  have h1 : 0 < lam1 := by linarith
  refine (logdet_shift_le_relative h1 hn).trans ?_
  rw [div_le_div_iff₀ h1 hn]
  nlinarith

/-! ### Iteration 14: heat-trace excess linear in the gap on `[n/2, n]` -/

/-- **Conditional** (`n/2 ≤ λ₁` is a hypothesis): for `t ≥ 0`,
`heatExcess ≤ t (n - λ₁) e^{-tn/2}`, so the heat excess is linear in the gap `n - λ₁`. -/
theorem heatExcess_le_window_linear {lam1 n t : ℝ} (ht : 0 ≤ t) (h_half : n / 2 ≤ lam1)
    (h_le : lam1 ≤ n) :
    heatExcess lam1 n t ≤ t * (n - lam1) * Real.exp (-(t * (n / 2))) := by
  refine (heatExcess_le_tangent lam1 n t).trans ?_
  have hc : 0 ≤ t * (n - lam1) := mul_nonneg ht (by linarith)
  have : -(t * lam1) ≤ -(t * (n / 2)) := by nlinarith
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr this) hc

/-! ### Iteration 15: heat-trace excess controlled by the `log det'` shift -/

/-- **Conditional** (`n/2 ≤ λ₁ ≤ n` are hypotheses): for `t ≥ 0`,
`heatExcess ≤ t · n · log (n/λ₁) · e^{-tn/2}`, linking the heat side to the `log det'` side. -/
theorem heatExcess_le_logdet_shift_window {lam1 n t : ℝ} (hn : 0 < n) (ht : 0 ≤ t)
    (h_half : n / 2 ≤ lam1) (h_le : lam1 ≤ n) :
    heatExcess lam1 n t ≤ t * n * Real.log (n / lam1) * Real.exp (-(t * (n / 2))) := by
  have h1 : 0 < lam1 := by linarith
  refine (heatExcess_le_window_linear ht h_half h_le).trans ?_
  have hr := relative_le_logdet_shift h1 hn
  rw [div_le_iff₀ hn] at hr
  have hg : n - lam1 ≤ n * Real.log (n / lam1) := by linarith
  have := mul_le_mul_of_nonneg_left hg ht
  have he := (Real.exp_pos (-(t * (n / 2)))).le
  calc t * (n - lam1) * Real.exp (-(t * (n / 2)))
      ≤ t * (n * Real.log (n / lam1)) * Real.exp (-(t * (n / 2))) :=
        mul_le_mul_of_nonneg_right this he
    _ = t * n * Real.log (n / lam1) * Real.exp (-(t * (n / 2))) := by ring

/-! ### Iteration 16: heat-trace excess bounded below by the `log det'` shift -/

/-- **Conditional** (`n/2 ≤ λ₁ ≤ n` are hypotheses): for `t ≥ 0`,
`t · (n/2) · log (n/λ₁) · e^{-tn} ≤ heatExcess`. Together with
`heatExcess_le_logdet_shift_window` the heat excess is two-sided comparable to `log (n/λ₁)`. -/
theorem logdet_shift_window_le_heatExcess {lam1 n t : ℝ} (hn : 0 < n) (ht : 0 ≤ t)
    (h_half : n / 2 ≤ lam1) (h_le : lam1 ≤ n) :
    t * (n / 2) * Real.log (n / lam1) * Real.exp (-(t * n)) ≤ heatExcess lam1 n t := by
  have h1 : 0 < lam1 := by linarith
  have hr := logdet_shift_le_relative h1 hn
  rw [le_div_iff₀ h1] at hr
  have hl : 0 ≤ Real.log (n / lam1) := Real.log_nonneg ((one_le_div h1).2 h_le)
  have hg : n / 2 * Real.log (n / lam1) ≤ n - lam1 := by nlinarith
  have he := (Real.exp_pos (-(t * n))).le
  refine le_trans ?_ (heatExcess_ge_tangent lam1 n t)
  calc t * (n / 2) * Real.log (n / lam1) * Real.exp (-(t * n))
      = t * (n / 2 * Real.log (n / lam1)) * Real.exp (-(t * n)) := by ring
    _ ≤ t * (n - lam1) * Real.exp (-(t * n)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg ht) he

/-! ### Iteration 17: monotonicity of the heat-trace excess in `λ₁` -/

/-- For `t ≥ 0` the heat excess is antitone in `λ₁`: `λ ≤ μ ⇒ heatExcess μ ≤ heatExcess λ`.
Elementary; any lower bound on `λ₁` (an analytic input) transfers to an upper bound here. -/
theorem heatExcess_anti_lam1 {lam mu n t : ℝ} (ht : 0 ≤ t) (hle : lam ≤ mu) :
    heatExcess mu n t ≤ heatExcess lam n t := by
  unfold heatExcess
  have : -(t * mu) ≤ -(t * lam) := by nlinarith
  linarith [Real.exp_le_exp.mpr this]

/-- Strict version: for `t > 0`, `λ < μ ⇒ heatExcess μ < heatExcess λ`. -/
theorem heatExcess_strict_anti_lam1 {lam mu n t : ℝ} (ht : 0 < t) (hlt : lam < mu) :
    heatExcess mu n t < heatExcess lam n t := by
  unfold heatExcess
  have : -(t * mu) < -(t * lam) := by nlinarith
  linarith [Real.exp_lt_exp.mpr this]

/-! ### Iteration 18: monotonicity of the zeta excess in `λ₁` -/

/-- For `s ≥ 0` and `0 < λ ≤ μ`, `zetaExcess μ n s ≤ zetaExcess λ n s` (elementary).
Any lower bound on `λ₁` (an analytic input) transfers to an upper bound on `δ(s)`. -/
theorem zetaExcess_anti_lam1 {lam mu n s : ℝ} (hlam : 0 < lam) (hs : 0 ≤ s)
    (hle : lam ≤ mu) : zetaExcess mu n s ≤ zetaExcess lam n s := by
  unfold zetaExcess
  have := Real.rpow_le_rpow_of_nonpos hlam hle (by linarith : -s ≤ 0)
  linarith

/-- Strict version: for `s > 0` and `0 < λ < μ`, `zetaExcess μ n s < zetaExcess λ n s`. -/
theorem zetaExcess_strict_anti_lam1 {lam mu n s : ℝ} (hlam : 0 < lam) (hs : 0 < s)
    (hlt : lam < mu) : zetaExcess mu n s < zetaExcess lam n s := by
  unfold zetaExcess
  have := Real.rpow_lt_rpow_of_neg hlam hlt (by linarith : -s < 0)
  linarith

/-! ### Iteration 19: monotonicity of the excesses in the model eigenvalue `n` -/

/-- For `s ≥ 0` and `0 < n ≤ m`, `zetaExcess λ n s ≤ zetaExcess λ m s` (elementary). -/
theorem zetaExcess_mono_n {lam n m s : ℝ} (hn : 0 < n) (hs : 0 ≤ s) (hle : n ≤ m) :
    zetaExcess lam n s ≤ zetaExcess lam m s := by
  unfold zetaExcess
  have := Real.rpow_le_rpow_of_nonpos hn hle (by linarith : -s ≤ 0)
  linarith

/-- For `t ≥ 0` and `n ≤ m`, `heatExcess λ n t ≤ heatExcess λ m t` (elementary). -/
theorem heatExcess_mono_n {lam n m t : ℝ} (ht : 0 ≤ t) (hle : n ≤ m) :
    heatExcess lam n t ≤ heatExcess lam m t := by
  unfold heatExcess
  have : -(t * m) ≤ -(t * n) := by nlinarith
  linarith [Real.exp_le_exp.mpr this]

/-! ### Iteration 20: cocycle identities for the excesses -/

/-- Cocycle: `zetaExcess λ n s = zetaExcess λ m s + zetaExcess m n s` (pure algebra). -/
theorem zetaExcess_cocycle (lam m n s : ℝ) :
    zetaExcess lam n s = zetaExcess lam m s + zetaExcess m n s := by
  unfold zetaExcess; ring

/-- Cocycle: `heatExcess λ n t = heatExcess λ m t + heatExcess m n t` (pure algebra). -/
theorem heatExcess_cocycle (lam m n t : ℝ) :
    heatExcess lam n t = heatExcess lam m t + heatExcess m n t := by
  unfold heatExcess; ring

/-- `heatExcess n n t = 0`. -/
theorem heatExcess_self (n t : ℝ) : heatExcess n n t = 0 := by
  unfold heatExcess; ring

/-! ### Iteration 21: antisymmetry and `log det'` gap detection -/

/-- Antisymmetry: `zetaExcess λ n s = -zetaExcess n λ s` (pure algebra). -/
theorem zetaExcess_antisymm (lam n s : ℝ) : zetaExcess lam n s = -zetaExcess n lam s := by
  unfold zetaExcess; ring

/-- Antisymmetry: `heatExcess λ n t = -heatExcess n λ t` (pure algebra). -/
theorem heatExcess_antisymm (lam n t : ℝ) : heatExcess lam n t = -heatExcess n lam t := by
  unfold heatExcess; ring

/-- For `0 < λ₁ ≤ n`: `log (n/λ₁) ≤ 0 ↔ λ₁ = n`. Restates the gap; does not decide it. -/
theorem logdet_shift_nonpos_iff {lam1 n : ℝ} (h1 : 0 < lam1) (hle : lam1 ≤ n) :
    Real.log (n / lam1) ≤ 0 ↔ lam1 = n := by
  constructor
  · intro h
    by_contra hne
    linarith [logdet_shift_pos h1 (lt_of_le_of_ne hle hne)]
  · intro h; rw [h, div_self (by linarith : n ≠ 0), Real.log_one]

/-! ### Iteration 22: `log det'` shift cocycle and strict antitonicity -/

/-- Cocycle (positive reals): `log (n/λ) = log (n/m) + log (m/λ)`. Pure algebra. -/
theorem logdet_shift_cocycle {lam m n : ℝ} (hl : 0 < lam) (hm : 0 < m) (hn : 0 < n) :
    Real.log (n / lam) = Real.log (n / m) + Real.log (m / lam) := by
  rw [Real.log_div hn.ne' hl.ne', Real.log_div hn.ne' hm.ne', Real.log_div hm.ne' hl.ne']
  ring

/-- Strict antitonicity in `λ₁`: `0 < λ < μ`, `0 < n` ⇒ `log (n/μ) < log (n/λ)`. -/
theorem logdet_shift_strict_anti {lam mu n : ℝ} (hl : 0 < lam) (hlt : lam < mu) (hn : 0 < n) :
    Real.log (n / mu) < Real.log (n / lam) :=
  Real.log_lt_log (div_pos hn (hl.trans hlt)) (div_lt_div_of_pos_left hn hl hlt)

/-! ### Iteration 23: injectivity of the `log det'` shift; strict monotonicity in `n` -/

/-- Injectivity (positive reals): `log (n/λ) = log (n/μ) ↔ λ = μ`. Pure algebra. -/
theorem logdet_shift_inj {lam mu n : ℝ} (hl : 0 < lam) (hm : 0 < mu) (hn : 0 < n) :
    Real.log (n / lam) = Real.log (n / mu) ↔ lam = mu := by
  constructor
  · intro h
    rcases lt_trichotomy lam mu with hlt | heq | hgt
    · exact absurd h (logdet_shift_strict_anti hl hlt hn).ne'
    · exact heq
    · exact absurd h (logdet_shift_strict_anti hm hgt hn).ne
  · intro h; rw [h]

/-- Strict monotonicity in the dimension: `0 < λ`, `0 < n < n'` ⇒ `log (n/λ) < log (n'/λ)`. -/
theorem logdet_shift_strict_mono_n {lam n n' : ℝ} (hl : 0 < lam) (hn : 0 < n) (hlt : n < n') :
    Real.log (n / lam) < Real.log (n' / lam) :=
  Real.log_lt_log (div_pos hn hl) (div_lt_div_of_pos_right hlt hl)

/-! ### Iteration 24: injectivity of the heat and zeta excesses in `λ₁` -/

/-- For `t > 0`, the heat excess determines `λ₁`: `e^{-tλ}-e^{-tn} = e^{-tμ}-e^{-tn} ↔ λ = μ`. -/
theorem heatExcess_inj_lam1 {lam mu n t : ℝ} (ht : 0 < t) :
    heatExcess lam n t = heatExcess mu n t ↔ lam = mu := by
  constructor
  · intro h
    rcases lt_trichotomy lam mu with hlt | heq | hgt
    · exact absurd h (heatExcess_strict_anti_lam1 (n := n) ht hlt).ne'
    · exact heq
    · exact absurd h (heatExcess_strict_anti_lam1 (n := n) ht hgt).ne
  · intro h; rw [h]

/-- For `s > 0` and positive `λ, μ`, the zeta excess determines `λ₁`. -/
theorem zetaExcess_inj_lam1 {lam mu n s : ℝ} (hl : 0 < lam) (hm : 0 < mu) (hs : 0 < s) :
    zetaExcess lam n s = zetaExcess mu n s ↔ lam = mu := by
  constructor
  · intro h
    rcases lt_trichotomy lam mu with hlt | heq | hgt
    · exact absurd h (zetaExcess_strict_anti_lam1 (n := n) hl hs hlt).ne'
    · exact heq
    · exact absurd h (zetaExcess_strict_anti_lam1 (n := n) hm hs hgt).ne
  · intro h; rw [h]

/-! ### Iteration 25: vanishing of the excesses characterises `λ₁ = n` -/

/-- For `t > 0`: `heatExcess λ n t = 0 ↔ λ = n`. Unconditional algebra; deciding the
vanishing for a minimal hypersurface is exactly the open gap. -/
theorem heatExcess_eq_zero_iff {lam n t : ℝ} (ht : 0 < t) :
    heatExcess lam n t = 0 ↔ lam = n := by
  rw [← heatExcess_self n t]; exact heatExcess_inj_lam1 ht

/-- For `s > 0` and `λ, n > 0`: `zetaExcess λ n s = 0 ↔ λ = n`. Unconditional algebra. -/
theorem zetaExcess_eq_zero_iff {lam n s : ℝ} (hl : 0 < lam) (hn : 0 < n) (hs : 0 < s) :
    zetaExcess lam n s = 0 ↔ lam = n := by
  rw [← (zeta_excess_eq_zero_of_eq : zetaExcess n n s = 0)]
  exact zetaExcess_inj_lam1 hl hn hs

/-! ### Iteration 26: nonnegativity of the zeta excess under Takahashi's bound -/

/-- For `0 < λ ≤ n` (Takahashi's `λ₁ ≤ n`) and `s ≥ 0`: `0 ≤ zetaExcess λ n s`.
Unconditional algebra; it does not decide whether the excess vanishes. -/
theorem zetaExcess_nonneg {lam n s : ℝ} (hl : 0 < lam) (hle : lam ≤ n) (hs : 0 ≤ s) :
    0 ≤ zetaExcess lam n s := by
  unfold zetaExcess
  have := Real.rpow_le_rpow_of_nonpos hl hle (by linarith : -s ≤ 0)
  linarith

/-! ### Iteration 27: strict half-window ceiling for the zeta excess -/

/-- **Conditional** (`n/2 < λ₁` is a hypothesis): for `s > 0`, the half-window ceiling is
strict, `δ(s) < (2ˢ - 1) n^{-s}`; equality in `zetaExcess_le_half_window` needs `λ₁ = n/2`. -/
theorem zetaExcess_lt_half_window {lam1 n s : ℝ} (hn : 0 < n) (hs : 0 < s)
    (h_half : n / 2 < lam1) : zetaExcess lam1 n s < ((2 : ℝ) ^ s - 1) * n ^ (-s) := by
  have h2 : (0 : ℝ) < n / 2 := by linarith
  have hlt := zetaExcess_strict_anti_lam1 (n := n) h2 hs h_half
  have hle := zetaExcess_le_half_window hn hs.le (le_refl (n / 2))
  linarith

/-! ### Iteration 28: strict half-window ceilings for the heat excess and `log det'` shift -/

/-- **Conditional** (`n/2 < λ₁` is a hypothesis): for `t > 0`,
`heatExcess λ₁ n t < e^{-tn/2} - e^{-tn}`; equality in `heatExcess_le_half_window` needs
`λ₁ = n/2`. -/
theorem heatExcess_lt_half_window {lam1 n t : ℝ} (ht : 0 < t) (h_half : n / 2 < lam1) :
    heatExcess lam1 n t < Real.exp (-(t * (n / 2))) - Real.exp (-(t * n)) := by
  have := heatExcess_strict_anti_lam1 (n := n) ht h_half
  unfold heatExcess at this ⊢
  linarith

/-- **Conditional** (`n/2 < λ₁` is a hypothesis): `log (n/λ₁) < log 2` for `n > 0`. -/
theorem logdet_shift_lt_log_two {lam1 n : ℝ} (hn : 0 < n) (h_half : n / 2 < lam1) :
    Real.log (n / lam1) < Real.log 2 := by
  have h1 : 0 < lam1 := by linarith
  apply Real.log_lt_log (div_pos hn h1)
  rw [div_lt_iff₀ h1]; linarith

/-! ### Iteration 29: exact `s = 1` zeta excess -/

/-- Exact identity at `s = 1`: `λ₁⁻¹ - n⁻¹ = (n - λ₁)/(n λ₁)` for `λ₁, n > 0`. -/
theorem zetaExcess_one {lam1 n : ℝ} (h1 : 0 < lam1) (hn : 0 < n) :
    zetaExcess lam1 n 1 = (n - lam1) / (n * lam1) := by
  unfold zetaExcess
  rw [Real.rpow_neg_one, Real.rpow_neg_one]
  field_simp

/-! ### Iteration 30: `s = 2` zeta excess factors through `s = 1` -/

/-- Exact identity: `λ₁⁻² - n⁻² = (λ₁⁻¹ - n⁻¹)(λ₁⁻¹ + n⁻¹)` for `λ₁, n > 0`. -/
theorem zetaExcess_two_factor {lam1 n : ℝ} (h1 : 0 < lam1) (hn : 0 < n) :
    zetaExcess lam1 n 2 = zetaExcess lam1 n 1 * (lam1⁻¹ + n⁻¹) := by
  rw [zetaExcess_one h1 hn]
  unfold zetaExcess
  rw [show (-(2 : ℝ)) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, Real.rpow_intCast]
  field_simp
  ring

/-! ### Iteration 31: `s = 1` excess is linearly equivalent to the gap on the half-window -/

/-- **Conditional** (`n/2 ≤ λ₁ ≤ n` are hypotheses): the `s = 1` excess is sandwiched
`(n - λ₁)/n² ≤ δ(1) ≤ 2(n - λ₁)/n²`. Algebra; proves nothing about Yau. -/
theorem zetaExcess_one_gap_sandwich {lam1 n : ℝ} (hn : 0 < n) (h_half : n / 2 ≤ lam1)
    (hle : lam1 ≤ n) :
    (n - lam1) / n ^ 2 ≤ zetaExcess lam1 n 1 ∧ zetaExcess lam1 n 1 ≤ 2 * (n - lam1) / n ^ 2 := by
  have h1 : 0 < lam1 := by linarith
  have hg : 0 ≤ n - lam1 := by linarith
  rw [zetaExcess_one h1 hn]
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hg (mul_nonneg hn.le (sub_nonneg.2 hle))]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hg (mul_nonneg hn.le (sub_nonneg.2 h_half))]

/-! ### Iteration 32: `log det'` shift sandwiched by the `s = 1` zeta excess -/

/-- Unconditional (`λ₁, n > 0`): `λ₁ δ(1) ≤ log (n/λ₁) ≤ n δ(1)`. Algebra plus
`log x ≤ x - 1`; proves nothing about Yau. -/
theorem logdet_shift_zeta_one_sandwich {lam1 n : ℝ} (h1 : 0 < lam1) (hn : 0 < n) :
    lam1 * zetaExcess lam1 n 1 ≤ Real.log (n / lam1)
      ∧ Real.log (n / lam1) ≤ n * zetaExcess lam1 n 1 := by
  rw [zetaExcess_one h1 hn]
  have hlo := relative_le_logdet_shift h1 hn
  have hhi := logdet_shift_le_relative h1 hn
  have e1 : lam1 * ((n - lam1) / (n * lam1)) = (n - lam1) / n := by field_simp
  have e2 : n * ((n - lam1) / (n * lam1)) = (n - lam1) / lam1 := by field_simp
  rw [e1, e2]
  exact ⟨hlo, hhi⟩

/-- **Conditional** (`n/2 ≤ λ₁ ≤ n` are hypotheses): `(n/2) δ(1) ≤ log (n/λ₁) ≤ n δ(1)`. -/
theorem logdet_shift_zeta_one_window {lam1 n : ℝ} (hn : 0 < n) (h_half : n / 2 ≤ lam1)
    (hle : lam1 ≤ n) :
    n / 2 * zetaExcess lam1 n 1 ≤ Real.log (n / lam1)
      ∧ Real.log (n / lam1) ≤ n * zetaExcess lam1 n 1 := by
  have h1 : 0 < lam1 := by linarith
  obtain ⟨hlo, hhi⟩ := logdet_shift_zeta_one_sandwich h1 hn
  have hd : 0 ≤ zetaExcess lam1 n 1 := by
    rw [zetaExcess_one h1 hn]; exact div_nonneg (by linarith) (by positivity)
  exact ⟨le_trans (mul_le_mul_of_nonneg_right h_half hd) hlo, hhi⟩

/-! ### Iteration 33: `s = 2` excess is comparable to `s = 1` excess on the half-window -/

/-- **Conditional** (`n/2 ≤ λ₁ ≤ n` are hypotheses): `(2/n) δ(1) ≤ δ(2) ≤ (3/n) δ(1)`,
via `δ(2) = δ(1)(λ₁⁻¹ + n⁻¹)`. Algebra; proves nothing about Yau. -/
theorem zetaExcess_two_one_window {lam1 n : ℝ} (hn : 0 < n) (h_half : n / 2 ≤ lam1)
    (hle : lam1 ≤ n) :
    2 / n * zetaExcess lam1 n 1 ≤ zetaExcess lam1 n 2
      ∧ zetaExcess lam1 n 2 ≤ 3 / n * zetaExcess lam1 n 1 := by
  have h1 : 0 < lam1 := by linarith
  have hd : 0 ≤ zetaExcess lam1 n 1 := by
    rw [zetaExcess_one h1 hn]; exact div_nonneg (by linarith) (by positivity)
  rw [zetaExcess_two_factor h1 hn]
  have hlo : 2 / n ≤ lam1⁻¹ + n⁻¹ := by
    have : n⁻¹ ≤ lam1⁻¹ := inv_anti₀ h1 hle
    rw [div_eq_mul_inv]; linarith
  have hhi : lam1⁻¹ + n⁻¹ ≤ 3 / n := by
    have : lam1⁻¹ ≤ 2 / n := by
      rw [inv_le_comm₀ h1 (by positivity), inv_div]; linarith
    rw [show (3 : ℝ) / n = 2 / n + n⁻¹ by field_simp; norm_num]; linarith
  constructor
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_left hlo hd
  · rw [mul_comm (3 / n)]; exact mul_le_mul_of_nonneg_left hhi hd

/-! ### Iteration 34: `s = 2` excess sandwiched by the `log det'` shift -/

/-- **Conditional** (`n/2 ≤ λ₁ ≤ n` are hypotheses):
`(2/n²) log (n/λ₁) ≤ δ(2) ≤ (6/n²) log (n/λ₁)`, chaining iterations 32 and 33.
Algebra; proves nothing about Yau. -/
theorem zetaExcess_two_logdet_window {lam1 n : ℝ} (hn : 0 < n) (h_half : n / 2 ≤ lam1)
    (hle : lam1 ≤ n) :
    2 / n ^ 2 * Real.log (n / lam1) ≤ zetaExcess lam1 n 2
      ∧ zetaExcess lam1 n 2 ≤ 6 / n ^ 2 * Real.log (n / lam1) := by
  obtain ⟨hL1, hL2⟩ := logdet_shift_zeta_one_window hn h_half hle
  obtain ⟨hZ1, hZ2⟩ := zetaExcess_two_one_window hn h_half hle
  have hd1 : Real.log (n / lam1) / n ≤ zetaExcess lam1 n 1 := by
    rw [div_le_iff₀ hn]; linarith
  have hd2 : zetaExcess lam1 n 1 ≤ 2 / n * Real.log (n / lam1) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hn]; linarith
  have h2n : (0 : ℝ) ≤ 2 / n := by positivity
  have h3n : (0 : ℝ) ≤ 3 / n := by positivity
  constructor
  · calc 2 / n ^ 2 * Real.log (n / lam1) = 2 / n * (Real.log (n / lam1) / n) := by
          field_simp
      _ ≤ 2 / n * zetaExcess lam1 n 1 := mul_le_mul_of_nonneg_left hd1 h2n
      _ ≤ _ := hZ1
  · calc zetaExcess lam1 n 2 ≤ 3 / n * zetaExcess lam1 n 1 := hZ2
      _ ≤ 3 / n * (2 / n * Real.log (n / lam1)) := mul_le_mul_of_nonneg_left hd2 h3n
      _ = 6 / n ^ 2 * Real.log (n / lam1) := by field_simp; ring

/-! ### Iteration 35: `s = 3` excess factors through `s = 1` and its half-window sandwich -/

/-- Exact identity: `λ₁⁻³ - n⁻³ = (λ₁⁻¹ - n⁻¹)(λ₁⁻² + λ₁⁻¹n⁻¹ + n⁻²)` for `λ₁, n > 0`. -/
theorem zetaExcess_three_factor {lam1 n : ℝ} (h1 : 0 < lam1) (hn : 0 < n) :
    zetaExcess lam1 n 3
      = zetaExcess lam1 n 1 * (lam1⁻¹ ^ 2 + lam1⁻¹ * n⁻¹ + n⁻¹ ^ 2) := by
  rw [zetaExcess_one h1 hn]
  unfold zetaExcess
  rw [show (-(3 : ℝ)) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, Real.rpow_intCast]
  field_simp
  ring

/-- **Conditional** (`n/2 ≤ λ₁ ≤ n` are hypotheses):
`(3/n²) δ(1) ≤ δ(3) ≤ (7/n²) δ(1)`. Algebra; proves nothing about Yau. -/
theorem zetaExcess_three_one_window {lam1 n : ℝ} (hn : 0 < n) (h_half : n / 2 ≤ lam1)
    (hle : lam1 ≤ n) :
    3 / n ^ 2 * zetaExcess lam1 n 1 ≤ zetaExcess lam1 n 3
      ∧ zetaExcess lam1 n 3 ≤ 7 / n ^ 2 * zetaExcess lam1 n 1 := by
  have h1 : 0 < lam1 := by linarith
  have hd : 0 ≤ zetaExcess lam1 n 1 := by
    rw [zetaExcess_one h1 hn]; exact div_nonneg (by linarith) (by positivity)
  rw [zetaExcess_three_factor h1 hn]
  have hni : 0 < n⁻¹ := inv_pos.mpr hn
  have ha : n⁻¹ ≤ lam1⁻¹ := inv_anti₀ h1 hle
  have hb : lam1⁻¹ ≤ 2 * n⁻¹ := by
    rw [inv_le_comm₀ h1 (by positivity), mul_inv, inv_inv]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)] at h_half
    field_simp; linarith
  have hsq : 3 / n ^ 2 = 3 * n⁻¹ ^ 2 := by field_simp
  have hsq7 : 7 / n ^ 2 = 7 * n⁻¹ ^ 2 := by field_simp
  have hlo : 3 / n ^ 2 ≤ lam1⁻¹ ^ 2 + lam1⁻¹ * n⁻¹ + n⁻¹ ^ 2 := by
    rw [hsq]; nlinarith
  have hhi : lam1⁻¹ ^ 2 + lam1⁻¹ * n⁻¹ + n⁻¹ ^ 2 ≤ 7 / n ^ 2 := by
    rw [hsq7]; nlinarith
  constructor
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_left hlo hd
  · rw [mul_comm (7 / n ^ 2)]; exact mul_le_mul_of_nonneg_left hhi hd

/-! ### Iteration 36: `s = 3` excess sandwiched by the `s = 2` excess on the half-window -/

/-- **Conditional** (`n/2 ≤ λ₁ ≤ n` are hypotheses):
`(3/(2n)) δ(2) ≤ δ(3) ≤ (7/(3n)) δ(2)`. Uses the exact factorizations through `δ(1)`;
the slacks are `δ(1)(2a+b)(a-b)` and `δ(1)(3a+2b)(2b-a)/3` with `a = λ₁⁻¹`, `b = n⁻¹`.
Algebra; proves nothing about Yau. -/
theorem zetaExcess_three_two_window {lam1 n : ℝ} (hn : 0 < n) (h_half : n / 2 ≤ lam1)
    (hle : lam1 ≤ n) :
    3 / (2 * n) * zetaExcess lam1 n 2 ≤ zetaExcess lam1 n 3
      ∧ zetaExcess lam1 n 3 ≤ 7 / (3 * n) * zetaExcess lam1 n 2 := by
  have h1 : 0 < lam1 := by linarith
  have hd : 0 ≤ zetaExcess lam1 n 1 := by
    rw [zetaExcess_one h1 hn]; exact div_nonneg (by linarith) (by positivity)
  rw [zetaExcess_three_factor h1 hn, zetaExcess_two_factor h1 hn]
  have hni : 0 < n⁻¹ := inv_pos.mpr hn
  have ha : n⁻¹ ≤ lam1⁻¹ := inv_anti₀ h1 hle
  have hb : lam1⁻¹ ≤ 2 * n⁻¹ := by
    rw [inv_le_comm₀ h1 (by positivity), mul_inv, inv_inv]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)] at h_half
    field_simp; linarith
  have e3 : 3 / (2 * n) = 3 / 2 * n⁻¹ := by field_simp
  have e7 : 7 / (3 * n) = 7 / 3 * n⁻¹ := by field_simp
  rw [e3, e7]
  have hlo := mul_nonneg hd (mul_nonneg (by linarith : 0 ≤ 2 * lam1⁻¹ + n⁻¹)
    (by linarith : 0 ≤ lam1⁻¹ - n⁻¹))
  have hhi := mul_nonneg hd (mul_nonneg (by linarith : 0 ≤ 3 * lam1⁻¹ + 2 * n⁻¹)
    (by linarith : 0 ≤ 2 * n⁻¹ - lam1⁻¹))
  constructor <;> nlinarith [hlo, hhi]

/-! ### Iteration 37: `s = 4` excess factors through `s = 2`; half-window sandwich -/

/-- Exact identity: `λ₁⁻⁴ - n⁻⁴ = (λ₁⁻² - n⁻²)(λ₁⁻² + n⁻²)` for `λ₁, n > 0`. -/
theorem zetaExcess_four_factor {lam1 n : ℝ} (h1 : 0 < lam1) (hn : 0 < n) :
    zetaExcess lam1 n 4 = zetaExcess lam1 n 2 * (lam1⁻¹ ^ 2 + n⁻¹ ^ 2) := by
  have h1' := h1.ne'
  have hn' := hn.ne'
  unfold zetaExcess
  rw [show (-(4 : ℝ)) = ((-4 : ℤ) : ℝ) by norm_num,
    show (-(2 : ℝ)) = ((-2 : ℤ) : ℝ) by norm_num,
    Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast]
  field_simp
  ring

/-- **Conditional** (`n/2 ≤ λ₁ ≤ n` are hypotheses):
`(2/n²) δ(2) ≤ δ(4) ≤ (5/n²) δ(2)`; upper bound tight at `λ₁ = n/2`, lower as `λ₁ → n`.
Algebra; proves nothing about Yau. -/
theorem zetaExcess_four_two_window {lam1 n : ℝ} (hn : 0 < n) (h_half : n / 2 ≤ lam1)
    (hle : lam1 ≤ n) :
    2 / n ^ 2 * zetaExcess lam1 n 2 ≤ zetaExcess lam1 n 4
      ∧ zetaExcess lam1 n 4 ≤ 5 / n ^ 2 * zetaExcess lam1 n 2 := by
  have h1 : 0 < lam1 := by linarith
  have hd : 0 ≤ zetaExcess lam1 n 2 := by
    rw [zetaExcess_two_factor h1 hn, zetaExcess_one h1 hn]
    exact mul_nonneg (div_nonneg (by linarith) (by positivity)) (by positivity)
  rw [zetaExcess_four_factor h1 hn]
  have hni : 0 < n⁻¹ := inv_pos.mpr hn
  have ha : n⁻¹ ≤ lam1⁻¹ := inv_anti₀ h1 hle
  have hb : lam1⁻¹ ≤ 2 * n⁻¹ := by
    rw [inv_le_comm₀ h1 (by positivity), mul_inv, inv_inv]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)] at h_half
    field_simp; linarith
  have e2 : 2 / n ^ 2 = 2 * n⁻¹ ^ 2 := by field_simp
  have e5 : 5 / n ^ 2 = 5 * n⁻¹ ^ 2 := by field_simp
  rw [e2, e5]
  have hlo := mul_nonneg hd (mul_nonneg (by linarith : 0 ≤ lam1⁻¹ + n⁻¹)
    (by linarith : 0 ≤ lam1⁻¹ - n⁻¹))
  have hhi := mul_nonneg hd (mul_nonneg (by linarith : 0 ≤ 2 * n⁻¹ + lam1⁻¹)
    (by linarith : 0 ≤ 2 * n⁻¹ - lam1⁻¹))
  constructor <;> nlinarith [hlo, hhi]

/-! ### Iteration 38: `s = 4` excess comparable to `s = 3` excess on the half-window -/

/-- **Conditional** (`n/2 ≤ λ₁ ≤ n` are hypotheses):
`(4/(3n)) δ(3) ≤ δ(4) ≤ (15/(7n)) δ(3)`; upper tight at `λ₁ = n/2`, lower as `λ₁ → n`.
With `a = λ₁⁻¹, b = n⁻¹` the slacks are `(a-b)²(3a²+2ab+b²)/3` and
`(a-b)(2b-a)(7a²+6ab+4b²)/7`. Algebra; proves nothing about Yau. -/
theorem zetaExcess_four_three_window {lam1 n : ℝ} (hn : 0 < n) (h_half : n / 2 ≤ lam1)
    (hle : lam1 ≤ n) :
    4 / (3 * n) * zetaExcess lam1 n 3 ≤ zetaExcess lam1 n 4
      ∧ zetaExcess lam1 n 4 ≤ 15 / (7 * n) * zetaExcess lam1 n 3 := by
  have h1 : 0 < lam1 := by linarith
  have e1 : zetaExcess lam1 n 1 = lam1⁻¹ - n⁻¹ := by
    unfold zetaExcess
    rw [Real.rpow_neg_one, Real.rpow_neg_one]
  rw [zetaExcess_four_factor h1 hn, zetaExcess_two_factor h1 hn,
    zetaExcess_three_factor h1 hn, e1]
  have hni : 0 < n⁻¹ := inv_pos.mpr hn
  have ha : n⁻¹ ≤ lam1⁻¹ := inv_anti₀ h1 hle
  have hb : lam1⁻¹ ≤ 2 * n⁻¹ := by
    rw [inv_le_comm₀ h1 (by positivity), mul_inv, inv_inv]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)] at h_half
    field_simp; linarith
  have e3 : 4 / (3 * n) = 4 / 3 * n⁻¹ := by field_simp
  have e7 : 15 / (7 * n) = 15 / 7 * n⁻¹ := by field_simp
  rw [e3, e7]
  set a := lam1⁻¹
  set b := n⁻¹
  have hlo : 0 ≤ (a - b) ^ 2 * (3 * a ^ 2 + 2 * a * b + b ^ 2) := by positivity
  have hhi : 0 ≤ (a - b) * (2 * b - a) * (7 * a ^ 2 + 6 * a * b + 4 * b ^ 2) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  constructor <;> nlinarith [hlo, hhi]

/-! ### Iteration 39: `s = 4` excess comparable to `s = 1` excess on the half-window -/

/-- **Conditional** (`n/2 ≤ λ₁ ≤ n` are hypotheses):
`(4/n³) δ(1) ≤ δ(4) ≤ (15/n³) δ(1)`; upper tight at `λ₁ = n/2`, lower as `λ₁ → n`.
With `a = λ₁⁻¹, b = n⁻¹` the slacks are `(a-b)²(a²+2ab+3b²)` and
`(a-b)(2b-a)(a²+3ab+7b²)`. Algebra; proves nothing about Yau. -/
theorem zetaExcess_four_one_window {lam1 n : ℝ} (hn : 0 < n) (h_half : n / 2 ≤ lam1)
    (hle : lam1 ≤ n) :
    4 / n ^ 3 * zetaExcess lam1 n 1 ≤ zetaExcess lam1 n 4
      ∧ zetaExcess lam1 n 4 ≤ 15 / n ^ 3 * zetaExcess lam1 n 1 := by
  have h1 : 0 < lam1 := by linarith
  have e1 : zetaExcess lam1 n 1 = lam1⁻¹ - n⁻¹ := by
    unfold zetaExcess
    rw [Real.rpow_neg_one, Real.rpow_neg_one]
  rw [zetaExcess_four_factor h1 hn, zetaExcess_two_factor h1 hn, e1]
  have hni : 0 < n⁻¹ := inv_pos.mpr hn
  have ha : n⁻¹ ≤ lam1⁻¹ := inv_anti₀ h1 hle
  have hb : lam1⁻¹ ≤ 2 * n⁻¹ := by
    rw [inv_le_comm₀ h1 (by positivity), mul_inv, inv_inv]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)] at h_half
    field_simp; linarith
  have e4 : 4 / n ^ 3 = 4 * n⁻¹ ^ 3 := by field_simp
  have e15 : 15 / n ^ 3 = 15 * n⁻¹ ^ 3 := by field_simp
  rw [e4, e15]
  set a := lam1⁻¹
  set b := n⁻¹
  have hlo : 0 ≤ (a - b) ^ 2 * (a ^ 2 + 2 * a * b + 3 * b ^ 2) := by positivity
  have hhi : 0 ≤ (a - b) * (2 * b - a) * (a ^ 2 + 3 * a * b + 7 * b ^ 2) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  constructor <;> nlinarith [hlo, hhi]

/-! ### Iteration 40: `s = 5` excess comparable to `s = 4` excess on the half-window -/

/-- Exact factorisation `δ(5) = (λ₁⁻¹ - n⁻¹)(a⁴+a³b+a²b²+ab³+b⁴)`, `a = λ₁⁻¹, b = n⁻¹`. -/
theorem zetaExcess_five_factor {lam1 n : ℝ} (h1 : 0 < lam1) (hn : 0 < n) :
    zetaExcess lam1 n 5 = (lam1⁻¹ - n⁻¹) * (lam1⁻¹ ^ 4 + lam1⁻¹ ^ 3 * n⁻¹
      + lam1⁻¹ ^ 2 * n⁻¹ ^ 2 + lam1⁻¹ * n⁻¹ ^ 3 + n⁻¹ ^ 4) := by
  have h1' := h1.ne'
  have hn' := hn.ne'
  unfold zetaExcess
  rw [show (-(5 : ℝ)) = ((-5 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, Real.rpow_intCast]
  field_simp
  ring

/-- **Conditional** (`n/2 ≤ λ₁ ≤ n` are hypotheses):
`(5/(4n)) δ(4) ≤ δ(5) ≤ (31/(15n)) δ(4)`; upper tight at `λ₁ = n/2`, lower as `λ₁ → n`.
With `a = λ₁⁻¹, b = n⁻¹` the slacks are `(a-b)²(4a³+3a²b+2ab²+b³)/4` and
`(a-b)(2b-a)(15a³+14a²b+12ab²+8b³)/15`. Algebra; proves nothing about Yau. -/
theorem zetaExcess_five_four_window {lam1 n : ℝ} (hn : 0 < n) (h_half : n / 2 ≤ lam1)
    (hle : lam1 ≤ n) :
    5 / (4 * n) * zetaExcess lam1 n 4 ≤ zetaExcess lam1 n 5
      ∧ zetaExcess lam1 n 5 ≤ 31 / (15 * n) * zetaExcess lam1 n 4 := by
  have h1 : 0 < lam1 := by linarith
  have e1 : zetaExcess lam1 n 1 = lam1⁻¹ - n⁻¹ := by
    unfold zetaExcess
    rw [Real.rpow_neg_one, Real.rpow_neg_one]
  rw [zetaExcess_five_factor h1 hn, zetaExcess_four_factor h1 hn,
    zetaExcess_two_factor h1 hn, e1]
  have hni : 0 < n⁻¹ := inv_pos.mpr hn
  have ha : n⁻¹ ≤ lam1⁻¹ := inv_anti₀ h1 hle
  have hb : lam1⁻¹ ≤ 2 * n⁻¹ := by
    rw [inv_le_comm₀ h1 (by positivity), mul_inv, inv_inv]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)] at h_half
    field_simp; linarith
  have e4 : 5 / (4 * n) = 5 / 4 * n⁻¹ := by field_simp
  have e15 : 31 / (15 * n) = 31 / 15 * n⁻¹ := by field_simp
  rw [e4, e15]
  set a := lam1⁻¹
  set b := n⁻¹
  have hlo : 0 ≤ (a - b) ^ 2 * (4 * a ^ 3 + 3 * a ^ 2 * b + 2 * a * b ^ 2 + b ^ 3) := by
    have : 0 ≤ a := by linarith
    positivity
  have hhi : 0 ≤ (a - b) * (2 * b - a) * (15 * a ^ 3 + 14 * a ^ 2 * b + 12 * a * b ^ 2
      + 8 * b ^ 3) := by
    have : 0 ≤ a := by linarith
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  constructor <;> nlinarith [hlo, hhi]

/-! ### Iteration 41: `s = 5` excess comparable to `s = 1` excess on the half-window -/

/-- **Conditional** (`n/2 ≤ λ₁ ≤ n` are hypotheses):
`(5/n⁴) δ(1) ≤ δ(5) ≤ (31/n⁴) δ(1)`; upper tight at `λ₁ = n/2`, lower as `λ₁ → n`.
With `a = λ₁⁻¹, b = n⁻¹`, `δ(5) = (a-b)(a⁴+a³b+a²b²+ab³+b⁴)` and the second factor lies in
`[5b⁴, 31b⁴]` for `b ≤ a ≤ 2b`. Algebra; proves nothing about Yau. -/
theorem zetaExcess_five_one_window {lam1 n : ℝ} (hn : 0 < n) (h_half : n / 2 ≤ lam1)
    (hle : lam1 ≤ n) :
    5 / n ^ 4 * zetaExcess lam1 n 1 ≤ zetaExcess lam1 n 5
      ∧ zetaExcess lam1 n 5 ≤ 31 / n ^ 4 * zetaExcess lam1 n 1 := by
  have h1 : 0 < lam1 := by linarith
  have e1 : zetaExcess lam1 n 1 = lam1⁻¹ - n⁻¹ := by
    unfold zetaExcess
    rw [Real.rpow_neg_one, Real.rpow_neg_one]
  rw [zetaExcess_five_factor h1 hn, e1]
  have hni : 0 < n⁻¹ := inv_pos.mpr hn
  have ha : n⁻¹ ≤ lam1⁻¹ := inv_anti₀ h1 hle
  have hb : lam1⁻¹ ≤ 2 * n⁻¹ := by
    rw [inv_le_comm₀ h1 (by positivity), mul_inv, inv_inv]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)] at h_half
    field_simp; linarith
  have e5 : 5 / n ^ 4 = 5 * n⁻¹ ^ 4 := by field_simp
  have e31 : 31 / n ^ 4 = 31 * n⁻¹ ^ 4 := by field_simp
  rw [e5, e31]
  set a := lam1⁻¹
  set b := n⁻¹
  have hd : 0 ≤ a - b := by linarith
  have hlo : 0 ≤ a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 - 4 * b ^ 4 := by
    have h2 : b ^ 2 ≤ a ^ 2 := by nlinarith
    have h3 : b ^ 3 ≤ a ^ 3 := by nlinarith
    have h4 : b ^ 4 ≤ a ^ 4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 (le_of_lt (pow_pos hni 2)),
      mul_le_mul_of_nonneg_left h3 hni.le, mul_le_mul_of_nonneg_left ha
        (le_of_lt (pow_pos hni 3))]
  have hhi : 0 ≤ 30 * b ^ 4 - (a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3) := by
    have ha0 : 0 ≤ a := by linarith
    have h2 : a ^ 2 ≤ 4 * b ^ 2 := by nlinarith
    have h3 : a ^ 3 ≤ 8 * b ^ 3 := by nlinarith
    have h4 : a ^ 4 ≤ 16 * b ^ 4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 (le_of_lt (pow_pos hni 2)),
      mul_le_mul_of_nonneg_left h3 hni.le, mul_le_mul_of_nonneg_left hb
        (le_of_lt (pow_pos hni 3))]
  constructor <;> nlinarith [mul_nonneg hd hlo, mul_nonneg hd hhi]

/-! ### Iteration 42: `s = 5` excess comparable to `s = 2` excess on the half-window -/

/-- **Conditional** (`n/2 ≤ λ₁ ≤ n` are hypotheses):
`(5/(2n³)) δ(2) ≤ δ(5) ≤ (31/(3n³)) δ(2)`; upper tight at `λ₁ = n/2`, lower as `λ₁ → n`.
With `a = λ₁⁻¹, b = n⁻¹` the slacks are `(a-b)²(2a³+4a²b+6ab²+3b³)/2` and
`(a-b)(2b-a)(3a³+9a²b+21ab²+14b³)/3`. Algebra; proves nothing about Yau. -/
theorem zetaExcess_five_two_window {lam1 n : ℝ} (hn : 0 < n) (h_half : n / 2 ≤ lam1)
    (hle : lam1 ≤ n) :
    5 / (2 * n ^ 3) * zetaExcess lam1 n 2 ≤ zetaExcess lam1 n 5
      ∧ zetaExcess lam1 n 5 ≤ 31 / (3 * n ^ 3) * zetaExcess lam1 n 2 := by
  have h1 : 0 < lam1 := by linarith
  have e1 : zetaExcess lam1 n 1 = lam1⁻¹ - n⁻¹ := by
    unfold zetaExcess
    rw [Real.rpow_neg_one, Real.rpow_neg_one]
  rw [zetaExcess_five_factor h1 hn, zetaExcess_two_factor h1 hn, e1]
  have hni : 0 < n⁻¹ := inv_pos.mpr hn
  have ha : n⁻¹ ≤ lam1⁻¹ := inv_anti₀ h1 hle
  have hb : lam1⁻¹ ≤ 2 * n⁻¹ := by
    rw [inv_le_comm₀ h1 (by positivity), mul_inv, inv_inv]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)] at h_half
    field_simp; linarith
  have e2 : 5 / (2 * n ^ 3) = 5 / 2 * n⁻¹ ^ 3 := by field_simp
  have e3 : 31 / (3 * n ^ 3) = 31 / 3 * n⁻¹ ^ 3 := by field_simp
  rw [e2, e3]
  set a := lam1⁻¹
  set b := n⁻¹
  have hlo : 0 ≤ (a - b) ^ 2 * (2 * a ^ 3 + 4 * a ^ 2 * b + 6 * a * b ^ 2 + 3 * b ^ 3) := by
    have : 0 ≤ a := by linarith
    positivity
  have hhi : 0 ≤ (a - b) * (2 * b - a) * (3 * a ^ 3 + 9 * a ^ 2 * b + 21 * a * b ^ 2
      + 14 * b ^ 3) := by
    have : 0 ≤ a := by linarith
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  constructor <;> nlinarith [hlo, hhi]

/-! ### Iteration 43: `s = 5` excess comparable to `s = 3` excess on the half-window -/

/-- **Conditional** (`n/2 ≤ λ₁ ≤ n` are hypotheses):
`(5/(3n²)) δ(3) ≤ δ(5) ≤ (31/(7n²)) δ(3)`; upper tight at `λ₁ = n/2`, lower as `λ₁ → n`.
With `a = λ₁⁻¹, b = n⁻¹` the slacks are `(a-b)²(3a³+6a²b+4ab²+2b³)/3` and
`(a-b)(2b-a)(7a³+21a²b+18ab²+12b³)/7`. Algebra; proves nothing about Yau. -/
theorem zetaExcess_five_three_window {lam1 n : ℝ} (hn : 0 < n) (h_half : n / 2 ≤ lam1)
    (hle : lam1 ≤ n) :
    5 / (3 * n ^ 2) * zetaExcess lam1 n 3 ≤ zetaExcess lam1 n 5
      ∧ zetaExcess lam1 n 5 ≤ 31 / (7 * n ^ 2) * zetaExcess lam1 n 3 := by
  have h1 : 0 < lam1 := by linarith
  have e1 : zetaExcess lam1 n 1 = lam1⁻¹ - n⁻¹ := by
    unfold zetaExcess
    rw [Real.rpow_neg_one, Real.rpow_neg_one]
  rw [zetaExcess_five_factor h1 hn, zetaExcess_three_factor h1 hn, e1]
  have hni : 0 < n⁻¹ := inv_pos.mpr hn
  have ha : n⁻¹ ≤ lam1⁻¹ := inv_anti₀ h1 hle
  have hb : lam1⁻¹ ≤ 2 * n⁻¹ := by
    rw [inv_le_comm₀ h1 (by positivity), mul_inv, inv_inv]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)] at h_half
    field_simp; linarith
  have e2 : 5 / (3 * n ^ 2) = 5 / 3 * n⁻¹ ^ 2 := by field_simp
  have e3 : 31 / (7 * n ^ 2) = 31 / 7 * n⁻¹ ^ 2 := by field_simp
  rw [e2, e3]
  set a := lam1⁻¹
  set b := n⁻¹
  have hlo : 0 ≤ (a - b) ^ 2 * (3 * a ^ 3 + 6 * a ^ 2 * b + 4 * a * b ^ 2 + 2 * b ^ 3) := by
    have : 0 ≤ a := by linarith
    positivity
  have hhi : 0 ≤ (a - b) * (2 * b - a) * (7 * a ^ 3 + 21 * a ^ 2 * b + 18 * a * b ^ 2
      + 12 * b ^ 3) := by
    have : 0 ≤ a := by linarith
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  constructor <;> nlinarith [hlo, hhi]

/-! ### Iteration 44: `s = 6` excess comparable to `s = 5` excess on the half-window -/

/-- Exact factorisation `δ(6) = (λ₁⁻¹ - n⁻¹)(a⁵+a⁴b+a³b²+a²b³+ab⁴+b⁵)`, `a = λ₁⁻¹, b = n⁻¹`. -/
theorem zetaExcess_six_factor {lam1 n : ℝ} (h1 : 0 < lam1) (hn : 0 < n) :
    zetaExcess lam1 n 6 = (lam1⁻¹ - n⁻¹) * (lam1⁻¹ ^ 5 + lam1⁻¹ ^ 4 * n⁻¹
      + lam1⁻¹ ^ 3 * n⁻¹ ^ 2 + lam1⁻¹ ^ 2 * n⁻¹ ^ 3 + lam1⁻¹ * n⁻¹ ^ 4 + n⁻¹ ^ 5) := by
  have h1' := h1.ne'
  have hn' := hn.ne'
  unfold zetaExcess
  rw [show (-(6 : ℝ)) = ((-6 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, Real.rpow_intCast]
  field_simp
  ring

/-- **Conditional** (`n/2 ≤ λ₁ ≤ n` are hypotheses):
`(6/(5n)) δ(5) ≤ δ(6) ≤ (63/(31n)) δ(5)`; upper tight at `λ₁ = n/2`, lower as `λ₁ → n`.
With `a = λ₁⁻¹, b = n⁻¹` the slacks are `(a-b)²(5a⁴+4a³b+3a²b²+2ab³+b⁴)/5` and
`(a-b)(2b-a)(31a⁴+30a³b+28a²b²+24ab³+16b⁴)/31`. Algebra; proves nothing about Yau. -/
theorem zetaExcess_six_five_window {lam1 n : ℝ} (hn : 0 < n) (h_half : n / 2 ≤ lam1)
    (hle : lam1 ≤ n) :
    6 / (5 * n) * zetaExcess lam1 n 5 ≤ zetaExcess lam1 n 6
      ∧ zetaExcess lam1 n 6 ≤ 63 / (31 * n) * zetaExcess lam1 n 5 := by
  have h1 : 0 < lam1 := by linarith
  rw [zetaExcess_six_factor h1 hn, zetaExcess_five_factor h1 hn]
  have hni : 0 < n⁻¹ := inv_pos.mpr hn
  have ha : n⁻¹ ≤ lam1⁻¹ := inv_anti₀ h1 hle
  have hb : lam1⁻¹ ≤ 2 * n⁻¹ := by
    rw [inv_le_comm₀ h1 (by positivity), mul_inv, inv_inv]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)] at h_half
    field_simp; linarith
  have e5 : 6 / (5 * n) = 6 / 5 * n⁻¹ := by field_simp
  have e31 : 63 / (31 * n) = 63 / 31 * n⁻¹ := by field_simp
  rw [e5, e31]
  set a := lam1⁻¹
  set b := n⁻¹
  have hlo : 0 ≤ (a - b) ^ 2 * (5 * a ^ 4 + 4 * a ^ 3 * b + 3 * a ^ 2 * b ^ 2
      + 2 * a * b ^ 3 + b ^ 4) := by
    have : 0 ≤ a := by linarith
    positivity
  have hhi : 0 ≤ (a - b) * (2 * b - a) * (31 * a ^ 4 + 30 * a ^ 3 * b + 28 * a ^ 2 * b ^ 2
      + 24 * a * b ^ 3 + 16 * b ^ 4) := by
    have : 0 ≤ a := by linarith
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  constructor <;> nlinarith [hlo, hhi]

/-! ### Iteration 45: `s = 6` excess comparable to `s = 1` excess on the half-window -/

/-- **Conditional** (`n/2 ≤ λ₁ ≤ n` are hypotheses):
`(6/n⁵) δ(1) ≤ δ(6) ≤ (63/n⁵) δ(1)`; upper tight at `λ₁ = n/2`, lower as `λ₁ → n`.
With `a = λ₁⁻¹, b = n⁻¹`, `δ(6) = (a-b)(a⁵+a⁴b+a³b²+a²b³+ab⁴+b⁵)` and the second factor
lies in `[6b⁵, 63b⁵]` for `b ≤ a ≤ 2b`. Algebra; proves nothing about Yau. -/
theorem zetaExcess_six_one_window {lam1 n : ℝ} (hn : 0 < n) (h_half : n / 2 ≤ lam1)
    (hle : lam1 ≤ n) :
    6 / n ^ 5 * zetaExcess lam1 n 1 ≤ zetaExcess lam1 n 6
      ∧ zetaExcess lam1 n 6 ≤ 63 / n ^ 5 * zetaExcess lam1 n 1 := by
  have h1 : 0 < lam1 := by linarith
  have e1 : zetaExcess lam1 n 1 = lam1⁻¹ - n⁻¹ := by
    unfold zetaExcess
    rw [Real.rpow_neg_one, Real.rpow_neg_one]
  rw [zetaExcess_six_factor h1 hn, e1]
  have hni : 0 < n⁻¹ := inv_pos.mpr hn
  have ha : n⁻¹ ≤ lam1⁻¹ := inv_anti₀ h1 hle
  have hb : lam1⁻¹ ≤ 2 * n⁻¹ := by
    rw [inv_le_comm₀ h1 (by positivity), mul_inv, inv_inv]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)] at h_half
    field_simp; linarith
  have e6 : 6 / n ^ 5 = 6 * n⁻¹ ^ 5 := by field_simp
  have e63 : 63 / n ^ 5 = 63 * n⁻¹ ^ 5 := by field_simp
  rw [e6, e63]
  set a := lam1⁻¹
  set b := n⁻¹
  have hd : 0 ≤ a - b := by linarith
  have hb0 : 0 ≤ b := hni.le
  have k1 : b ≤ a := ha
  have k2 : b ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hb0 k1 2
  have k3 : b ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ hb0 k1 3
  have k4 : b ^ 4 ≤ a ^ 4 := pow_le_pow_left₀ hb0 k1 4
  have k5 : b ^ 5 ≤ a ^ 5 := pow_le_pow_left₀ hb0 k1 5
  have ha0 : 0 ≤ a := by linarith
  have u2 : a ^ 2 ≤ (2 * b) ^ 2 := pow_le_pow_left₀ ha0 hb 2
  have u3 : a ^ 3 ≤ (2 * b) ^ 3 := pow_le_pow_left₀ ha0 hb 3
  have u4 : a ^ 4 ≤ (2 * b) ^ 4 := pow_le_pow_left₀ ha0 hb 4
  have u5 : a ^ 5 ≤ (2 * b) ^ 5 := pow_le_pow_left₀ ha0 hb 5
  have hlo : 0 ≤ a ^ 5 + a ^ 4 * b + a ^ 3 * b ^ 2 + a ^ 2 * b ^ 3 + a * b ^ 4 - 5 * b ^ 5 := by
    nlinarith [mul_le_mul_of_nonneg_left k4 hb0,
      mul_le_mul_of_nonneg_left k3 (pow_nonneg hb0 2),
      mul_le_mul_of_nonneg_left k2 (pow_nonneg hb0 3),
      mul_le_mul_of_nonneg_left k1 (pow_nonneg hb0 4)]
  have hhi : 0 ≤ 62 * b ^ 5 - (a ^ 5 + a ^ 4 * b + a ^ 3 * b ^ 2 + a ^ 2 * b ^ 3
      + a * b ^ 4) := by
    nlinarith [mul_le_mul_of_nonneg_left u4 hb0,
      mul_le_mul_of_nonneg_left u3 (pow_nonneg hb0 2),
      mul_le_mul_of_nonneg_left u2 (pow_nonneg hb0 3),
      mul_le_mul_of_nonneg_left hb (pow_nonneg hb0 4)]
  constructor <;> nlinarith [mul_nonneg hd hlo, mul_nonneg hd hhi]

/-! ### Iteration 46: `s = 6` excess comparable to `s = 2` excess on the half-window -/

/-- **Conditional** (`n/2 ≤ λ₁ ≤ n` are hypotheses):
`(3/n⁴) δ(2) ≤ δ(6) ≤ (21/n⁴) δ(2)`; upper tight at `λ₁ = n/2`, lower as `λ₁ → n`.
With `a = λ₁⁻¹, b = n⁻¹`, `δ(6) = (a²-b²)(a⁴+a²b²+b⁴)` and the second factor lies in
`[3b⁴, 21b⁴]` for `b ≤ a ≤ 2b`. Algebra; proves nothing about Yau. -/
theorem zetaExcess_six_two_window {lam1 n : ℝ} (hn : 0 < n) (h_half : n / 2 ≤ lam1)
    (hle : lam1 ≤ n) :
    3 / n ^ 4 * zetaExcess lam1 n 2 ≤ zetaExcess lam1 n 6
      ∧ zetaExcess lam1 n 6 ≤ 21 / n ^ 4 * zetaExcess lam1 n 2 := by
  have h1 : 0 < lam1 := by linarith
  have e1 : zetaExcess lam1 n 1 = lam1⁻¹ - n⁻¹ := by
    unfold zetaExcess
    rw [Real.rpow_neg_one, Real.rpow_neg_one]
  rw [zetaExcess_six_factor h1 hn, zetaExcess_two_factor h1 hn, e1]
  have hni : 0 < n⁻¹ := inv_pos.mpr hn
  have ha : n⁻¹ ≤ lam1⁻¹ := inv_anti₀ h1 hle
  have hb : lam1⁻¹ ≤ 2 * n⁻¹ := by
    rw [inv_le_comm₀ h1 (by positivity), mul_inv, inv_inv]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)] at h_half
    field_simp; linarith
  have e3 : 3 / n ^ 4 = 3 * n⁻¹ ^ 4 := by field_simp
  have e21 : 21 / n ^ 4 = 21 * n⁻¹ ^ 4 := by field_simp
  rw [e3, e21]
  set a := lam1⁻¹
  set b := n⁻¹
  have hb0 : 0 ≤ b := hni.le
  have ha0 : 0 ≤ a := by linarith
  have hd : 0 ≤ (a - b) * (a + b) := mul_nonneg (by linarith) (by linarith)
  have k2 : b ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hb0 ha 2
  have k4 : b ^ 4 ≤ a ^ 4 := pow_le_pow_left₀ hb0 ha 4
  have u2 : a ^ 2 ≤ (2 * b) ^ 2 := pow_le_pow_left₀ ha0 hb 2
  have u4 : a ^ 4 ≤ (2 * b) ^ 4 := pow_le_pow_left₀ ha0 hb 4
  have hlo : 0 ≤ a ^ 4 + a ^ 2 * b ^ 2 - 2 * b ^ 4 := by
    nlinarith [mul_le_mul_of_nonneg_left k2 (pow_nonneg hb0 2)]
  have hhi : 0 ≤ 20 * b ^ 4 - (a ^ 4 + a ^ 2 * b ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left u2 (pow_nonneg hb0 2)]
  have fac : (a - b) * (a ^ 5 + a ^ 4 * b + a ^ 3 * b ^ 2 + a ^ 2 * b ^ 3 + a * b ^ 4 + b ^ 5)
      = (a - b) * (a + b) * (a ^ 4 + a ^ 2 * b ^ 2 + b ^ 4) := by ring
  rw [fac]
  constructor <;> nlinarith [mul_nonneg hd hlo, mul_nonneg hd hhi]

/-! ### Iteration 47: `s = 6` excess comparable to `s = 3` excess on the half-window -/

/-- **Conditional** (`n/2 ≤ λ₁ ≤ n` are hypotheses):
`(2/n³) δ(3) ≤ δ(6) ≤ (9/n³) δ(3)`; upper tight at `λ₁ = n/2`, lower as `λ₁ → n`.
With `a = λ₁⁻¹, b = n⁻¹`, `δ(6) = δ(3) (a³ + b³)` and `a³ + b³ ∈ [2b³, 9b³]`.
Algebra; proves nothing about Yau. -/
theorem zetaExcess_six_three_window {lam1 n : ℝ} (hn : 0 < n) (h_half : n / 2 ≤ lam1)
    (hle : lam1 ≤ n) :
    2 / n ^ 3 * zetaExcess lam1 n 3 ≤ zetaExcess lam1 n 6
      ∧ zetaExcess lam1 n 6 ≤ 9 / n ^ 3 * zetaExcess lam1 n 3 := by
  have h1 : 0 < lam1 := by linarith
  have e1 : zetaExcess lam1 n 1 = lam1⁻¹ - n⁻¹ := by
    unfold zetaExcess
    rw [Real.rpow_neg_one, Real.rpow_neg_one]
  rw [zetaExcess_six_factor h1 hn, zetaExcess_three_factor h1 hn, e1]
  have hni : 0 < n⁻¹ := inv_pos.mpr hn
  have ha : n⁻¹ ≤ lam1⁻¹ := inv_anti₀ h1 hle
  have hb : lam1⁻¹ ≤ 2 * n⁻¹ := by
    rw [inv_le_comm₀ h1 (by positivity), mul_inv, inv_inv]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)] at h_half
    field_simp; linarith
  have e2 : 2 / n ^ 3 = 2 * n⁻¹ ^ 3 := by field_simp
  have e9 : 9 / n ^ 3 = 9 * n⁻¹ ^ 3 := by field_simp
  rw [e2, e9]
  set a := lam1⁻¹
  set b := n⁻¹
  have hb0 : 0 ≤ b := hni.le
  have ha0 : 0 ≤ a := by linarith
  have hq : 0 ≤ (a - b) * (a ^ 2 + a * b + b ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have k3 : b ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ hb0 ha 3
  have u3 : a ^ 3 ≤ (2 * b) ^ 3 := pow_le_pow_left₀ ha0 hb 3
  have hlo : 0 ≤ a ^ 3 + b ^ 3 - 2 * b ^ 3 := by linarith
  have hhi : 0 ≤ 9 * b ^ 3 - (a ^ 3 + b ^ 3) := by nlinarith
  have fac : (a - b) * (a ^ 5 + a ^ 4 * b + a ^ 3 * b ^ 2 + a ^ 2 * b ^ 3 + a * b ^ 4 + b ^ 5)
      = (a - b) * (a ^ 2 + a * b + b ^ 2) * (a ^ 3 + b ^ 3) := by ring
  rw [fac]
  constructor <;> nlinarith [mul_nonneg hq hlo, mul_nonneg hq hhi]

/-! ### Iteration 48: `s = 6` excess comparable to `s = 4` excess on the half-window -/

/-- **Conditional** (`n/2 ≤ λ₁ ≤ n` are hypotheses):
`(3/(2n²)) δ(4) ≤ δ(6) ≤ (21/(5n²)) δ(4)`; upper tight at `λ₁ = n/2`, lower as `λ₁ → n`.
With `a = λ₁⁻¹, b = n⁻¹`, `δ(6)/δ(4) = (a⁴+a²b²+b⁴)/(a²+b²) ∈ [3b²/2, 21b²/5]`.
Algebra; proves nothing about Yau. -/
theorem zetaExcess_six_four_window {lam1 n : ℝ} (hn : 0 < n) (h_half : n / 2 ≤ lam1)
    (hle : lam1 ≤ n) :
    3 / (2 * n ^ 2) * zetaExcess lam1 n 4 ≤ zetaExcess lam1 n 6
      ∧ zetaExcess lam1 n 6 ≤ 21 / (5 * n ^ 2) * zetaExcess lam1 n 4 := by
  have h1 : 0 < lam1 := by linarith
  have e1 : zetaExcess lam1 n 1 = lam1⁻¹ - n⁻¹ := by
    unfold zetaExcess
    rw [Real.rpow_neg_one, Real.rpow_neg_one]
  rw [zetaExcess_six_factor h1 hn, zetaExcess_four_factor h1 hn,
    zetaExcess_two_factor h1 hn, e1]
  have hni : 0 < n⁻¹ := inv_pos.mpr hn
  have ha : n⁻¹ ≤ lam1⁻¹ := inv_anti₀ h1 hle
  have hb : lam1⁻¹ ≤ 2 * n⁻¹ := by
    rw [inv_le_comm₀ h1 (by positivity), mul_inv, inv_inv]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)] at h_half
    field_simp; linarith
  have e3 : 3 / (2 * n ^ 2) = 3 / 2 * n⁻¹ ^ 2 := by field_simp
  have e21 : 21 / (5 * n ^ 2) = 21 / 5 * n⁻¹ ^ 2 := by field_simp
  rw [e3, e21]
  set a := lam1⁻¹
  set b := n⁻¹
  have hb0 : 0 ≤ b := hni.le
  have ha0 : 0 ≤ a := by linarith
  have hp : 0 ≤ (a - b) * (a + b) := mul_nonneg (by linarith) (by linarith)
  have hlo : 0 ≤ (a - b) * (a + b) * (2 * a ^ 2 + b ^ 2) := mul_nonneg hp (by positivity)
  have hhi : 0 ≤ (2 * b - a) * (2 * b + a) * (5 * a ^ 2 + 4 * b ^ 2) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  have fac : (a - b) * (a ^ 5 + a ^ 4 * b + a ^ 3 * b ^ 2 + a ^ 2 * b ^ 3 + a * b ^ 4 + b ^ 5)
      = (a - b) * (a + b) * (a ^ 4 + a ^ 2 * b ^ 2 + b ^ 4) := by ring
  rw [fac]
  constructor <;> nlinarith [mul_nonneg hp hlo, mul_nonneg hp hhi]

/-! ### Iteration 49: `s = 7` factorization and `δ(7)` vs `δ(6)` on the half-window -/

/-- Exact algebra: `δ(7) = (λ₁⁻¹ - n⁻¹) · Σ_{j=0}^{6} λ₁^{-(6-j)} n^{-j}`. -/
theorem zetaExcess_seven_factor {lam1 n : ℝ} (h1 : 0 < lam1) (hn : 0 < n) :
    zetaExcess lam1 n 7 = (lam1⁻¹ - n⁻¹) * (lam1⁻¹ ^ 6 + lam1⁻¹ ^ 5 * n⁻¹
      + lam1⁻¹ ^ 4 * n⁻¹ ^ 2 + lam1⁻¹ ^ 3 * n⁻¹ ^ 3 + lam1⁻¹ ^ 2 * n⁻¹ ^ 4
      + lam1⁻¹ * n⁻¹ ^ 5 + n⁻¹ ^ 6) := by
  have h1' := h1.ne'
  have hn' := hn.ne'
  unfold zetaExcess
  rw [show (-(7 : ℝ)) = ((-7 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, Real.rpow_intCast]
  field_simp
  ring

/-- **Conditional** (`n/2 ≤ λ₁ ≤ n` are hypotheses):
`(7/(6n)) δ(6) ≤ δ(7) ≤ (127/(63n)) δ(6)`; upper tight at `λ₁ = n/2`, lower as `λ₁ → n`.
With `a = λ₁⁻¹, b = n⁻¹`: `6P₇ - 7bP₆ = (a-b)(6a⁵+5a⁴b+4a³b²+3a²b³+2ab⁴+b⁵)` and
`127bP₆ - 63P₇ = (2b-a)(63a⁵+62a⁴b+60a³b²+56a²b³+48ab⁴+32b⁵)`.
Algebra; proves nothing about Yau. -/
theorem zetaExcess_seven_six_window {lam1 n : ℝ} (hn : 0 < n) (h_half : n / 2 ≤ lam1)
    (hle : lam1 ≤ n) :
    7 / (6 * n) * zetaExcess lam1 n 6 ≤ zetaExcess lam1 n 7
      ∧ zetaExcess lam1 n 7 ≤ 127 / (63 * n) * zetaExcess lam1 n 6 := by
  have h1 : 0 < lam1 := by linarith
  rw [zetaExcess_seven_factor h1 hn, zetaExcess_six_factor h1 hn]
  have hni : 0 < n⁻¹ := inv_pos.mpr hn
  have ha : n⁻¹ ≤ lam1⁻¹ := inv_anti₀ h1 hle
  have hb : lam1⁻¹ ≤ 2 * n⁻¹ := by
    rw [inv_le_comm₀ h1 (by positivity), mul_inv, inv_inv]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)] at h_half
    field_simp; linarith
  have e7 : 7 / (6 * n) = 7 / 6 * n⁻¹ := by field_simp
  have e127 : 127 / (63 * n) = 127 / 63 * n⁻¹ := by field_simp
  rw [e7, e127]
  set a := lam1⁻¹
  set b := n⁻¹
  have hb0 : 0 ≤ b := hni.le
  have ha0 : 0 ≤ a := by linarith
  have hab : 0 ≤ a - b := by linarith
  have hlo : 0 ≤ (a - b) * ((a - b) * (6 * a ^ 5 + 5 * a ^ 4 * b + 4 * a ^ 3 * b ^ 2
      + 3 * a ^ 2 * b ^ 3 + 2 * a * b ^ 4 + b ^ 5)) :=
    mul_nonneg hab (mul_nonneg hab (by positivity))
  have hhi : 0 ≤ (a - b) * ((2 * b - a) * (63 * a ^ 5 + 62 * a ^ 4 * b + 60 * a ^ 3 * b ^ 2
      + 56 * a ^ 2 * b ^ 3 + 48 * a * b ^ 4 + 32 * b ^ 5)) :=
    mul_nonneg hab (mul_nonneg (by linarith) (by positivity))
  constructor <;> nlinarith [hlo, hhi]

/-! ### Iteration 50: `s = 8` factorization and `δ(8)` vs `δ(7)` on the half-window -/

/-- Exact algebra: `δ(8) = (λ₁⁻¹ - n⁻¹) · Σ_{j=0}^{7} λ₁^{-(7-j)} n^{-j}`. -/
theorem zetaExcess_eight_factor {lam1 n : ℝ} (h1 : 0 < lam1) (hn : 0 < n) :
    zetaExcess lam1 n 8 = (lam1⁻¹ - n⁻¹) * (lam1⁻¹ ^ 7 + lam1⁻¹ ^ 6 * n⁻¹
      + lam1⁻¹ ^ 5 * n⁻¹ ^ 2 + lam1⁻¹ ^ 4 * n⁻¹ ^ 3 + lam1⁻¹ ^ 3 * n⁻¹ ^ 4
      + lam1⁻¹ ^ 2 * n⁻¹ ^ 5 + lam1⁻¹ * n⁻¹ ^ 6 + n⁻¹ ^ 7) := by
  have h1' := h1.ne'
  have hn' := hn.ne'
  unfold zetaExcess
  rw [show (-(8 : ℝ)) = ((-8 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, Real.rpow_intCast]
  field_simp
  ring

/-- **Conditional** (`n/2 ≤ λ₁ ≤ n` are hypotheses):
`(8/(7n)) δ(7) ≤ δ(8) ≤ (255/(127n)) δ(7)`; upper tight at `λ₁ = n/2`, lower as `λ₁ → n`.
With `a = λ₁⁻¹, b = n⁻¹`: `7P₈ - 8bP₇ = (a-b)(7a⁶+6a⁵b+5a⁴b²+4a³b³+3a²b⁴+2ab⁵+b⁶)` and
`255bP₇ - 127P₈ = (2b-a)(127a⁶+126a⁵b+124a⁴b²+120a³b³+112a²b⁴+96ab⁵+64b⁶)`.
Algebra; proves nothing about Yau. -/
theorem zetaExcess_eight_seven_window {lam1 n : ℝ} (hn : 0 < n) (h_half : n / 2 ≤ lam1)
    (hle : lam1 ≤ n) :
    8 / (7 * n) * zetaExcess lam1 n 7 ≤ zetaExcess lam1 n 8
      ∧ zetaExcess lam1 n 8 ≤ 255 / (127 * n) * zetaExcess lam1 n 7 := by
  have h1 : 0 < lam1 := by linarith
  rw [zetaExcess_eight_factor h1 hn, zetaExcess_seven_factor h1 hn]
  have hni : 0 < n⁻¹ := inv_pos.mpr hn
  have ha : n⁻¹ ≤ lam1⁻¹ := inv_anti₀ h1 hle
  have hb : lam1⁻¹ ≤ 2 * n⁻¹ := by
    rw [inv_le_comm₀ h1 (by positivity), mul_inv, inv_inv]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)] at h_half
    field_simp; linarith
  have e8 : 8 / (7 * n) = 8 / 7 * n⁻¹ := by field_simp
  have e255 : 255 / (127 * n) = 255 / 127 * n⁻¹ := by field_simp
  rw [e8, e255]
  set a := lam1⁻¹
  set b := n⁻¹
  have hb0 : 0 ≤ b := hni.le
  have ha0 : 0 ≤ a := by linarith
  have hab : 0 ≤ a - b := by linarith
  have hlo : 0 ≤ (a - b) * ((a - b) * (7 * a ^ 6 + 6 * a ^ 5 * b + 5 * a ^ 4 * b ^ 2
      + 4 * a ^ 3 * b ^ 3 + 3 * a ^ 2 * b ^ 4 + 2 * a * b ^ 5 + b ^ 6)) :=
    mul_nonneg hab (mul_nonneg hab (by positivity))
  have hhi : 0 ≤ (a - b) * ((2 * b - a) * (127 * a ^ 6 + 126 * a ^ 5 * b
      + 124 * a ^ 4 * b ^ 2 + 120 * a ^ 3 * b ^ 3 + 112 * a ^ 2 * b ^ 4 + 96 * a * b ^ 5
      + 64 * b ^ 6)) :=
    mul_nonneg hab (mul_nonneg (by linarith) (by positivity))
  constructor <;> nlinarith [hlo, hhi]


/-! ### Iteration 51: `s = 9` factorization and `δ(9)` vs `δ(8)` on the half-window -/

/-- Exact algebra: `δ(9) = (λ₁⁻¹ - n⁻¹) · Σ_{j=0}^{8} λ₁^{-(8-j)} n^{-j}`. -/
theorem zetaExcess_nine_factor {lam1 n : ℝ} (h1 : 0 < lam1) (hn : 0 < n) :
    zetaExcess lam1 n 9 = (lam1⁻¹ - n⁻¹) * (lam1⁻¹ ^ 8 + lam1⁻¹ ^ 7 * n⁻¹
      + lam1⁻¹ ^ 6 * n⁻¹ ^ 2 + lam1⁻¹ ^ 5 * n⁻¹ ^ 3 + lam1⁻¹ ^ 4 * n⁻¹ ^ 4
      + lam1⁻¹ ^ 3 * n⁻¹ ^ 5 + lam1⁻¹ ^ 2 * n⁻¹ ^ 6 + lam1⁻¹ * n⁻¹ ^ 7 + n⁻¹ ^ 8) := by
  have h1' := h1.ne'
  have hn' := hn.ne'
  unfold zetaExcess
  rw [show (-(9 : ℝ)) = ((-9 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, Real.rpow_intCast]
  field_simp
  ring

/-- **Conditional** (`n/2 ≤ λ₁ ≤ n` are hypotheses):
`(9/(8n)) δ(8) ≤ δ(9) ≤ (511/(255n)) δ(8)`; upper tight at `λ₁ = n/2`, lower as `λ₁ → n`.
With `a = λ₁⁻¹, b = n⁻¹`: `8P₉ - 9bP₈ = (a-b) Σ_{j<8} (8-j) a^{7-j} b^j` and
`511bP₈ - 255P₉ = (2b-a)(255a⁷+254a⁶b+252a⁵b²+248a⁴b³+240a³b⁴+224a²b⁵+192ab⁶+128b⁷)`.
Algebra; proves nothing about Yau. -/
theorem zetaExcess_nine_eight_window {lam1 n : ℝ} (hn : 0 < n) (h_half : n / 2 ≤ lam1)
    (hle : lam1 ≤ n) :
    9 / (8 * n) * zetaExcess lam1 n 8 ≤ zetaExcess lam1 n 9
      ∧ zetaExcess lam1 n 9 ≤ 511 / (255 * n) * zetaExcess lam1 n 8 := by
  have h1 : 0 < lam1 := by linarith
  rw [zetaExcess_nine_factor h1 hn, zetaExcess_eight_factor h1 hn]
  have hni : 0 < n⁻¹ := inv_pos.mpr hn
  have ha : n⁻¹ ≤ lam1⁻¹ := inv_anti₀ h1 hle
  have hb : lam1⁻¹ ≤ 2 * n⁻¹ := by
    rw [inv_le_comm₀ h1 (by positivity), mul_inv, inv_inv]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)] at h_half
    field_simp; linarith
  have e9 : 9 / (8 * n) = 9 / 8 * n⁻¹ := by field_simp
  have e511 : 511 / (255 * n) = 511 / 255 * n⁻¹ := by field_simp
  rw [e9, e511]
  set a := lam1⁻¹
  set b := n⁻¹
  have hb0 : 0 ≤ b := hni.le
  have ha0 : 0 ≤ a := by linarith
  have hab : 0 ≤ a - b := by linarith
  have hlo : 0 ≤ (a - b) * ((a - b) * (8 * a ^ 7 + 7 * a ^ 6 * b + 6 * a ^ 5 * b ^ 2
      + 5 * a ^ 4 * b ^ 3 + 4 * a ^ 3 * b ^ 4 + 3 * a ^ 2 * b ^ 5 + 2 * a * b ^ 6
      + b ^ 7)) :=
    mul_nonneg hab (mul_nonneg hab (by positivity))
  have hhi : 0 ≤ (a - b) * ((2 * b - a) * (255 * a ^ 7 + 254 * a ^ 6 * b
      + 252 * a ^ 5 * b ^ 2 + 248 * a ^ 4 * b ^ 3 + 240 * a ^ 3 * b ^ 4
      + 224 * a ^ 2 * b ^ 5 + 192 * a * b ^ 6 + 128 * b ^ 7)) :=
    mul_nonneg hab (mul_nonneg (by linarith) (by positivity))
  constructor <;> nlinarith [hlo, hhi]

/-! ### Iteration 52: `s = 10` factorization and `δ(10)` vs `δ(9)` on the half-window -/

/-- Exact algebra: `δ(10) = (λ₁⁻¹ - n⁻¹) · Σ_{j=0}^{9} λ₁^{-(9-j)} n^{-j}`. -/
theorem zetaExcess_ten_factor {lam1 n : ℝ} (h1 : 0 < lam1) (hn : 0 < n) :
    zetaExcess lam1 n 10 = (lam1⁻¹ - n⁻¹) * (lam1⁻¹ ^ 9 + lam1⁻¹ ^ 8 * n⁻¹
      + lam1⁻¹ ^ 7 * n⁻¹ ^ 2 + lam1⁻¹ ^ 6 * n⁻¹ ^ 3 + lam1⁻¹ ^ 5 * n⁻¹ ^ 4
      + lam1⁻¹ ^ 4 * n⁻¹ ^ 5 + lam1⁻¹ ^ 3 * n⁻¹ ^ 6 + lam1⁻¹ ^ 2 * n⁻¹ ^ 7
      + lam1⁻¹ * n⁻¹ ^ 8 + n⁻¹ ^ 9) := by
  have h1' := h1.ne'
  have hn' := hn.ne'
  unfold zetaExcess
  rw [show (-(10 : ℝ)) = ((-10 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, Real.rpow_intCast]
  field_simp
  ring

/-- **Conditional** (`n/2 ≤ λ₁ ≤ n` are hypotheses):
`(10/(9n)) δ(9) ≤ δ(10) ≤ (1023/(511n)) δ(9)`; upper tight at `λ₁ = n/2`, lower as `λ₁ → n`.
With `a = λ₁⁻¹, b = n⁻¹`: `9P₁₀ - 10bP₉ = (a-b) Σ_{j<9} (9-j) a^{8-j} b^j` and
`1023bP₉ - 511P₁₀ = (2b-a) Σ_{j<9} (512-2^j) a^{8-j} b^j`.
Algebra; proves nothing about Yau. -/
theorem zetaExcess_ten_nine_window {lam1 n : ℝ} (hn : 0 < n) (h_half : n / 2 ≤ lam1)
    (hle : lam1 ≤ n) :
    10 / (9 * n) * zetaExcess lam1 n 9 ≤ zetaExcess lam1 n 10
      ∧ zetaExcess lam1 n 10 ≤ 1023 / (511 * n) * zetaExcess lam1 n 9 := by
  have h1 : 0 < lam1 := by linarith
  rw [zetaExcess_ten_factor h1 hn, zetaExcess_nine_factor h1 hn]
  have hni : 0 < n⁻¹ := inv_pos.mpr hn
  have ha : n⁻¹ ≤ lam1⁻¹ := inv_anti₀ h1 hle
  have hb : lam1⁻¹ ≤ 2 * n⁻¹ := by
    rw [inv_le_comm₀ h1 (by positivity), mul_inv, inv_inv]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)] at h_half
    field_simp; linarith
  have e10 : 10 / (9 * n) = 10 / 9 * n⁻¹ := by field_simp
  have e1023 : 1023 / (511 * n) = 1023 / 511 * n⁻¹ := by field_simp
  rw [e10, e1023]
  set a := lam1⁻¹
  set b := n⁻¹
  have hb0 : 0 ≤ b := hni.le
  have ha0 : 0 ≤ a := by linarith
  have hab : 0 ≤ a - b := by linarith
  have hlo : 0 ≤ (a - b) * ((a - b) * (9 * a ^ 8 + 8 * a ^ 7 * b + 7 * a ^ 6 * b ^ 2
      + 6 * a ^ 5 * b ^ 3 + 5 * a ^ 4 * b ^ 4 + 4 * a ^ 3 * b ^ 5 + 3 * a ^ 2 * b ^ 6
      + 2 * a * b ^ 7 + b ^ 8)) :=
    mul_nonneg hab (mul_nonneg hab (by positivity))
  have hhi : 0 ≤ (a - b) * ((2 * b - a) * (511 * a ^ 8 + 510 * a ^ 7 * b
      + 508 * a ^ 6 * b ^ 2 + 504 * a ^ 5 * b ^ 3 + 496 * a ^ 4 * b ^ 4
      + 480 * a ^ 3 * b ^ 5 + 448 * a ^ 2 * b ^ 6 + 384 * a * b ^ 7 + 256 * b ^ 8)) :=
    mul_nonneg hab (mul_nonneg (by linarith) (by positivity))
  constructor <;> nlinarith [hlo, hhi]

/-! ### Iteration 53: `s = 11` factorization and `δ(11)` vs `δ(10)` on the half-window -/

/-- Exact algebra: `δ(11) = (λ₁⁻¹ - n⁻¹) · Σ_{j=0}^{10} λ₁^{-(10-j)} n^{-j}`. -/
theorem zetaExcess_eleven_factor {lam1 n : ℝ} (h1 : 0 < lam1) (hn : 0 < n) :
    zetaExcess lam1 n 11 = (lam1⁻¹ - n⁻¹) * (lam1⁻¹ ^ 10 + lam1⁻¹ ^ 9 * n⁻¹
      + lam1⁻¹ ^ 8 * n⁻¹ ^ 2 + lam1⁻¹ ^ 7 * n⁻¹ ^ 3 + lam1⁻¹ ^ 6 * n⁻¹ ^ 4
      + lam1⁻¹ ^ 5 * n⁻¹ ^ 5 + lam1⁻¹ ^ 4 * n⁻¹ ^ 6 + lam1⁻¹ ^ 3 * n⁻¹ ^ 7
      + lam1⁻¹ ^ 2 * n⁻¹ ^ 8 + lam1⁻¹ * n⁻¹ ^ 9 + n⁻¹ ^ 10) := by
  have h1' := h1.ne'
  have hn' := hn.ne'
  unfold zetaExcess
  rw [show (-(11 : ℝ)) = ((-11 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, Real.rpow_intCast]
  field_simp
  ring

/-- **Conditional** (`n/2 ≤ λ₁ ≤ n` are hypotheses):
`(11/(10n)) δ(10) ≤ δ(11) ≤ (2047/(1023n)) δ(10)`; upper tight at `λ₁ = n/2`.
With `a = λ₁⁻¹, b = n⁻¹`: `10P₁₁ - 11bP₁₀ = (a-b) Σ_{j<10} (10-j) a^{9-j} b^j` and
`2047bP₁₀ - 1023P₁₁ = (2b-a) Σ_{j<10} (1024-2^j) a^{9-j} b^j`.
Algebra; proves nothing about Yau. -/
theorem zetaExcess_eleven_ten_window {lam1 n : ℝ} (hn : 0 < n) (h_half : n / 2 ≤ lam1)
    (hle : lam1 ≤ n) :
    11 / (10 * n) * zetaExcess lam1 n 10 ≤ zetaExcess lam1 n 11
      ∧ zetaExcess lam1 n 11 ≤ 2047 / (1023 * n) * zetaExcess lam1 n 10 := by
  have h1 : 0 < lam1 := by linarith
  rw [zetaExcess_eleven_factor h1 hn, zetaExcess_ten_factor h1 hn]
  have hni : 0 < n⁻¹ := inv_pos.mpr hn
  have ha : n⁻¹ ≤ lam1⁻¹ := inv_anti₀ h1 hle
  have hb : lam1⁻¹ ≤ 2 * n⁻¹ := by
    rw [inv_le_comm₀ h1 (by positivity), mul_inv, inv_inv]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)] at h_half
    field_simp; linarith
  have e11 : 11 / (10 * n) = 11 / 10 * n⁻¹ := by field_simp
  have e2047 : 2047 / (1023 * n) = 2047 / 1023 * n⁻¹ := by field_simp
  rw [e11, e2047]
  set a := lam1⁻¹
  set b := n⁻¹
  have hb0 : 0 ≤ b := hni.le
  have ha0 : 0 ≤ a := by linarith
  have hab : 0 ≤ a - b := by linarith
  have hlo : 0 ≤ (a - b) * ((a - b) * (10 * a ^ 9 + 9 * a ^ 8 * b + 8 * a ^ 7 * b ^ 2
      + 7 * a ^ 6 * b ^ 3 + 6 * a ^ 5 * b ^ 4 + 5 * a ^ 4 * b ^ 5 + 4 * a ^ 3 * b ^ 6
      + 3 * a ^ 2 * b ^ 7 + 2 * a * b ^ 8 + b ^ 9)) :=
    mul_nonneg hab (mul_nonneg hab (by positivity))
  have hhi : 0 ≤ (a - b) * ((2 * b - a) * (1023 * a ^ 9 + 1022 * a ^ 8 * b
      + 1020 * a ^ 7 * b ^ 2 + 1016 * a ^ 6 * b ^ 3 + 1008 * a ^ 5 * b ^ 4
      + 992 * a ^ 4 * b ^ 5 + 960 * a ^ 3 * b ^ 6 + 896 * a ^ 2 * b ^ 7
      + 768 * a * b ^ 8 + 512 * b ^ 9)) :=
    mul_nonneg hab (mul_nonneg (by linarith) (by positivity))
  constructor <;> nlinarith [hlo, hhi]

/-! ### Iteration 54: all-`k` lower window from Bernoulli's inequality -/

/-- `δ(k)` at a natural exponent is a difference of inverse powers. Exact. -/
theorem zetaExcess_natCast {lam1 n : ℝ} (h1 : 0 < lam1) (hn : 0 < n) (k : ℕ) :
    zetaExcess lam1 n k = lam1⁻¹ ^ k - n⁻¹ ^ k := by
  unfold zetaExcess
  rw [Real.rpow_neg h1.le, Real.rpow_neg hn.le, Real.rpow_natCast, Real.rpow_natCast,
    inv_pow, inv_pow]

/-- Homogeneous Bernoulli: `(k+1) b a^k ≤ k a^(k+1) + b^(k+1)` for `a > 0`, `b ≥ 0`. -/
theorem bernoulli_homogeneous {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (k : ℕ) :
    ((k : ℝ) + 1) * b * a ^ k ≤ k * a ^ (k + 1) + b ^ (k + 1) := by
  have hu : -2 ≤ b / a - 1 := by have := div_nonneg hb ha.le; linarith
  have h := one_add_mul_le_pow hu (k + 1)
  rw [add_sub_cancel, div_pow] at h
  have hak : 0 < a ^ (k + 1) := pow_pos ha _
  rw [le_div_iff₀ hak] at h
  have e : (1 + ((k + 1 : ℕ) : ℝ) * (b / a - 1)) * a ^ (k + 1)
      = a ^ (k + 1) + ((k : ℝ) + 1) * b * a ^ k - ((k : ℝ) + 1) * a ^ (k + 1) := by
    push_cast; field_simp; ring
  rw [e] at h
  linarith

/-- **All natural `k ≥ 1`, unconditional in `λ₁` vs `n`** (only `λ₁, n > 0`):
`((k+1)/(k n)) δ(k) ≤ δ(k+1)`. Subsumes the lower halves of the `δ(k+1)/δ(k)` windows of
iterations 40–53. Proof: Bernoulli `u^(k+1) ≥ 1 + (k+1)(u-1)` with `u = λ₁/n`.
Algebra; proves nothing about Yau. -/
theorem zetaExcess_succ_lower_window {lam1 n : ℝ} (h1 : 0 < lam1) (hn : 0 < n) {k : ℕ}
    (hk : 0 < k) :
    ((k : ℝ) + 1) / (k * n) * zetaExcess lam1 n k ≤ zetaExcess lam1 n ((k : ℝ) + 1) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have e1 : ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [e1, zetaExcess_natCast h1 hn, zetaExcess_natCast h1 hn, ← e1]
  have hB := bernoulli_homogeneous (inv_pos.mpr h1) (inv_pos.mpr hn).le k
  have ec : ((k : ℝ) + 1) / (k * n) = ((k : ℝ) + 1) * n⁻¹ / k := by field_simp
  rw [ec, div_mul_eq_mul_div, div_le_iff₀ hk']
  have hp : n⁻¹ ^ (k + 1) = n⁻¹ ^ k * n⁻¹ := pow_succ _ _
  rw [hp] at hB ⊢
  linarith [hB]

/-! ### Iteration 485: exact excess recursion and an all-`k` upper window -/

/-- **Exact recursion** (only `λ₁, n > 0`): `δ(k+1) = λ₁⁻¹ δ(k) + n^{-k} δ(1)`,
from `a^(k+1) - b^(k+1) = a (a^k - b^k) + b^k (a - b)`. Algebra; proves nothing about Yau. -/
theorem zetaExcess_succ_recursion {lam1 n : ℝ} (h1 : 0 < lam1) (hn : 0 < n) (k : ℕ) :
    zetaExcess lam1 n ((k : ℝ) + 1)
      = lam1⁻¹ * zetaExcess lam1 n k + n⁻¹ ^ k * zetaExcess lam1 n 1 := by
  have e1 : ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  have e2 : (1 : ℝ) = ((1 : ℕ) : ℝ) := by norm_num
  rw [e1, e2, zetaExcess_natCast h1 hn, zetaExcess_natCast h1 hn, zetaExcess_natCast h1 hn]
  ring

/-- **All-`k` upper window** on `[n/2, n]`: `δ(k+1) ≤ (2/n) δ(k) + n^{-k} δ(1)`.
Pairs with `zetaExcess_succ_lower_window`. Elementary; Yau's conjecture remains open. -/
theorem zetaExcess_succ_upper_window {lam1 n : ℝ} (hn : 0 < n) (h_half : n / 2 ≤ lam1)
    (h_le : lam1 ≤ n) (k : ℕ) :
    zetaExcess lam1 n ((k : ℝ) + 1)
      ≤ 2 / n * zetaExcess lam1 n k + n⁻¹ ^ k * zetaExcess lam1 n 1 := by
  have h1 : 0 < lam1 := by linarith
  rw [zetaExcess_succ_recursion h1 hn k]
  have hinv : lam1⁻¹ ≤ 2 / n := by
    rw [inv_eq_one_div, div_le_div_iff₀ h1 hn]; linarith
  have hδ : 0 ≤ zetaExcess lam1 n k := by
    rw [zetaExcess_natCast h1 hn]
    have : n⁻¹ ≤ lam1⁻¹ := inv_anti₀ h1 h_le
    have := pow_le_pow_left₀ (inv_pos.mpr hn).le this k
    linarith
  nlinarith [mul_le_mul_of_nonneg_right hinv hδ]

/-! ### Iteration 486: geometric-sum factorisation and a two-sided all-`k` window -/

/-- **Exact factorisation** (only `λ₁, n > 0`):
`δ(k) = δ(1) · Σ_{j<k} λ₁^{-j} n^{-(k-1-j)}` (geometric sum `a^k - b^k`).
Algebra; proves nothing about Yau. -/
theorem zetaExcess_geom_factor {lam1 n : ℝ} (h1 : 0 < lam1) (hn : 0 < n) (k : ℕ) :
    zetaExcess lam1 n k = zetaExcess lam1 n 1
      * ∑ j ∈ Finset.range k, lam1⁻¹ ^ j * n⁻¹ ^ (k - 1 - j) := by
  have e2 : (1 : ℝ) = ((1 : ℕ) : ℝ) := by norm_num
  rw [e2, zetaExcess_natCast h1 hn, zetaExcess_natCast h1 hn, pow_one, pow_one, mul_comm,
    geom_sum₂_mul]

/-- **Two-sided mean-value window** on `[n/2, n]`, all natural `k ≥ 1`:
`k n^{-(k-1)} δ(1) ≤ δ(k) ≤ k (2/n)^(k-1) δ(1)`. Each geometric term lies in
`[n^{-(k-1)}, (2/n)^(k-1)]`. Elementary; Yau's conjecture remains open. -/
theorem zetaExcess_geom_window {lam1 n : ℝ} (hn : 0 < n) (h_half : n / 2 ≤ lam1)
    (h_le : lam1 ≤ n) (k : ℕ) :
    (k : ℝ) * n⁻¹ ^ (k - 1) * zetaExcess lam1 n 1 ≤ zetaExcess lam1 n k ∧
      zetaExcess lam1 n k ≤ (k : ℝ) * (2 / n) ^ (k - 1) * zetaExcess lam1 n 1 := by
  have h1 : 0 < lam1 := by linarith
  have hab : n⁻¹ ≤ lam1⁻¹ := inv_anti₀ h1 h_le
  have hb0 : 0 ≤ n⁻¹ := (inv_pos.mpr hn).le
  have ha2 : lam1⁻¹ ≤ 2 / n := by
    rw [inv_eq_one_div, div_le_div_iff₀ h1 hn]; linarith
  have hδ1 : 0 ≤ zetaExcess lam1 n 1 := by
    have e2 : (1 : ℝ) = ((1 : ℕ) : ℝ) := by norm_num
    rw [e2, zetaExcess_natCast h1 hn]; simp only [pow_one]; linarith
  rw [zetaExcess_geom_factor h1 hn k]
  have hlo : ∀ j ∈ Finset.range k, n⁻¹ ^ (k - 1) ≤ lam1⁻¹ ^ j * n⁻¹ ^ (k - 1 - j) := by
    intro j hj
    have hjk : j ≤ k - 1 := by have := Finset.mem_range.mp hj; omega
    calc n⁻¹ ^ (k - 1) = n⁻¹ ^ j * n⁻¹ ^ (k - 1 - j) := by
          rw [← pow_add, Nat.add_sub_cancel' hjk]
      _ ≤ lam1⁻¹ ^ j * n⁻¹ ^ (k - 1 - j) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb0 hab j) (pow_nonneg hb0 _)
  have hhi : ∀ j ∈ Finset.range k,
      lam1⁻¹ ^ j * n⁻¹ ^ (k - 1 - j) ≤ (2 / n) ^ (k - 1) := by
    intro j hj
    have hjk : j ≤ k - 1 := by have := Finset.mem_range.mp hj; omega
    have hbn : n⁻¹ ≤ 2 / n := le_trans hab ha2
    calc lam1⁻¹ ^ j * n⁻¹ ^ (k - 1 - j) ≤ (2 / n) ^ j * (2 / n) ^ (k - 1 - j) :=
          mul_le_mul (pow_le_pow_left₀ (inv_pos.mpr h1).le ha2 j)
            (pow_le_pow_left₀ hb0 hbn _) (pow_nonneg hb0 _) (pow_nonneg (by positivity) _)
      _ = (2 / n) ^ (k - 1) := by rw [← pow_add, Nat.add_sub_cancel' hjk]
  have sl := Finset.card_nsmul_le_sum _ _ _ hlo
  have sh := Finset.sum_le_card_nsmul _ _ _ hhi
  simp only [Finset.card_range, nsmul_eq_mul] at sl sh
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left sl hδ1]
  · nlinarith [mul_le_mul_of_nonneg_left sh hδ1]

/-! ### Iteration 487: absolute excess bound on `[n/2, n]` -/

/-- On `[n/2, n]`, `0 ≤ δ(1) ≤ 1/n`. Elementary; Yau's conjecture remains open. -/
theorem zetaExcess_one_le_inv {lam1 n : ℝ} (hn : 0 < n) (h_half : n / 2 ≤ lam1)
    (h_le : lam1 ≤ n) : 0 ≤ zetaExcess lam1 n 1 ∧ zetaExcess lam1 n 1 ≤ n⁻¹ := by
  have h1 : 0 < lam1 := by linarith
  have e : (1 : ℝ) = ((1 : ℕ) : ℝ) := by norm_num
  rw [e, zetaExcess_natCast h1 hn]; simp only [pow_one]
  have hab : n⁻¹ ≤ lam1⁻¹ := inv_anti₀ h1 h_le
  have ha2 : lam1⁻¹ ≤ 2 / n := by
    rw [inv_eq_one_div, div_le_div_iff₀ h1 hn]; linarith
  have h2n : 2 / n = 2 * n⁻¹ := by rw [div_eq_mul_inv]
  constructor <;> linarith

/-- **Absolute geometric bound**: on `[n/2, n]`, for every natural `k`,
`0 ≤ δ(k) ≤ k (2/n)^(k-1) / n`. Uniform in `λ₁`; elementary, proves nothing about Yau. -/
theorem zetaExcess_abs_geom_bound {lam1 n : ℝ} (hn : 0 < n) (h_half : n / 2 ≤ lam1)
    (h_le : lam1 ≤ n) (k : ℕ) :
    0 ≤ zetaExcess lam1 n k ∧ zetaExcess lam1 n k ≤ (k : ℝ) * (2 / n) ^ (k - 1) * n⁻¹ := by
  obtain ⟨hlo, hhi⟩ := zetaExcess_geom_window hn h_half h_le k
  obtain ⟨h0, h1⟩ := zetaExcess_one_le_inv hn h_half h_le
  have hc : 0 ≤ (k : ℝ) * (2 / n) ^ (k - 1) := by positivity
  have hc' : 0 ≤ (k : ℝ) * n⁻¹ ^ (k - 1) := by
    have : 0 ≤ n⁻¹ := (inv_pos.mpr hn).le; positivity
  exact ⟨le_trans (mul_nonneg hc' h0) hlo,
    le_trans hhi (mul_le_mul_of_nonneg_left h1 hc)⟩

/-! ### Iteration 488: decay of the excess for `n > 2` -/

/-- For `n > 2` and `λ₁ ∈ [n/2, n]`, `δ(k) = λ₁^{-k} - n^{-k} → 0` as `k → ∞`, uniformly
controlled by `k (2/n)^(k-1)/n`. Elementary; proves nothing about Yau. -/
theorem zetaExcess_tendsto_zero {lam1 n : ℝ} (hn : 2 < n) (h_half : n / 2 ≤ lam1)
    (h_le : lam1 ≤ n) :
    Filter.Tendsto (fun k : ℕ => zetaExcess lam1 n k) Filter.atTop (nhds 0) := by
  have hn0 : 0 < n := by linarith
  set r : ℝ := 2 / n with hr
  have hr0 : 0 < r := by positivity
  have hr1 : |r| < 1 := by
    rw [abs_of_pos hr0, hr, div_lt_one hn0]; exact hn
  have hg : Filter.Tendsto (fun k : ℕ => (k : ℝ) * r ^ k * (r⁻¹ * n⁻¹)) Filter.atTop
      (nhds 0) := by
    simpa using (tendsto_self_mul_const_pow_of_abs_lt_one hr1).mul_const (r⁻¹ * n⁻¹)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg
    (fun k => (zetaExcess_abs_geom_bound hn0 h_half h_le k).1) (fun k => ?_)
  have hb := (zetaExcess_abs_geom_bound hn0 h_half h_le k).2
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using hb
  · have e : (k : ℝ) * r ^ k * (r⁻¹ * n⁻¹) = (k : ℝ) * r ^ (k - 1) * n⁻¹ := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel, pow_succ]; field_simp
    simpa [e] using hb

/-! ### Iteration 489: the summed excess `∑_k δ(k)` -/

/-- For `n > 2` and `λ₁ ∈ [n/2, n]`, `∑_{k ≥ 0} δ(k) = 1/(λ₁-1) - 1/(n-1)` (geometric series;
the `k = 0` term vanishes). Elementary; proves nothing about Yau. -/
theorem zetaExcess_hasSum {lam1 n : ℝ} (hn : 2 < n) (h_half : n / 2 ≤ lam1) :
    HasSum (fun k : ℕ => zetaExcess lam1 n k) (1 / (lam1 - 1) - 1 / (n - 1)) := by
  have hn0 : 0 < n := by linarith
  have hl1 : 1 < lam1 := by linarith
  have h1 : 0 < lam1 := by linarith
  have hgl := hasSum_geometric_of_lt_one (inv_nonneg.2 h1.le) (inv_lt_one_of_one_lt₀ hl1)
  have hgn := hasSum_geometric_of_lt_one (inv_nonneg.2 hn0.le)
    (inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < n))
  have e : 1 / (lam1 - 1) - 1 / (n - 1) = (1 - lam1⁻¹)⁻¹ - (1 - n⁻¹)⁻¹ := by
    have : lam1 - 1 ≠ 0 := by linarith
    have : n - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [e]
  simpa only [zetaExcess_natCast h1 hn0] using hgl.sub hgn

/-- The summed excess is strictly positive iff `λ₁ < n` (for `n > 2`, `λ₁ ∈ [n/2, n]`). -/
theorem zetaExcess_tsum_pos_iff {lam1 n : ℝ} (hn : 2 < n) (h_half : n / 2 ≤ lam1) :
    0 < ∑' k : ℕ, zetaExcess lam1 n k ↔ lam1 < n := by
  rw [(zetaExcess_hasSum hn h_half).tsum_eq, sub_pos]
  have hl : 0 < lam1 - 1 := by linarith
  have hn1 : 0 < n - 1 := by linarith
  rw [one_div_lt_one_div hn1 hl]
  constructor <;> intro h <;> linarith

/-! ### Iteration 490: the summed excess is comparable to the gap `n - λ₁` -/

/-- Closed form: `∑_k δ(k) = (n - λ₁) / ((λ₁ - 1)(n - 1))` for `n > 2`, `λ₁ ≥ n/2`. -/
theorem zetaExcess_tsum_eq_gap {lam1 n : ℝ} (hn : 2 < n) (h_half : n / 2 ≤ lam1) :
    ∑' k : ℕ, zetaExcess lam1 n k = (n - lam1) / ((lam1 - 1) * (n - 1)) := by
  rw [(zetaExcess_hasSum hn h_half).tsum_eq]
  have : lam1 - 1 ≠ 0 := by linarith
  have : n - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Two-sided linear control by the spectral gap on `[n/2, n]`, `n > 2`:
`(n-λ₁)/(n-1)² ≤ ∑_k δ(k) ≤ 2(n-λ₁)/((n-2)(n-1))`. Elementary; proves nothing about Yau. -/
theorem zetaExcess_tsum_gap_bounds {lam1 n : ℝ} (hn : 2 < n) (h_half : n / 2 ≤ lam1)
    (h_le : lam1 ≤ n) :
    (n - lam1) / (n - 1) ^ 2 ≤ ∑' k : ℕ, zetaExcess lam1 n k
      ∧ ∑' k : ℕ, zetaExcess lam1 n k ≤ 2 * (n - lam1) / ((n - 2) * (n - 1)) := by
  rw [zetaExcess_tsum_eq_gap hn h_half]
  have hg : 0 ≤ n - lam1 := by linarith
  have hl : 0 < lam1 - 1 := by linarith
  have hn1 : 0 < n - 1 := by linarith
  have hn2 : 0 < n - 2 := by linarith
  constructor
  · rw [sq]
    exact div_le_div_of_nonneg_left hg (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith) hn1.le)
  · rw [show 2 * (n - lam1) / ((n - 2) * (n - 1))
        = (n - lam1) / ((n - 2) / 2 * (n - 1)) by field_simp]
    exact div_le_div_of_nonneg_left hg (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith) hn1.le)

/-! ### Iteration 491: vanishing and strict monotonicity of the summed excess -/

/-- Rigidity of the summed excess: for `n > 2`, `λ₁ ≥ n/2`, `∑_k δ(k) = 0 ↔ λ₁ = n`.
Elementary; the analytic input `∑_k δ(k) = 0` is NOT established here. -/
theorem zetaExcess_tsum_eq_zero_iff {lam1 n : ℝ} (hn : 2 < n) (h_half : n / 2 ≤ lam1) :
    ∑' k : ℕ, zetaExcess lam1 n k = 0 ↔ lam1 = n := by
  rw [zetaExcess_tsum_eq_gap hn h_half]
  have hl : 0 < lam1 - 1 := by linarith
  have hn1 : 0 < n - 1 := by linarith
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · linarith
    · exact absurd h (mul_pos hl hn1).ne'
  · intro h; left; linarith

/-- The summed excess is strictly decreasing in `λ₁` on `[n/2, ∞)`. -/
theorem zetaExcess_tsum_strictAnti {a b n : ℝ} (hn : 2 < n) (ha : n / 2 ≤ a) (hab : a < b) :
    ∑' k : ℕ, zetaExcess b n k < ∑' k : ℕ, zetaExcess a n k := by
  rw [(zetaExcess_hasSum hn (ha.trans hab.le)).tsum_eq, (zetaExcess_hasSum hn ha).tsum_eq]
  have hl : 0 < a - 1 := by linarith
  have : 1 / (b - 1) < 1 / (a - 1) := one_div_lt_one_div_of_lt hl (by linarith)
  linarith

/-! ### Iteration 492: the summed excess determines `λ₁` -/

/-- Inversion: for `n > 2`, `λ₁ ≥ n/2`, with `S = ∑_k δ(k)`,
`λ₁ = 1 + (n - 1) / (1 + (n - 1) S)`. Elementary; gives no information on `S` itself. -/
theorem zetaExcess_tsum_inversion {lam1 n : ℝ} (hn : 2 < n) (h_half : n / 2 ≤ lam1) :
    lam1 = 1 + (n - 1) / (1 + (n - 1) * ∑' k : ℕ, zetaExcess lam1 n k) := by
  rw [(zetaExcess_hasSum hn h_half).tsum_eq]
  have hl : lam1 - 1 ≠ 0 := by linarith
  have hn1 : n - 1 ≠ 0 := by linarith
  have h : 1 + (n - 1) * (1 / (lam1 - 1) - 1 / (n - 1)) = (n - 1) / (lam1 - 1) := by
    field_simp; ring
  rw [h, div_div_eq_mul_div, mul_div_assoc]
  field_simp
  ring

/-! ### Iteration 493: exact gap formula from the summed excess -/

/-- Exact gap: for `n > 2`, `λ₁ ≥ n/2`, with `S = ∑_k δ(k)`,
`n - λ₁ = (n - 1)² S / (1 + (n - 1) S)`. Elementary; no bound on `S` is proved. -/
theorem zetaExcess_tsum_gap_formula {lam1 n : ℝ} (hn : 2 < n) (h_half : n / 2 ≤ lam1) :
    n - lam1 = (n - 1) ^ 2 * (∑' k : ℕ, zetaExcess lam1 n k)
      / (1 + (n - 1) * ∑' k : ℕ, zetaExcess lam1 n k) := by
  rw [(zetaExcess_hasSum hn h_half).tsum_eq]
  have hl : lam1 - 1 ≠ 0 := by linarith
  have hn1 : n - 1 ≠ 0 := by linarith
  have h : 1 + (n - 1) * (1 / (lam1 - 1) - 1 / (n - 1)) = (n - 1) / (lam1 - 1) := by
    field_simp; ring
  rw [h]
  field_simp
  ring

/-! ### Iteration 494: uniform window bound on the summed excess -/

/-- On the window `λ₁ ≥ n/2`, `n > 2`: `∑_k δ(k) ≤ n / ((n - 2)(n - 1))`, with equality iff
`λ₁ = n/2`. A priori bound only; it does not force `∑_k δ(k) = 0`, so Yau stays open. -/
theorem zetaExcess_tsum_le_half_window {lam1 n : ℝ} (hn : 2 < n) (h_half : n / 2 ≤ lam1) :
    ∑' k : ℕ, zetaExcess lam1 n k ≤ n / ((n - 2) * (n - 1)) := by
  rw [(zetaExcess_hasSum hn h_half).tsum_eq]
  have hh : 0 < n / 2 - 1 := by linarith
  have h1 : 1 / (lam1 - 1) ≤ 1 / (n / 2 - 1) := one_div_le_one_div_of_le hh (by linarith)
  have hn1 : n - 1 ≠ 0 := by linarith
  have hn2 : n - 2 ≠ 0 := by linarith
  have e : 1 / (n / 2 - 1) - 1 / (n - 1) = n / ((n - 2) * (n - 1)) := by
    field_simp; ring
  linarith

/-! ### Iteration 495: linear gap control by the summed excess -/

/-- On the window `λ₁ ≥ n/2`, `n > 2`: `n - λ₁ ≤ (n - 1)² ∑_k δ(k)`, since the difference is
`(n - λ₁)²/(λ₁ - 1) ≥ 0`. Holds on both sides of `n`. Bounding `∑_k δ(k)` by `0` is the
missing analytic input; this does not prove Yau. -/
theorem zetaExcess_tsum_linear_gap {lam1 n : ℝ} (hn : 2 < n) (h_half : n / 2 ≤ lam1) :
    n - lam1 ≤ (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam1 n k := by
  rw [(zetaExcess_hasSum hn h_half).tsum_eq]
  have hl : 0 < lam1 - 1 := by linarith
  have hn1 : n - 1 ≠ 0 := by linarith
  have key : (n - 1) ^ 2 * (1 / (lam1 - 1) - 1 / (n - 1)) - (n - lam1)
      = (n - lam1) ^ 2 / (lam1 - 1) := by
    field_simp; ring
  have : 0 ≤ (n - lam1) ^ 2 / (lam1 - 1) := by positivity
  linarith

/-! ### Iteration 496: quadratic upper control by the summed excess -/

/-- On `λ₁ ≥ n/2`, `n > 2`: `(n - 1)² ∑_k δ(k) ≤ (n - λ₁) + 2(n - λ₁)²/(n - 2)`, the reverse of
`zetaExcess_tsum_linear_gap` up to a quadratic term. A priori bookkeeping only; it does not
prove Yau. -/
theorem zetaExcess_tsum_quadratic_upper {lam1 n : ℝ} (hn : 2 < n) (h_half : n / 2 ≤ lam1) :
    (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam1 n k
      ≤ (n - lam1) + 2 * (n - lam1) ^ 2 / (n - 2) := by
  rw [(zetaExcess_hasSum hn h_half).tsum_eq]
  have hl : 0 < lam1 - 1 := by linarith
  have hn1 : n - 1 ≠ 0 := by linarith
  have key : (n - 1) ^ 2 * (1 / (lam1 - 1) - 1 / (n - 1)) - (n - lam1)
      = (n - lam1) ^ 2 / (lam1 - 1) := by
    field_simp; ring
  have h2 : 2 * (n - lam1) ^ 2 / (n - 2) = (n - lam1) ^ 2 / ((n - 2) / 2) := by
    field_simp
  have hle : (n - lam1) ^ 2 / (lam1 - 1) ≤ (n - lam1) ^ 2 / ((n - 2) / 2) :=
    div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  linarith

/-! ### Iteration 497: rigidity from saturating the quadratic upper bound -/

/-- If `n > 2`, `λ₁ > n/2` and the quadratic upper bound of `zetaExcess_tsum_quadratic_upper` is
saturated (the reverse inequality is an explicit **hypothesis**), then `λ₁ = n`. The saturation
hypothesis is not known for minimal hypersurfaces; this does not prove Yau. -/
theorem zetaExcess_tsum_quadratic_rigidity {lam1 n : ℝ} (hn : 2 < n) (h_half : n / 2 < lam1)
    (h_sat : (n - lam1) + 2 * (n - lam1) ^ 2 / (n - 2)
      ≤ (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam1 n k) :
    lam1 = n := by
  rw [(zetaExcess_hasSum hn h_half.le).tsum_eq] at h_sat
  have hl : 0 < lam1 - 1 := by linarith
  have hn2 : 0 < n - 2 := by linarith
  have hn1 : n - 1 ≠ 0 := by linarith
  have key : (n - 1) ^ 2 * (1 / (lam1 - 1) - 1 / (n - 1)) - (n - lam1)
      = (n - lam1) ^ 2 / (lam1 - 1) := by
    field_simp; ring
  have h1 : 2 * (n - lam1) ^ 2 / (n - 2) ≤ (n - lam1) ^ 2 / (lam1 - 1) := by linarith
  rw [div_le_div_iff₀ hn2 hl] at h1
  have h2 : (n - lam1) ^ 2 * (2 * (lam1 - 1) - (n - 2)) ≤ 0 := by nlinarith
  have h3 : 0 < 2 * (lam1 - 1) - (n - 2) := by linarith
  have h4 : (n - lam1) ^ 2 = 0 := by
    have h5 : (n - lam1) ^ 2 ≤ 0 := by
      by_contra hc
      push_neg at hc
      linarith [mul_pos hc h3]
    exact le_antisymm h5 (sq_nonneg _)
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h4
  linarith

/-! ### Iteration 498: exact quadratic remainder and quadratic lower bound -/

/-- Exact remainder on `λ₁ ≥ n/2`, `n > 2`:
`(n - 1)² ∑_k δ(k) - (n - λ₁) = (n - λ₁)² / (λ₁ - 1)`. Elementary algebra; not Yau. -/
theorem zetaExcess_tsum_quadratic_remainder {lam1 n : ℝ} (hn : 2 < n)
    (h_half : n / 2 ≤ lam1) :
    (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam1 n k - (n - lam1)
      = (n - lam1) ^ 2 / (lam1 - 1) := by
  rw [(zetaExcess_hasSum hn h_half).tsum_eq]
  have hl : lam1 - 1 ≠ 0 := by linarith
  have hn1 : n - 1 ≠ 0 := by linarith
  field_simp; ring

/-- Quadratic lower bound on the window `n/2 ≤ λ₁ ≤ n`, `n > 2`:
`(n - λ₁) + (n - λ₁)²/(n - 1) ≤ (n - 1)² ∑_k δ(k)`. Together with
`zetaExcess_tsum_quadratic_upper` this pins the summed excess to second order in the gap.
Elementary bookkeeping; it does not prove Yau. -/
theorem zetaExcess_tsum_quadratic_lower {lam1 n : ℝ} (hn : 2 < n) (h_half : n / 2 ≤ lam1)
    (h_le : lam1 ≤ n) :
    (n - lam1) + (n - lam1) ^ 2 / (n - 1)
      ≤ (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam1 n k := by
  have key := zetaExcess_tsum_quadratic_remainder hn h_half
  have hle : (n - lam1) ^ 2 / (n - 1) ≤ (n - lam1) ^ 2 / (lam1 - 1) :=
    div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  linarith

/-! ### Iteration 499: exact cubic remainder and cubic lower bound -/

/-- Exact cubic remainder on `λ₁ ≥ n/2`, `n > 2`:
`(n-1)² ∑_k δ(k) - (n-λ₁) - (n-λ₁)²/(n-1) = (n-λ₁)³ / ((n-1)(λ₁-1))`.
Elementary algebra; not Yau. -/
theorem zetaExcess_tsum_cubic_remainder {lam1 n : ℝ} (hn : 2 < n)
    (h_half : n / 2 ≤ lam1) :
    (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam1 n k - (n - lam1) - (n - lam1) ^ 2 / (n - 1)
      = (n - lam1) ^ 3 / ((n - 1) * (lam1 - 1)) := by
  have key := zetaExcess_tsum_quadratic_remainder hn h_half
  have hl : lam1 - 1 ≠ 0 := by linarith
  have hn1 : n - 1 ≠ 0 := by linarith
  rw [show (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam1 n k - (n - lam1) - (n - lam1) ^ 2 / (n - 1)
      = (n - lam1) ^ 2 / (lam1 - 1) - (n - lam1) ^ 2 / (n - 1) by linarith]
  field_simp; ring

/-- Cubic lower bound on `n/2 ≤ λ₁ ≤ n`, `n > 2`:
`(n-λ₁) + (n-λ₁)²/(n-1) + (n-λ₁)³/(n-1)² ≤ (n-1)² ∑_k δ(k)`.
Third-order bookkeeping; it does not prove Yau. -/
theorem zetaExcess_tsum_cubic_lower {lam1 n : ℝ} (hn : 2 < n) (h_half : n / 2 ≤ lam1)
    (h_le : lam1 ≤ n) :
    (n - lam1) + (n - lam1) ^ 2 / (n - 1) + (n - lam1) ^ 3 / (n - 1) ^ 2
      ≤ (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam1 n k := by
  have key := zetaExcess_tsum_cubic_remainder hn h_half
  have hg : 0 ≤ (n - lam1) ^ 3 := pow_nonneg (by linarith) 3
  have hle : (n - lam1) ^ 3 / (n - 1) ^ 2 ≤ (n - lam1) ^ 3 / ((n - 1) * (lam1 - 1)) := by
    apply div_le_div_of_nonneg_left hg
    · exact mul_pos (by linarith) (by linarith)
    · rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

/-! ### Iteration 500: cubic-saturation rigidity -/

/-- Cubic-saturation rigidity on `λ₁ ≥ n/2`, `n > 2`: if the cubic Taylor polynomial dominates
`(n-1)² ∑_k δ(k)` (an explicit **hypothesis**), then `λ₁ = n`. The remainder identity forces
`(n-λ₁)⁴ ≤ 0`. Conditional bookkeeping; it does not prove Yau. -/
theorem zetaExcess_tsum_cubic_rigidity {lam1 n : ℝ} (hn : 2 < n) (h_half : n / 2 ≤ lam1)
    (h_sat : (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam1 n k
      ≤ (n - lam1) + (n - lam1) ^ 2 / (n - 1) + (n - lam1) ^ 3 / (n - 1) ^ 2) :
    lam1 = n := by
  have key := zetaExcess_tsum_cubic_remainder hn h_half
  have hl : 0 < lam1 - 1 := by linarith
  have hn1 : 0 < n - 1 := by linarith
  have h1 : (n - lam1) ^ 3 / ((n - 1) * (lam1 - 1)) ≤ (n - lam1) ^ 3 / (n - 1) ^ 2 := by
    linarith
  rw [div_le_div_iff₀ (mul_pos hn1 hl) (by positivity)] at h1
  have h2 : (n - lam1) ^ 4 * (n - 1) ≤ 0 := by nlinarith
  have h3 : (n - lam1) ^ 4 ≤ 0 := by
    by_contra hc
    push Not at hc
    linarith [mul_pos hc hn1]
  have h4 : (n - lam1) ^ 4 = 0 := le_antisymm h3 (by positivity)
  have := pow_eq_zero_iff (n := 4) (by norm_num) |>.mp h4
  linarith

/-! ### Iteration 501: exact quartic remainder and quartic lower bound -/

/-- Exact quartic remainder on `λ₁ ≥ n/2`, `n > 2`, with `g = n - λ₁`:
`(n-1)² ∑_k δ(k) - g - g²/(n-1) - g³/(n-1)² = g⁴ / ((n-1)²(λ₁-1))`.
Elementary algebra; not Yau. -/
theorem zetaExcess_tsum_quartic_remainder {lam1 n : ℝ} (hn : 2 < n)
    (h_half : n / 2 ≤ lam1) :
    (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam1 n k - (n - lam1) - (n - lam1) ^ 2 / (n - 1)
        - (n - lam1) ^ 3 / (n - 1) ^ 2
      = (n - lam1) ^ 4 / ((n - 1) ^ 2 * (lam1 - 1)) := by
  rw [zetaExcess_tsum_eq_gap hn h_half]
  have hl : lam1 - 1 ≠ 0 := by linarith
  have hn1 : n - 1 ≠ 0 := by linarith
  field_simp; ring

/-- Quartic lower bound on `n/2 ≤ λ₁ ≤ n`, `n > 2`, with `g = n - λ₁`:
`g + g²/(n-1) + g³/(n-1)² + g⁴/(n-1)³ ≤ (n-1)² ∑_k δ(k)`.
Fourth-order bookkeeping; it does not prove Yau. -/
theorem zetaExcess_tsum_quartic_lower {lam1 n : ℝ} (hn : 2 < n) (h_half : n / 2 ≤ lam1)
    (h_le : lam1 ≤ n) :
    (n - lam1) + (n - lam1) ^ 2 / (n - 1) + (n - lam1) ^ 3 / (n - 1) ^ 2
        + (n - lam1) ^ 4 / (n - 1) ^ 3
      ≤ (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam1 n k := by
  have key := zetaExcess_tsum_quartic_remainder hn h_half
  have hg : 0 ≤ (n - lam1) ^ 4 := pow_nonneg (by linarith) 4
  have hle : (n - lam1) ^ 4 / (n - 1) ^ 3 ≤ (n - lam1) ^ 4 / ((n - 1) ^ 2 * (lam1 - 1)) := by
    apply div_le_div_of_nonneg_left hg
    · exact mul_pos (by nlinarith) (by linarith)
    · rw [pow_succ]; exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  linarith

/-! ### Iteration 502: exact quintic remainder and quintic lower bound -/

/-- Exact quintic remainder on `λ₁ ≥ n/2`, `n > 2`, with `g = n - λ₁`:
`(n-1)² ∑_k δ(k) - g - g²/(n-1) - g³/(n-1)² - g⁴/(n-1)³ = g⁵ / ((n-1)³(λ₁-1))`.
Elementary algebra; not Yau. -/
theorem zetaExcess_tsum_quintic_remainder {lam1 n : ℝ} (hn : 2 < n)
    (h_half : n / 2 ≤ lam1) :
    (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam1 n k - (n - lam1) - (n - lam1) ^ 2 / (n - 1)
        - (n - lam1) ^ 3 / (n - 1) ^ 2 - (n - lam1) ^ 4 / (n - 1) ^ 3
      = (n - lam1) ^ 5 / ((n - 1) ^ 3 * (lam1 - 1)) := by
  rw [zetaExcess_tsum_eq_gap hn h_half]
  have hl : lam1 - 1 ≠ 0 := by linarith
  have hn1 : n - 1 ≠ 0 := by linarith
  field_simp; ring

/-- Quintic lower bound on `n/2 ≤ λ₁ ≤ n`, `n > 2`, with `g = n - λ₁`:
`g + g²/(n-1) + g³/(n-1)² + g⁴/(n-1)³ + g⁵/(n-1)⁴ ≤ (n-1)² ∑_k δ(k)`.
Fifth-order bookkeeping; it does not prove Yau. -/
theorem zetaExcess_tsum_quintic_lower {lam1 n : ℝ} (hn : 2 < n) (h_half : n / 2 ≤ lam1)
    (h_le : lam1 ≤ n) :
    (n - lam1) + (n - lam1) ^ 2 / (n - 1) + (n - lam1) ^ 3 / (n - 1) ^ 2
        + (n - lam1) ^ 4 / (n - 1) ^ 3 + (n - lam1) ^ 5 / (n - 1) ^ 4
      ≤ (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam1 n k := by
  have key := zetaExcess_tsum_quintic_remainder hn h_half
  have hg : 0 ≤ (n - lam1) ^ 5 := pow_nonneg (by linarith) 5
  have hle : (n - lam1) ^ 5 / (n - 1) ^ 4 ≤ (n - lam1) ^ 5 / ((n - 1) ^ 3 * (lam1 - 1)) := by
    apply div_le_div_of_nonneg_left hg
    · exact mul_pos (pow_pos (by linarith) 3) (by linarith)
    · rw [pow_succ]; exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith) 3)
  linarith

/-! ### Iteration 503: all-order geometric remainder and all-order lower bound -/

/-- All-order exact remainder on `λ₁ ≥ n/2`, `n > 2`, with `g = n - λ₁`, for every `m`:
`(n-1)² ∑_k δ(k) - ∑_{j<m} g^{j+1}/(n-1)^j = (n-1) g^{m+1} / ((n-1)^m (λ₁-1))`.
Subsumes the quadratic..quintic remainders. Elementary algebra; not Yau. -/
theorem zetaExcess_tsum_allorder_remainder {lam1 n : ℝ} (hn : 2 < n)
    (h_half : n / 2 ≤ lam1) (m : ℕ) :
    (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam1 n k
        - ∑ j ∈ Finset.range m, (n - lam1) ^ (j + 1) / (n - 1) ^ j
      = (n - 1) * (n - lam1) ^ (m + 1) / ((n - 1) ^ m * (lam1 - 1)) := by
  have hl : lam1 - 1 ≠ 0 := by linarith
  have hn1 : n - 1 ≠ 0 := by linarith
  induction m with
  | zero =>
    rw [zetaExcess_tsum_eq_gap hn h_half]
    simp only [Finset.range_zero, Finset.sum_empty, pow_zero, one_mul, zero_add, pow_one]
    field_simp; ring
  | succ m ih =>
    rw [Finset.sum_range_succ, ← sub_sub, ih]
    field_simp; ring

/-- All-order lower bound on `n/2 ≤ λ₁ ≤ n`, `n > 2`, with `g = n - λ₁`, for every `m`:
`∑_{j<m} g^{j+1}/(n-1)^j ≤ (n-1)² ∑_k δ(k)`. Bookkeeping only; it does not prove Yau. -/
theorem zetaExcess_tsum_allorder_lower {lam1 n : ℝ} (hn : 2 < n) (h_half : n / 2 ≤ lam1)
    (h_le : lam1 ≤ n) (m : ℕ) :
    ∑ j ∈ Finset.range m, (n - lam1) ^ (j + 1) / (n - 1) ^ j
      ≤ (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam1 n k := by
  have key := zetaExcess_tsum_allorder_remainder hn h_half m
  have h0 : 0 ≤ (n - 1) * (n - lam1) ^ (m + 1) / ((n - 1) ^ m * (lam1 - 1)) := by
    apply div_nonneg
    · exact mul_nonneg (by linarith) (pow_nonneg (by linarith) _)
    · exact mul_nonneg (pow_nonneg (by linarith) _) (by linarith)
  linarith

/-! ### Iteration 504: the all-order series sums exactly (geometric HasSum) -/

/-- On `n/2 ≤ λ₁ ≤ n`, `n > 2`, with `g = n - λ₁`, the full series converges and
`∑_{j≥0} g^{j+1}/(n-1)^j = (n-1)² ∑_k δ(k)`: the all-order remainder vanishes in the limit.
Elementary geometric series; it does not prove Yau. -/
theorem zetaExcess_tsum_geometric_hasSum {lam1 n : ℝ} (hn : 2 < n) (h_half : n / 2 ≤ lam1)
    (h_le : lam1 ≤ n) :
    HasSum (fun j : ℕ => (n - lam1) ^ (j + 1) / (n - 1) ^ j)
      ((n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam1 n k) := by
  have hl : lam1 - 1 ≠ 0 := by linarith
  have hn1 : n - 1 ≠ 0 := by linarith
  have hr0 : 0 ≤ (n - lam1) / (n - 1) := div_nonneg (by linarith) (by linarith)
  have hr1 : (n - lam1) / (n - 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have h := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (n - lam1)
  convert h using 1
  · funext j; rw [div_pow, pow_succ]; ring
  · rw [zetaExcess_tsum_eq_gap hn h_half]
    have hd : 1 - (n - lam1) / (n - 1) = (lam1 - 1) / (n - 1) := by field_simp; ring
    rw [hd]; field_simp

/-! ### Iteration 505: all-order rigidity (saturating any truncation forces λ₁ = n) -/

/-- On `n/2 ≤ λ₁ ≤ n`, `n > 2`, `g = n - λ₁`: if for some `m` the truncation
`∑_{j<m} g^{j+1}/(n-1)^j` already reaches `(n-1)² ∑_k δ(k)`, then `λ₁ = n`.
Conditional on the saturation hypothesis `h_sat`; it does not prove Yau. -/
theorem zetaExcess_tsum_allorder_rigidity {lam1 n : ℝ} (hn : 2 < n) (h_half : n / 2 ≤ lam1)
    (h_le : lam1 ≤ n) (m : ℕ)
    (h_sat : (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam1 n k
      ≤ ∑ j ∈ Finset.range m, (n - lam1) ^ (j + 1) / (n - 1) ^ j) :
    lam1 = n := by
  have key := zetaExcess_tsum_allorder_remainder hn h_half m
  have hl : 0 < lam1 - 1 := by linarith
  have hd : 0 < (n - 1) ^ m * (lam1 - 1) := mul_pos (pow_pos (by linarith) _) hl
  have hr : (n - 1) * (n - lam1) ^ (m + 1) / ((n - 1) ^ m * (lam1 - 1)) ≤ 0 := by linarith
  rw [div_nonpos_iff] at hr
  rcases hr with ⟨_, h2⟩ | ⟨h1, _⟩
  · linarith
  · have hp : (n - lam1) ^ (m + 1) ≤ 0 := by
      by_contra hc; push_neg at hc; nlinarith [mul_pos (by linarith : (0:ℝ) < n - 1) hc]
    have h0 : (n - lam1) ^ (m + 1) = 0 :=
      le_antisymm hp (pow_nonneg (by linarith) _)
    have := pow_eq_zero_iff (n := m + 1) (by omega) |>.mp h0
    linarith

/-! ### Iteration 506: geometric decay of the order-m remainder -/

/-- On `n/2 ≤ λ₁ ≤ n`, `n > 2`: the order-`m` remainder
`(n-1)² ∑_k δ(k) - ∑_{j<m} g^{j+1}/(n-1)^j` is at most `(n-1)² ∑_k δ(k) · (n/(2(n-1)))^m`,
a uniform geometric rate. Elementary; it does not prove Yau. -/
theorem zetaExcess_tsum_remainder_geometric_decay {lam1 n : ℝ} (hn : 2 < n)
    (h_half : n / 2 ≤ lam1) (h_le : lam1 ≤ n) (m : ℕ) :
    (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam1 n k
        - ∑ j ∈ Finset.range m, (n - lam1) ^ (j + 1) / (n - 1) ^ j
      ≤ (n - 1) ^ 2 * (∑' k : ℕ, zetaExcess lam1 n k) * (n / (2 * (n - 1))) ^ m := by
  rw [zetaExcess_tsum_allorder_remainder hn h_half m, zetaExcess_tsum_eq_gap hn h_half]
  have hl : 0 < lam1 - 1 := by linarith
  have hn1 : 0 < n - 1 := by linarith
  have e1 : (n - 1) * (n - lam1) ^ (m + 1) / ((n - 1) ^ m * (lam1 - 1))
      = (n - 1) * (n - lam1) / (lam1 - 1) * ((n - lam1) / (n - 1)) ^ m := by
    rw [div_pow]; field_simp; ring
  have e2 : (n - 1) ^ 2 * ((n - lam1) / ((lam1 - 1) * (n - 1)))
      = (n - 1) * (n - lam1) / (lam1 - 1) := by field_simp
  rw [e1, e2]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (mul_nonneg hn1.le (by linarith)) hl.le)
  apply pow_le_pow_left₀ (div_nonneg (by linarith) hn1.le)
  rw [div_le_div_iff₀ hn1 (by linarith)]
  nlinarith

/-! ### Iteration 507: exact one-step remainder recursion -/

/-- On `λ₁ ≥ n/2`, `n > 2`, with `R_m = (n-1)² ∑_k δ(k) - ∑_{j<m} g^{j+1}/(n-1)^j`:
`R_{m+1} = R_m · (n - λ₁)/(n - 1)` exactly. Elementary; it does not prove Yau. -/
theorem zetaExcess_tsum_remainder_step {lam1 n : ℝ} (hn : 2 < n)
    (h_half : n / 2 ≤ lam1) (m : ℕ) :
    (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam1 n k
        - ∑ j ∈ Finset.range (m + 1), (n - lam1) ^ (j + 1) / (n - 1) ^ j
      = ((n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam1 n k
          - ∑ j ∈ Finset.range m, (n - lam1) ^ (j + 1) / (n - 1) ^ j)
        * ((n - lam1) / (n - 1)) := by
  rw [zetaExcess_tsum_allorder_remainder hn h_half (m + 1),
    zetaExcess_tsum_allorder_remainder hn h_half m]
  have hl : lam1 - 1 ≠ 0 := by linarith
  have hn1 : n - 1 ≠ 0 := by linarith
  field_simp; ring

/-! ### Iteration 508: strict decrease of the order-m remainder -/

/-- On `n/2 ≤ λ₁ < n`, `n > 2`, the remainder
`R_m = (n-1)² ∑_k δ(k) - ∑_{j<m} g^{j+1}/(n-1)^j` strictly decreases: `R_{m+1} < R_m`.
Elementary; it does not prove Yau. -/
theorem zetaExcess_tsum_remainder_strict_decrease {lam1 n : ℝ} (hn : 2 < n)
    (h_half : n / 2 ≤ lam1) (h_lt : lam1 < n) (m : ℕ) :
    (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam1 n k
        - ∑ j ∈ Finset.range (m + 1), (n - lam1) ^ (j + 1) / (n - 1) ^ j
      < (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam1 n k
          - ∑ j ∈ Finset.range m, (n - lam1) ^ (j + 1) / (n - 1) ^ j := by
  rw [zetaExcess_tsum_remainder_step hn h_half m, zetaExcess_tsum_allorder_remainder hn h_half m]
  have hg : 0 < n - lam1 := by linarith
  have hl : 0 < lam1 - 1 := by linarith
  have hn1 : 0 < n - 1 := by linarith
  have hR : 0 < (n - 1) * (n - lam1) ^ (m + 1) / ((n - 1) ^ m * (lam1 - 1)) := by positivity
  have hr : (n - lam1) / (n - 1) < 1 := by rw [div_lt_one hn1]; linarith
  calc _ < (n - 1) * (n - lam1) ^ (m + 1) / ((n - 1) ^ m * (lam1 - 1)) * 1 :=
        mul_lt_mul_of_pos_left hr hR
    _ = _ := mul_one _

/-! ### Iteration 509: the order-m remainder is strictly antitone in m -/

/-- On `n/2 ≤ λ₁ < n`, `n > 2`, `m ↦ R_m` is `StrictAnti`, where
`R_m = (n-1)² ∑_k δ(k) - ∑_{j<m} g^{j+1}/(n-1)^j`. Elementary; it does not prove Yau. -/
theorem zetaExcess_tsum_remainder_strictAnti {lam1 n : ℝ} (hn : 2 < n)
    (h_half : n / 2 ≤ lam1) (h_lt : lam1 < n) :
    StrictAnti fun m : ℕ => (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam1 n k
        - ∑ j ∈ Finset.range m, (n - lam1) ^ (j + 1) / (n - 1) ^ j :=
  strictAnti_nat_of_succ_lt fun m => zetaExcess_tsum_remainder_strict_decrease hn h_half h_lt m

/-! ### Iteration 510: the order-m remainder tends to zero -/

/-- On `n/2 ≤ λ₁ ≤ n`, `n > 2`: `R_m → 0` as `m → ∞`, where
`R_m = (n-1)² ∑_k δ(k) - ∑_{j<m} g^{j+1}/(n-1)^j`. Elementary; it does not prove Yau. -/
theorem zetaExcess_tsum_remainder_tendsto_zero {lam1 n : ℝ} (hn : 2 < n)
    (h_half : n / 2 ≤ lam1) (h_le : lam1 ≤ n) :
    Filter.Tendsto (fun m : ℕ => (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam1 n k
        - ∑ j ∈ Finset.range m, (n - lam1) ^ (j + 1) / (n - 1) ^ j)
      Filter.atTop (nhds 0) := by
  have hl : 0 < lam1 - 1 := by linarith
  have hn1 : 0 < n - 1 := by linarith
  have e : ∀ m : ℕ, (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam1 n k
        - ∑ j ∈ Finset.range m, (n - lam1) ^ (j + 1) / (n - 1) ^ j
      = (n - 1) * (n - lam1) / (lam1 - 1) * ((n - lam1) / (n - 1)) ^ m := by
    intro m
    rw [zetaExcess_tsum_allorder_remainder hn h_half m, div_pow]
    field_simp; ring
  simp_rw [e]
  have hr0 : 0 ≤ (n - lam1) / (n - 1) := div_nonneg (by linarith) hn1.le
  have hr1 : (n - lam1) / (n - 1) < 1 := by rw [div_lt_one hn1]; linarith
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul
    ((n - 1) * (n - lam1) / (lam1 - 1))

/-! ### Iteration 511: vanishing of the order-m remainder is rigidity -/

/-- On `n/2 ≤ λ₁ ≤ n`, `n > 2`, for every `m`: `R_m = 0 ↔ λ₁ = n`, where
`R_m = (n-1)² ∑_k δ(k) - ∑_{j<m} g^{j+1}/(n-1)^j`. Elementary; it does not prove Yau:
showing `R_m = 0` for an actual minimal hypersurface is the open analytic input. -/
theorem zetaExcess_tsum_remainder_eq_zero_iff {lam1 n : ℝ} (hn : 2 < n)
    (h_half : n / 2 ≤ lam1) (h_le : lam1 ≤ n) (m : ℕ) :
    (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam1 n k
        - ∑ j ∈ Finset.range m, (n - lam1) ^ (j + 1) / (n - 1) ^ j = 0 ↔ lam1 = n := by
  rw [zetaExcess_tsum_allorder_remainder hn h_half m]
  have hl : 0 < lam1 - 1 := by linarith
  have hn1 : 0 < n - 1 := by linarith
  constructor
  · intro h
    rcases (div_eq_zero_iff.mp h) with h | h
    · rcases mul_eq_zero.mp h with h | h
      · linarith
      · linarith [pow_eq_zero_iff (n := m + 1) (Nat.succ_ne_zero m) |>.mp h]
    · exfalso; exact (by positivity : (n - 1) ^ m * (lam1 - 1) ≠ 0) h
  · intro h; subst h; simp

/-! ### Iteration 512: a λ₁-uniform denominator bound for the remainder -/

/-- On `n/2 ≤ λ₁ ≤ n`, `n > 2`: `R_m ≤ 2(n-1)(n-λ₁)^{m+1}/((n-1)^m (n-2))`, so the
denominator `λ₁ - 1` is replaced by the uniform `(n-2)/2`. Elementary; it does not prove Yau. -/
theorem zetaExcess_tsum_remainder_uniform_bound {lam1 n : ℝ} (hn : 2 < n)
    (h_half : n / 2 ≤ lam1) (h_le : lam1 ≤ n) (m : ℕ) :
    (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam1 n k
        - ∑ j ∈ Finset.range m, (n - lam1) ^ (j + 1) / (n - 1) ^ j
      ≤ 2 * (n - 1) * (n - lam1) ^ (m + 1) / ((n - 1) ^ m * (n - 2)) := by
  rw [zetaExcess_tsum_allorder_remainder hn h_half m]
  have hn1 : 0 < n - 1 := by linarith
  have hn2 : 0 < n - 2 := by linarith
  have hg : 0 ≤ (n - lam1) ^ (m + 1) := pow_nonneg (by linarith) _
  have hp : 0 < (n - 1) ^ m := pow_pos hn1 m
  rw [show 2 * (n - 1) * (n - lam1) ^ (m + 1) / ((n - 1) ^ m * (n - 2))
      = (n - 1) * (n - lam1) ^ (m + 1) / ((n - 1) ^ m * ((n - 2) / 2)) by
    field_simp]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_left (by linarith) hp.le

/-! ### Iteration 513: a matching lower bound for the remainder -/

/-- On `n/2 ≤ λ₁ ≤ n`, `n > 2`: `(n-λ₁)^{m+1}/(n-1)^m ≤ R_m`, since `λ₁ - 1 ≤ n - 1`.
Together with iteration 512 this sandwiches `R_m`. Elementary; it does not prove Yau. -/
theorem zetaExcess_tsum_remainder_lower_bound {lam1 n : ℝ} (hn : 2 < n)
    (h_half : n / 2 ≤ lam1) (h_le : lam1 ≤ n) (m : ℕ) :
    (n - lam1) ^ (m + 1) / (n - 1) ^ m
      ≤ (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam1 n k
        - ∑ j ∈ Finset.range m, (n - lam1) ^ (j + 1) / (n - 1) ^ j := by
  rw [zetaExcess_tsum_allorder_remainder hn h_half m]
  have hl : 0 < lam1 - 1 := by linarith
  have hn1 : 0 < n - 1 := by linarith
  have hg : 0 ≤ (n - lam1) ^ (m + 1) := pow_nonneg (by linarith) _
  have hp : 0 < (n - 1) ^ m := pow_pos hn1 m
  rw [div_le_div_iff₀ hp (by positivity)]
  have : (n - lam1) ^ (m + 1) * ((n - 1) ^ m * (lam1 - 1))
      ≤ (n - lam1) ^ (m + 1) * ((n - 1) ^ m * (n - 1)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hp.le) hg
  nlinarith [this]

/-! ### Iteration 514: exact remainder-to-lower-bound ratio -/

/-- On `λ₁ ≥ n/2`, `n > 2`: `(λ₁ - 1) R_m = (n - 1) (n-λ₁)^{m+1}/(n-1)^m`, so
`R_m / lower = (n-1)/(λ₁-1)`, independent of `m`. Elementary; it does not prove Yau. -/
theorem zetaExcess_tsum_remainder_ratio {lam1 n : ℝ} (hn : 2 < n)
    (h_half : n / 2 ≤ lam1) (m : ℕ) :
    (lam1 - 1) * ((n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam1 n k
        - ∑ j ∈ Finset.range m, (n - lam1) ^ (j + 1) / (n - 1) ^ j)
      = (n - 1) * ((n - lam1) ^ (m + 1) / (n - 1) ^ m) := by
  rw [zetaExcess_tsum_allorder_remainder hn h_half m]
  have hl : lam1 - 1 ≠ 0 := by linarith
  have hp : (n - 1) ^ m ≠ 0 := pow_ne_zero _ (by linarith)
  field_simp

/-! ### Iteration 515: exact remainder-minus-lower-bound gap -/

/-- With `L_m = (n-λ₁)^{m+1}/(n-1)^m`: `(λ₁-1)(R_m - L_m) = (n-λ₁) L_m` for `λ₁ ≥ n/2`, `n > 2`.
Elementary; it does not prove Yau. -/
theorem zetaExcess_tsum_remainder_sub_lower {lam1 n : ℝ} (hn : 2 < n)
    (h_half : n / 2 ≤ lam1) (m : ℕ) :
    (lam1 - 1) * ((n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam1 n k
        - ∑ j ∈ Finset.range m, (n - lam1) ^ (j + 1) / (n - 1) ^ j
        - (n - lam1) ^ (m + 1) / (n - 1) ^ m)
      = (n - lam1) * ((n - lam1) ^ (m + 1) / (n - 1) ^ m) := by
  linear_combination zetaExcess_tsum_remainder_ratio hn h_half m

/-- The lower bound `L_m ≤ R_m` is attained iff `λ₁ = n`. Elementary; it does not prove Yau. -/
theorem zetaExcess_tsum_remainder_eq_lower_iff {lam1 n : ℝ} (hn : 2 < n)
    (h_half : n / 2 ≤ lam1) (m : ℕ) :
    (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam1 n k
        - ∑ j ∈ Finset.range m, (n - lam1) ^ (j + 1) / (n - 1) ^ j
        = (n - lam1) ^ (m + 1) / (n - 1) ^ m ↔ lam1 = n := by
  have h := zetaExcess_tsum_remainder_sub_lower hn h_half m
  constructor
  · intro he
    rw [he, sub_self, mul_zero] at h
    have hp : (n - 1) ^ m ≠ 0 := pow_ne_zero _ (by linarith)
    have : (n - lam1) ^ (m + 2) = 0 := by
      field_simp at h
      linear_combination -h
    linarith [pow_eq_zero_iff (n := m + 2) (a := n - lam1) (by omega) |>.mp this]
  · rintro rfl
    have hl : lam1 - 1 ≠ 0 := by linarith
    rw [sub_self] at h ⊢
    rw [zero_mul] at h
    linarith [(mul_eq_zero.mp h).resolve_left hl]

/-! ### Iteration 516: equality case of the uniform upper bound -/

/-- The uniform upper bound `R_m ≤ 2(n-1)(n-λ₁)^{m+1}/((n-1)^m (n-2))` (iteration 512) is
attained iff `λ₁ = n/2` or `λ₁ = n`, i.e. only at the endpoints of the window.
Elementary; it does not prove Yau. -/
theorem zetaExcess_tsum_remainder_eq_uniform_iff {lam1 n : ℝ} (hn : 2 < n)
    (h_half : n / 2 ≤ lam1) (m : ℕ) :
    (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam1 n k
        - ∑ j ∈ Finset.range m, (n - lam1) ^ (j + 1) / (n - 1) ^ j
        = 2 * (n - 1) * (n - lam1) ^ (m + 1) / ((n - 1) ^ m * (n - 2))
      ↔ lam1 = n / 2 ∨ lam1 = n := by
  rw [zetaExcess_tsum_allorder_remainder hn h_half m]
  have hl : 0 < lam1 - 1 := by linarith
  have hn1 : 0 < n - 1 := by linarith
  have hn2 : 0 < n - 2 := by linarith
  have hp : 0 < (n - 1) ^ m := pow_pos hn1 m
  rw [div_eq_div_iff (by positivity) (by positivity)]
  constructor
  · intro he
    have h2 : (n - 1) * (n - 1) ^ m * (n - lam1) ^ (m + 1) * (n - 2 * lam1) = 0 := by
      linear_combination he
    rcases mul_eq_zero.mp h2 with h3 | h3
    · right
      have h4 := (mul_eq_zero.mp h3).resolve_left (by positivity)
      linarith [pow_eq_zero_iff (n := m + 1) (a := n - lam1) (by omega) |>.mp h4]
    · left; linarith
  · rintro (h | h)
    · rw [h]; ring
    · rw [h, sub_self, zero_pow (by omega)]; ring

/-! ### Iteration 517: the all-order remainder is antitone in `λ₁` on the window -/

/-- For `n > 2` and `n/2 ≤ λ ≤ μ ≤ n`, the all-order remainder satisfies `R_m(μ) ≤ R_m(λ)`:
moving `λ₁` towards `n` can only shrink it. Elementary; it does not prove Yau. -/
theorem zetaExcess_tsum_remainder_antitone {lam mu n : ℝ} (hn : 2 < n)
    (h_half : n / 2 ≤ lam) (hlm : lam ≤ mu) (hmu : mu ≤ n) (m : ℕ) :
    (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess mu n k
        - ∑ j ∈ Finset.range m, (n - mu) ^ (j + 1) / (n - 1) ^ j
      ≤ (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam n k
        - ∑ j ∈ Finset.range m, (n - lam) ^ (j + 1) / (n - 1) ^ j := by
  rw [zetaExcess_tsum_allorder_remainder hn (h_half.trans hlm) m,
    zetaExcess_tsum_allorder_remainder hn h_half m]
  have hl : 0 < lam - 1 := by linarith
  have hn1 : 0 < n - 1 := by linarith
  have hp : 0 < (n - 1) ^ m := pow_pos hn1 m
  have hg : (n - mu) ^ (m + 1) ≤ (n - lam) ^ (m + 1) :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have hc : 0 ≤ (n - lam) ^ (m + 1) := pow_nonneg (by linarith) _
  apply div_le_div₀ (mul_nonneg hn1.le hc) (mul_le_mul_of_nonneg_left hg hn1.le)
    (by positivity)
  exact mul_le_mul_of_nonneg_left (by linarith) hp.le

/-! ### Iteration 518: strict antitonicity of the remainder in `λ₁` on the window -/

/-- For `n > 2` and `n/2 ≤ λ < μ ≤ n`, the all-order remainder satisfies `R_m(μ) < R_m(λ)`.
Elementary; it does not prove Yau. -/
theorem zetaExcess_tsum_remainder_strictAnti_lam {lam mu n : ℝ} (hn : 2 < n)
    (h_half : n / 2 ≤ lam) (hlm : lam < mu) (hmu : mu ≤ n) (m : ℕ) :
    (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess mu n k
        - ∑ j ∈ Finset.range m, (n - mu) ^ (j + 1) / (n - 1) ^ j
      < (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam n k
        - ∑ j ∈ Finset.range m, (n - lam) ^ (j + 1) / (n - 1) ^ j := by
  rw [zetaExcess_tsum_allorder_remainder hn (h_half.trans hlm.le) m,
    zetaExcess_tsum_allorder_remainder hn h_half m]
  have hl : 0 < lam - 1 := by linarith
  have hn1 : 0 < n - 1 := by linarith
  have hp : 0 < (n - 1) ^ m := pow_pos hn1 m
  have hg : (n - mu) ^ (m + 1) < (n - lam) ^ (m + 1) :=
    pow_lt_pow_left₀ (by linarith) (by linarith) (by omega)
  have hc : 0 ≤ (n - mu) ^ (m + 1) := pow_nonneg (by linarith) _
  calc (n - 1) * (n - mu) ^ (m + 1) / ((n - 1) ^ m * (mu - 1))
      ≤ (n - 1) * (n - mu) ^ (m + 1) / ((n - 1) ^ m * (lam - 1)) :=
        div_le_div_of_nonneg_left (mul_nonneg hn1.le hc) (by positivity)
          (mul_le_mul_of_nonneg_left (by linarith) hp.le)
    _ < (n - 1) * (n - lam) ^ (m + 1) / ((n - 1) ^ m * (lam - 1)) :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hg hn1) (by positivity)

/-! ### Iteration 519: the remainder determines `λ₁` on the window -/

/-- For `n > 2` and `λ, μ ∈ [n/2, n]`, equal all-order remainders `R_m(λ) = R_m(μ)` force
`λ = μ`. Elementary; it does not prove Yau. -/
theorem zetaExcess_tsum_remainder_inj_lam {lam mu n : ℝ} (hn : 2 < n)
    (hl : n / 2 ≤ lam) (hl' : lam ≤ n) (hm : n / 2 ≤ mu) (hm' : mu ≤ n) (m : ℕ)
    (h : (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam n k
        - ∑ j ∈ Finset.range m, (n - lam) ^ (j + 1) / (n - 1) ^ j
      = (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess mu n k
        - ∑ j ∈ Finset.range m, (n - mu) ^ (j + 1) / (n - 1) ^ j) :
    lam = mu := by
  rcases lt_trichotomy lam mu with hlt | heq | hgt
  · exact absurd h (zetaExcess_tsum_remainder_strictAnti_lam hn hl hlt hm' m).ne'
  · exact heq
  · exact absurd h (zetaExcess_tsum_remainder_strictAnti_lam hn hm hgt hl' m).ne

/-! ### Iteration 520: the remainder is strictly antitone on the window -/

/-- For `n > 2`, `λ ↦ R_m(λ)` is `StrictAntiOn` the window `[n/2, n]`. Elementary; it does not
prove Yau. -/
theorem zetaExcess_tsum_remainder_strictAntiOn {n : ℝ} (hn : 2 < n) (m : ℕ) :
    StrictAntiOn (fun lam : ℝ => (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam n k
        - ∑ j ∈ Finset.range m, (n - lam) ^ (j + 1) / (n - 1) ^ j) (Set.Icc (n / 2) n) :=
  fun _ ha _ hb hab => zetaExcess_tsum_remainder_strictAnti_lam hn ha.1 hab hb.2 m

/-- For `n > 2` and `λ, μ ∈ [n/2, n]`, `R_m(λ) < R_m(μ) ↔ μ < λ`: the remainder order reflects
the eigenvalue order. Elementary; it does not prove Yau. -/
theorem zetaExcess_tsum_remainder_lt_iff {lam mu n : ℝ} (hn : 2 < n)
    (hl : n / 2 ≤ lam) (hl' : lam ≤ n) (hm : n / 2 ≤ mu) (hm' : mu ≤ n) (m : ℕ) :
    (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam n k
        - ∑ j ∈ Finset.range m, (n - lam) ^ (j + 1) / (n - 1) ^ j
      < (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess mu n k
        - ∑ j ∈ Finset.range m, (n - mu) ^ (j + 1) / (n - 1) ^ j ↔ mu < lam := by
  constructor
  · intro h
    by_contra hle
    rcases (not_lt.mp hle).lt_or_eq with hlt | heq
    · exact absurd h (zetaExcess_tsum_remainder_strictAnti_lam hn hl hlt hm' m).not_gt
    · subst heq; exact lt_irrefl _ h
  · intro h
    exact zetaExcess_tsum_remainder_strictAnti_lam hn hm h hl' m

/-! ### Iteration 521: non-strict order reflection of the remainder -/

/-- For `n > 2` and `λ, μ ∈ [n/2, n]`, `R_m(λ) ≤ R_m(μ) ↔ μ ≤ λ`. Elementary; it does not
prove Yau. -/
theorem zetaExcess_tsum_remainder_le_iff {lam mu n : ℝ} (hn : 2 < n)
    (hl : n / 2 ≤ lam) (hl' : lam ≤ n) (hm : n / 2 ≤ mu) (hm' : mu ≤ n) (m : ℕ) :
    (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam n k
        - ∑ j ∈ Finset.range m, (n - lam) ^ (j + 1) / (n - 1) ^ j
      ≤ (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess mu n k
        - ∑ j ∈ Finset.range m, (n - mu) ^ (j + 1) / (n - 1) ^ j ↔ mu ≤ lam :=
  (zetaExcess_tsum_remainder_strictAntiOn hn m).le_iff_ge ⟨hl, hl'⟩ ⟨hm, hm'⟩

/-! ### Iteration 522: the remainder is injective on the window -/

/-- For `n > 2`, `λ ↦ R_m(λ)` is `Set.InjOn` the window `[n/2, n]`. Elementary; it does not
prove Yau. -/
theorem zetaExcess_tsum_remainder_injOn {n : ℝ} (hn : 2 < n) (m : ℕ) :
    Set.InjOn (fun lam : ℝ => (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam n k
        - ∑ j ∈ Finset.range m, (n - lam) ^ (j + 1) / (n - 1) ^ j) (Set.Icc (n / 2) n) :=
  (zetaExcess_tsum_remainder_strictAntiOn hn m).injOn

/-! ### Iteration 523: the remainder is maximal at the window's left endpoint -/

/-- For `n > 2` and `λ ∈ [n/2, n]`, `R_m(λ) ≤ R_m(n/2)`: the left endpoint `n/2` maximizes the
all-order remainder on the window. Elementary; it does not prove Yau. -/
theorem zetaExcess_tsum_remainder_le_half {lam n : ℝ} (hn : 2 < n)
    (hl : n / 2 ≤ lam) (hl' : lam ≤ n) (m : ℕ) :
    (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam n k
        - ∑ j ∈ Finset.range m, (n - lam) ^ (j + 1) / (n - 1) ^ j
      ≤ (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess (n / 2) n k
        - ∑ j ∈ Finset.range m, (n - n / 2) ^ (j + 1) / (n - 1) ^ j :=
  (zetaExcess_tsum_remainder_le_iff hn hl hl' le_rfl (by linarith) m).2 hl

/-! ### Iteration 524: strict maximality of the remainder at `n/2` -/

/-- For `n > 2` and `λ ∈ (n/2, n]`, `R_m(λ) < R_m(n/2)`: the left endpoint is the unique
maximizer of the all-order remainder on the window. Elementary; it does not prove Yau. -/
theorem zetaExcess_tsum_remainder_lt_half {lam n : ℝ} (hn : 2 < n)
    (hl : n / 2 < lam) (hl' : lam ≤ n) (m : ℕ) :
    (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam n k
        - ∑ j ∈ Finset.range m, (n - lam) ^ (j + 1) / (n - 1) ^ j
      < (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess (n / 2) n k
        - ∑ j ∈ Finset.range m, (n - n / 2) ^ (j + 1) / (n - 1) ^ j :=
  (zetaExcess_tsum_remainder_lt_iff hn hl.le hl' le_rfl (by linarith) m).2 hl

/-! ### Iteration 525: the remainder is minimal at the window's right endpoint `n` -/

/-- For `n > 2` and `λ ∈ [n/2, n]`, `R_m(n) ≤ R_m(λ)`: the Yau value `λ₁ = n` minimizes the
all-order remainder on the window. Elementary; it does not prove Yau. -/
theorem zetaExcess_tsum_remainder_ge_right {lam n : ℝ} (hn : 2 < n)
    (hl : n / 2 ≤ lam) (hl' : lam ≤ n) (m : ℕ) :
    (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess n n k
        - ∑ j ∈ Finset.range m, (n - n) ^ (j + 1) / (n - 1) ^ j
      ≤ (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam n k
        - ∑ j ∈ Finset.range m, (n - lam) ^ (j + 1) / (n - 1) ^ j :=
  (zetaExcess_tsum_remainder_le_iff hn (by linarith) le_rfl hl hl' m).2 hl'

/-- For `n > 2` and `λ ∈ [n/2, n)`, `R_m(n) < R_m(λ)`: `λ₁ = n` is the unique minimizer of the
all-order remainder on the window. Elementary; it does not prove Yau. -/
theorem zetaExcess_tsum_remainder_gt_right {lam n : ℝ} (hn : 2 < n)
    (hl : n / 2 ≤ lam) (hl' : lam < n) (m : ℕ) :
    (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess n n k
        - ∑ j ∈ Finset.range m, (n - n) ^ (j + 1) / (n - 1) ^ j
      < (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam n k
        - ∑ j ∈ Finset.range m, (n - lam) ^ (j + 1) / (n - 1) ^ j :=
  (zetaExcess_tsum_remainder_lt_iff hn (by linarith) le_rfl hl hl'.le m).2 hl'

/-! ### Iteration 526: the remainder is bracketed by its endpoint values -/

/-- For `n > 2` and `λ ∈ [n/2, n]`, `R_m(λ) ∈ [R_m(n), R_m(n/2)]`: the all-order remainder on
the window lies between its values at the Yau point and at the left endpoint.
Elementary; it does not prove Yau. -/
theorem zetaExcess_tsum_remainder_mem_Icc {lam n : ℝ} (hn : 2 < n)
    (hl : n / 2 ≤ lam) (hl' : lam ≤ n) (m : ℕ) :
    (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam n k
        - ∑ j ∈ Finset.range m, (n - lam) ^ (j + 1) / (n - 1) ^ j
      ∈ Set.Icc
        ((n - 1) ^ 2 * ∑' k : ℕ, zetaExcess n n k
          - ∑ j ∈ Finset.range m, (n - n) ^ (j + 1) / (n - 1) ^ j)
        ((n - 1) ^ 2 * ∑' k : ℕ, zetaExcess (n / 2) n k
          - ∑ j ∈ Finset.range m, (n - n / 2) ^ (j + 1) / (n - 1) ^ j) :=
  ⟨zetaExcess_tsum_remainder_ge_right hn hl hl' m, zetaExcess_tsum_remainder_le_half hn hl hl' m⟩

/-! ### Iteration 527: strict bracketing on the open window -/

/-- For `n > 2` and `λ ∈ (n/2, n)`, `R_m(λ) ∈ (R_m(n), R_m(n/2))`: on the open window the
all-order remainder lies strictly between its endpoint values.
Elementary; it does not prove Yau. -/
theorem zetaExcess_tsum_remainder_mem_Ioo {lam n : ℝ} (hn : 2 < n)
    (hl : n / 2 < lam) (hl' : lam < n) (m : ℕ) :
    (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam n k
        - ∑ j ∈ Finset.range m, (n - lam) ^ (j + 1) / (n - 1) ^ j
      ∈ Set.Ioo
        ((n - 1) ^ 2 * ∑' k : ℕ, zetaExcess n n k
          - ∑ j ∈ Finset.range m, (n - n) ^ (j + 1) / (n - 1) ^ j)
        ((n - 1) ^ 2 * ∑' k : ℕ, zetaExcess (n / 2) n k
          - ∑ j ∈ Finset.range m, (n - n / 2) ^ (j + 1) / (n - 1) ^ j) :=
  ⟨zetaExcess_tsum_remainder_gt_right hn hl.le hl' m,
    zetaExcess_tsum_remainder_lt_half hn hl hl'.le m⟩

/-! ### Iteration 528: the remainder maps the window into its endpoint interval -/

/-- For `n > 2`, `λ ↦ R_m(λ)` maps `[n/2, n]` into `[R_m(n), R_m(n/2)]`.
Elementary; it does not prove Yau. -/
theorem zetaExcess_tsum_remainder_mapsTo_Icc {n : ℝ} (hn : 2 < n) (m : ℕ) :
    Set.MapsTo (fun lam : ℝ => (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam n k
        - ∑ j ∈ Finset.range m, (n - lam) ^ (j + 1) / (n - 1) ^ j)
      (Set.Icc (n / 2) n) (Set.Icc
        ((n - 1) ^ 2 * ∑' k : ℕ, zetaExcess n n k
          - ∑ j ∈ Finset.range m, (n - n) ^ (j + 1) / (n - 1) ^ j)
        ((n - 1) ^ 2 * ∑' k : ℕ, zetaExcess (n / 2) n k
          - ∑ j ∈ Finset.range m, (n - n / 2) ^ (j + 1) / (n - 1) ^ j)) :=
  fun _ h => zetaExcess_tsum_remainder_mem_Icc hn h.1 h.2 m

/-- For `n > 2`, `λ ↦ R_m(λ)` maps `(n/2, n)` into `(R_m(n), R_m(n/2))`.
Elementary; it does not prove Yau. -/
theorem zetaExcess_tsum_remainder_mapsTo_Ioo {n : ℝ} (hn : 2 < n) (m : ℕ) :
    Set.MapsTo (fun lam : ℝ => (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam n k
        - ∑ j ∈ Finset.range m, (n - lam) ^ (j + 1) / (n - 1) ^ j)
      (Set.Ioo (n / 2) n) (Set.Ioo
        ((n - 1) ^ 2 * ∑' k : ℕ, zetaExcess n n k
          - ∑ j ∈ Finset.range m, (n - n) ^ (j + 1) / (n - 1) ^ j)
        ((n - 1) ^ 2 * ∑' k : ℕ, zetaExcess (n / 2) n k
          - ∑ j ∈ Finset.range m, (n - n / 2) ^ (j + 1) / (n - 1) ^ j)) :=
  fun _ h => zetaExcess_tsum_remainder_mem_Ioo hn h.1 h.2 m

/-! ### Iteration 529: remainder rigidity at the Yau point -/

/-- For `n > 2` and `λ ∈ [n/2, n]`, `R_m(λ) = R_m(n) ↔ λ = n`: the all-order remainder attains
its minimum value only at the Yau point. Elementary; it does not prove Yau. -/
theorem zetaExcess_tsum_remainder_eq_right_iff {lam n : ℝ} (hn : 2 < n)
    (hl : n / 2 ≤ lam) (hl' : lam ≤ n) (m : ℕ) :
    (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam n k
        - ∑ j ∈ Finset.range m, (n - lam) ^ (j + 1) / (n - 1) ^ j
      = (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess n n k
          - ∑ j ∈ Finset.range m, (n - n) ^ (j + 1) / (n - 1) ^ j ↔ lam = n := by
  refine ⟨fun h => zetaExcess_tsum_remainder_injOn hn m ⟨hl, hl'⟩ ⟨by linarith, le_rfl⟩ h,
    fun h => by rw [h]⟩

/-- For `n > 2` and `λ ∈ [n/2, n]`, `R_m(λ) = R_m(n/2) ↔ λ = n/2`: the maximum value of the
all-order remainder is attained only at the left endpoint. Elementary; it does not prove Yau. -/
theorem zetaExcess_tsum_remainder_eq_half_iff {lam n : ℝ} (hn : 2 < n)
    (hl : n / 2 ≤ lam) (hl' : lam ≤ n) (m : ℕ) :
    (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam n k
        - ∑ j ∈ Finset.range m, (n - lam) ^ (j + 1) / (n - 1) ^ j
      = (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess (n / 2) n k
          - ∑ j ∈ Finset.range m, (n - n / 2) ^ (j + 1) / (n - 1) ^ j ↔ lam = n / 2 := by
  refine ⟨fun h => zetaExcess_tsum_remainder_injOn hn m ⟨hl, hl'⟩ ⟨le_rfl, by linarith⟩ h,
    fun h => by rw [h]⟩

/-! ### Iteration 534: the Yau-point remainder vanishes; strict positivity off it -/

/-- The all-order remainder at the Yau point is zero: `R_m(n) = 0` for every `m`, since
`δ_n(k) = 0` and `(n - n)^{j+1} = 0`. Elementary; it does not prove Yau. -/
theorem zetaExcess_tsum_remainder_at_right (n : ℝ) (m : ℕ) :
    (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess n n k
        - ∑ j ∈ Finset.range m, (n - n) ^ (j + 1) / (n - 1) ^ j = 0 := by
  simp [zeta_excess_eq_zero_of_eq]

/-- For `n > 2` and `λ ∈ [n/2, n)`, `0 < R_m(λ)`: the remainder is strictly positive away
from the Yau point. Elementary; it does not prove Yau. -/
theorem zetaExcess_tsum_remainder_pos {lam n : ℝ} (hn : 2 < n)
    (hl : n / 2 ≤ lam) (hl' : lam < n) (m : ℕ) :
    0 < (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam n k
        - ∑ j ∈ Finset.range m, (n - lam) ^ (j + 1) / (n - 1) ^ j := by
  have h := zetaExcess_tsum_remainder_gt_right hn hl hl' m
  rwa [zetaExcess_tsum_remainder_at_right] at h

/-! ### Iteration 535: nonnegativity and a positivity criterion for the remainder -/

/-- For `n > 2` and `λ ∈ [n/2, n]`, `0 ≤ R_m(λ)`. Elementary; it does not prove Yau. -/
theorem zetaExcess_tsum_remainder_nonneg {lam n : ℝ} (hn : 2 < n)
    (hl : n / 2 ≤ lam) (hl' : lam ≤ n) (m : ℕ) :
    0 ≤ (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam n k
        - ∑ j ∈ Finset.range m, (n - lam) ^ (j + 1) / (n - 1) ^ j := by
  have h := zetaExcess_tsum_remainder_ge_right hn hl hl' m
  rwa [zetaExcess_tsum_remainder_at_right] at h

/-- For `n > 2` and `λ ∈ [n/2, n]`, `0 < R_m(λ) ↔ λ < n`: positivity of the remainder detects
exactly the Yau gap. Restates the gap; it does not prove Yau. -/
theorem zetaExcess_tsum_remainder_pos_iff {lam n : ℝ} (hn : 2 < n)
    (hl : n / 2 ≤ lam) (hl' : lam ≤ n) (m : ℕ) :
    0 < (n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam n k
        - ∑ j ∈ Finset.range m, (n - lam) ^ (j + 1) / (n - 1) ^ j ↔ lam < n := by
  refine ⟨fun h => lt_of_le_of_ne hl' fun he => ?_,
    fun h => zetaExcess_tsum_remainder_pos hn hl h m⟩
  subst he
  rw [zetaExcess_tsum_remainder_at_right] at h
  exact lt_irrefl _ h

/-! ### Iteration 536: recovering λ₁ from consecutive remainders -/

/-- For `n > 2` and `n/2 ≤ λ < n`, `λ = n - (n-1) R_{m+1}/R_m`: two consecutive remainders
determine the eigenvalue. Elementary; it does not prove Yau. -/
theorem zetaExcess_tsum_remainder_recover_lam {lam n : ℝ} (hn : 2 < n)
    (hl : n / 2 ≤ lam) (hl' : lam < n) (m : ℕ) :
    lam = n - (n - 1) * ((n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam n k
        - ∑ j ∈ Finset.range (m + 1), (n - lam) ^ (j + 1) / (n - 1) ^ j)
      / ((n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam n k
        - ∑ j ∈ Finset.range m, (n - lam) ^ (j + 1) / (n - 1) ^ j) := by
  have hp := zetaExcess_tsum_remainder_pos hn hl hl' m
  rw [zetaExcess_tsum_remainder_step hn hl m]
  have hn1 : n - 1 ≠ 0 := by linarith
  field_simp
  ring

/-! ### Iteration 537: remainders form a geometric sequence -/

/-- For `n > 2` and `n/2 ≤ λ`, the remainders satisfy `R_{m+1}^2 = R_m R_{m+2}`
(log-linearity in `m`). Elementary algebra; it does not prove Yau. -/
theorem zetaExcess_tsum_remainder_sq_eq_mul {lam n : ℝ} (hn : 2 < n)
    (hl : n / 2 ≤ lam) (m : ℕ) :
    ((n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam n k
        - ∑ j ∈ Finset.range (m + 1), (n - lam) ^ (j + 1) / (n - 1) ^ j) ^ 2
      = ((n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam n k
          - ∑ j ∈ Finset.range m, (n - lam) ^ (j + 1) / (n - 1) ^ j)
        * ((n - 1) ^ 2 * ∑' k : ℕ, zetaExcess lam n k
          - ∑ j ∈ Finset.range (m + 2), (n - lam) ^ (j + 1) / (n - 1) ^ j) := by
  rw [zetaExcess_tsum_allorder_remainder hn hl (m + 1), zetaExcess_tsum_allorder_remainder hn hl m,
    zetaExcess_tsum_allorder_remainder hn hl (m + 2)]
  have hl1 : lam - 1 ≠ 0 := by linarith
  have hn1 : n - 1 ≠ 0 := by linarith
  field_simp
  ring

/-! ### Iteration 538: multi-step shift of the remainders -/

/-- For `n > 2` and `n/2 ≤ λ`, the remainders satisfy the `k`-step shift law
`(n-1)^k R_{m+k} = (n-λ)^k R_m`. Elementary algebra; it does not prove Yau. -/
theorem zetaExcess_tsum_remainder_shift {lam n : ℝ} (hn : 2 < n)
    (hl : n / 2 ≤ lam) (m k : ℕ) :
    (n - 1) ^ k * ((n - 1) ^ 2 * ∑' i : ℕ, zetaExcess lam n i
        - ∑ j ∈ Finset.range (m + k), (n - lam) ^ (j + 1) / (n - 1) ^ j)
      = (n - lam) ^ k * ((n - 1) ^ 2 * ∑' i : ℕ, zetaExcess lam n i
          - ∑ j ∈ Finset.range m, (n - lam) ^ (j + 1) / (n - 1) ^ j) := by
  rw [zetaExcess_tsum_allorder_remainder hn hl (m + k), zetaExcess_tsum_allorder_remainder hn hl m]
  have hl1 : lam - 1 ≠ 0 := by linarith
  have hn1 : n - 1 ≠ 0 := by linarith
  field_simp
  ring

/-! ### Iteration 539: product law for remainders with equal index sums -/

/-- For `n > 2` and `n/2 ≤ λ`, if `a + b = c + d` then `R_a R_b = R_c R_d`
(generalizing `R_{m+1}^2 = R_m R_{m+2}`). Elementary algebra; it does not prove Yau. -/
theorem zetaExcess_tsum_remainder_mul_eq_of_add_eq {lam n : ℝ} (hn : 2 < n)
    (hl : n / 2 ≤ lam) {a b c d : ℕ} (h : a + b = c + d) :
    ((n - 1) ^ 2 * ∑' i : ℕ, zetaExcess lam n i
        - ∑ j ∈ Finset.range a, (n - lam) ^ (j + 1) / (n - 1) ^ j)
      * ((n - 1) ^ 2 * ∑' i : ℕ, zetaExcess lam n i
        - ∑ j ∈ Finset.range b, (n - lam) ^ (j + 1) / (n - 1) ^ j)
      = ((n - 1) ^ 2 * ∑' i : ℕ, zetaExcess lam n i
        - ∑ j ∈ Finset.range c, (n - lam) ^ (j + 1) / (n - 1) ^ j)
      * ((n - 1) ^ 2 * ∑' i : ℕ, zetaExcess lam n i
        - ∑ j ∈ Finset.range d, (n - lam) ^ (j + 1) / (n - 1) ^ j) := by
  rw [zetaExcess_tsum_allorder_remainder hn hl a, zetaExcess_tsum_allorder_remainder hn hl b,
    zetaExcess_tsum_allorder_remainder hn hl c, zetaExcess_tsum_allorder_remainder hn hl d]
  have hl1 : lam - 1 ≠ 0 := by linarith
  have hn1 : n - 1 ≠ 0 := by linarith
  have e1 : (n - lam) ^ (a + 1) * (n - lam) ^ (b + 1)
      = (n - lam) ^ (c + 1) * (n - lam) ^ (d + 1) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have e2 : (n - 1) ^ a * (n - 1) ^ b = (n - 1) ^ c * (n - 1) ^ d := by
    rw [← pow_add, ← pow_add, h]
  rw [div_mul_div_comm, div_mul_div_comm]
  rw [show (n - 1) * (n - lam) ^ (a + 1) * ((n - 1) * (n - lam) ^ (b + 1))
      = (n - 1) ^ 2 * ((n - lam) ^ (a + 1) * (n - lam) ^ (b + 1)) by ring,
    show (n - 1) ^ a * (lam - 1) * ((n - 1) ^ b * (lam - 1))
      = (n - 1) ^ a * (n - 1) ^ b * (lam - 1) ^ 2 by ring, e1, e2]
  ring

/-! ### Iteration 540: the remainders `R_m` are summable, with closed-form total -/

/-- For `n > 2` and `n/2 ≤ λ ≤ n`, the all-order remainders `R_m` form a geometric series
with ratio `(n-λ)/(n-1) ∈ [0,1)`, and `∑ₘ R_m = (n-1)²(n-λ)/(λ-1)²`.
Elementary algebra; it does not prove Yau. -/
theorem zetaExcess_tsum_remainder_hasSum {lam n : ℝ} (hn : 2 < n)
    (hl : n / 2 ≤ lam) (hle : lam ≤ n) :
    HasSum (fun m : ℕ => (n - 1) ^ 2 * ∑' i : ℕ, zetaExcess lam n i
        - ∑ j ∈ Finset.range m, (n - lam) ^ (j + 1) / (n - 1) ^ j)
      ((n - 1) ^ 2 * (n - lam) / (lam - 1) ^ 2) := by
  have hl1 : 0 < lam - 1 := by linarith
  have hn1 : 0 < n - 1 := by linarith
  set q := (n - lam) / (n - 1) with hq
  have hq0 : 0 ≤ q := div_nonneg (by linarith) hn1.le
  have hq1 : q < 1 := by rw [hq, div_lt_one hn1]; linarith
  have hfun : (fun m : ℕ => (n - 1) ^ 2 * ∑' i : ℕ, zetaExcess lam n i
        - ∑ j ∈ Finset.range m, (n - lam) ^ (j + 1) / (n - 1) ^ j)
      = fun m : ℕ => (n - 1) * (n - lam) / (lam - 1) * q ^ m := by
    funext m
    rw [zetaExcess_tsum_allorder_remainder hn hl m, hq, div_pow]
    field_simp
    ring
  rw [hfun]
  have h := (hasSum_geometric_of_lt_one hq0 hq1).mul_left ((n - 1) * (n - lam) / (lam - 1))
  convert h using 1
  have h1q : 1 - q = (lam - 1) / (n - 1) := by rw [hq]; field_simp; ring
  rw [h1q, inv_div]
  field_simp

/-! ### Iteration 541: total remainder mass vanishes exactly at `λ = n` -/

/-- For `n > 2` and `n/2 ≤ λ ≤ n`, `∑' m, R_m = (n-1)²(n-λ)/(λ-1)²`, and this total is `0`
iff `λ = n`. Elementary algebra on the geometric total; it does not prove Yau. -/
theorem zetaExcess_tsum_remainder_tsum_eq_zero_iff {lam n : ℝ} (hn : 2 < n)
    (hl : n / 2 ≤ lam) (hle : lam ≤ n) :
    (∑' m : ℕ, ((n - 1) ^ 2 * ∑' i : ℕ, zetaExcess lam n i
        - ∑ j ∈ Finset.range m, (n - lam) ^ (j + 1) / (n - 1) ^ j)) = 0 ↔ lam = n := by
  rw [(zetaExcess_tsum_remainder_hasSum hn hl hle).tsum_eq]
  have hl1 : (lam - 1) ^ 2 ≠ 0 := pow_ne_zero _ (by linarith)
  have hn1 : (n - 1) ^ 2 ≠ 0 := pow_ne_zero _ (by linarith)
  rw [div_eq_zero_iff, mul_eq_zero]
  constructor
  · rintro ((h | h) | h)
    · exact absurd h hn1
    · linarith
    · exact absurd h hl1
  · intro h; left; right; linarith

/-! ### Iteration 542: uniform upper bound for the total remainder on `[n/2, n]` -/

/-- For `n > 2` and `n/2 ≤ λ ≤ n`, `∑' m, R_m ≤ 2n(n-1)²/(n-2)²`, the value at `λ = n/2`.
Elementary algebra on the geometric total; it does not prove Yau. -/
theorem zetaExcess_tsum_remainder_tsum_le {lam n : ℝ} (hn : 2 < n)
    (hl : n / 2 ≤ lam) (hle : lam ≤ n) :
    (∑' m : ℕ, ((n - 1) ^ 2 * ∑' i : ℕ, zetaExcess lam n i
        - ∑ j ∈ Finset.range m, (n - lam) ^ (j + 1) / (n - 1) ^ j))
      ≤ 2 * n * (n - 1) ^ 2 / (n - 2) ^ 2 := by
  rw [(zetaExcess_tsum_remainder_hasSum hn hl hle).tsum_eq]
  have hl1 : 0 < (lam - 1) ^ 2 := pow_pos (by linarith) 2
  have hn2 : 0 < (n - 2) ^ 2 := pow_pos (by linarith) 2
  rw [div_le_div_iff₀ hl1 hn2]
  have hsq : (n - 2) ^ 2 ≤ 4 * (lam - 1) ^ 2 := by nlinarith
  have key : (n - lam) * (n - 2) ^ 2 ≤ 2 * n * (lam - 1) ^ 2 := by
    have h1 : (n - lam) * (n - 2) ^ 2 ≤ (n / 2) * (n - 2) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hn2.le
    nlinarith
  have hn1 : 0 ≤ (n - 1) ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left key hn1]

/-! ### Iteration 543: the total remainder is antitone in `λ` on `[n/2, n]` -/

/-- For `n > 2` and `n/2 ≤ λ ≤ μ ≤ n`, the total remainder at `μ` is at most the total at `λ`:
`(n-1)²(n-μ)/(μ-1)² ≤ (n-1)²(n-λ)/(λ-1)²`. Elementary; it does not prove Yau. -/
theorem zetaExcess_tsum_remainder_tsum_antitone {lam mu n : ℝ} (hn : 2 < n)
    (hl : n / 2 ≤ lam) (hlm : lam ≤ mu) (hmu : mu ≤ n) :
    (∑' m : ℕ, ((n - 1) ^ 2 * ∑' i : ℕ, zetaExcess mu n i
        - ∑ j ∈ Finset.range m, (n - mu) ^ (j + 1) / (n - 1) ^ j))
      ≤ ∑' m : ℕ, ((n - 1) ^ 2 * ∑' i : ℕ, zetaExcess lam n i
        - ∑ j ∈ Finset.range m, (n - lam) ^ (j + 1) / (n - 1) ^ j) := by
  rw [(zetaExcess_tsum_remainder_hasSum hn (hl.trans hlm) hmu).tsum_eq,
    (zetaExcess_tsum_remainder_hasSum hn hl (hlm.trans hmu)).tsum_eq]
  have hl1 : 0 < lam - 1 := by linarith
  have hm1 : 0 < (mu - 1) ^ 2 := pow_pos (by linarith) 2
  rw [div_le_div_iff₀ hm1 (pow_pos hl1 2)]
  have hsq : (lam - 1) ^ 2 ≤ (mu - 1) ^ 2 := by nlinarith
  have key : (n - mu) * (lam - 1) ^ 2 ≤ (n - lam) * (mu - 1) ^ 2 :=
    mul_le_mul (by linarith) hsq (sq_nonneg _) (by linarith)
  have hn1 : 0 ≤ (n - 1) ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left key hn1]

/-! ### Iteration 544: the total remainder dominates the spectral gap `n - λ` -/

/-- For `n > 2` and `n/2 ≤ λ ≤ n`, the total remainder is at least the gap:
`n - λ ≤ (n-1)²(n-λ)/(λ-1)²`, with equality at `λ = n`. Elementary; it does not prove Yau. -/
theorem zetaExcess_tsum_remainder_tsum_ge_gap {lam n : ℝ} (hn : 2 < n)
    (hl : n / 2 ≤ lam) (hle : lam ≤ n) :
    n - lam ≤ ∑' m : ℕ, ((n - 1) ^ 2 * ∑' i : ℕ, zetaExcess lam n i
        - ∑ j ∈ Finset.range m, (n - lam) ^ (j + 1) / (n - 1) ^ j) := by
  rw [(zetaExcess_tsum_remainder_hasSum hn hl hle).tsum_eq]
  have hl1 : 0 < lam - 1 := by linarith
  rw [le_div_iff₀ (pow_pos hl1 2)]
  have hsq : (lam - 1) ^ 2 ≤ (n - 1) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ n - lam)]

/-! ### Iteration 545: the total remainder is at most `4(n-1)²/(n-2)²` times the gap -/

/-- For `n > 2` and `n/2 ≤ λ ≤ n`, the total remainder is at most `4(n-1)²(n-λ)/(n-2)²`
(since `(λ-1)² ≥ (n-2)²/4`); with the iteration-544 lower bound this sandwiches it between
constant multiples of `n - λ`. Elementary; it does not prove Yau. -/
theorem zetaExcess_tsum_remainder_tsum_le_gap {lam n : ℝ} (hn : 2 < n)
    (hl : n / 2 ≤ lam) (hle : lam ≤ n) :
    ∑' m : ℕ, ((n - 1) ^ 2 * ∑' i : ℕ, zetaExcess lam n i
        - ∑ j ∈ Finset.range m, (n - lam) ^ (j + 1) / (n - 1) ^ j)
      ≤ 4 * (n - 1) ^ 2 * (n - lam) / (n - 2) ^ 2 := by
  rw [(zetaExcess_tsum_remainder_hasSum hn hl hle).tsum_eq]
  have hl1 : 0 < lam - 1 := by linarith
  have hn2 : 0 < n - 2 := by linarith
  rw [div_le_div_iff₀ (pow_pos hl1 2) (pow_pos hn2 2)]
  have hsq : (n - 2) ^ 2 ≤ 4 * (lam - 1) ^ 2 := by nlinarith
  have hc : 0 ≤ (n - 1) ^ 2 * (n - lam) := mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hsq hc]

/-! ### Iteration 546: the total remainder is strictly antitone, hence injective in `λ` -/

/-- For `n > 2` and `n/2 ≤ λ < μ ≤ n`, the total remainder at `μ` is strictly below that at `λ`.
Elementary; it does not prove Yau. -/
theorem zetaExcess_tsum_remainder_tsum_strictAnti {lam mu n : ℝ} (hn : 2 < n)
    (hl : n / 2 ≤ lam) (hlm : lam < mu) (hmu : mu ≤ n) :
    (∑' m : ℕ, ((n - 1) ^ 2 * ∑' i : ℕ, zetaExcess mu n i
        - ∑ j ∈ Finset.range m, (n - mu) ^ (j + 1) / (n - 1) ^ j))
      < ∑' m : ℕ, ((n - 1) ^ 2 * ∑' i : ℕ, zetaExcess lam n i
        - ∑ j ∈ Finset.range m, (n - lam) ^ (j + 1) / (n - 1) ^ j) := by
  rw [(zetaExcess_tsum_remainder_hasSum hn (hl.trans hlm.le) hmu).tsum_eq,
    (zetaExcess_tsum_remainder_hasSum hn hl (hlm.le.trans hmu)).tsum_eq]
  have hl1 : 0 < lam - 1 := by linarith
  have hm1 : 0 < (mu - 1) ^ 2 := pow_pos (by linarith) 2
  rw [div_lt_div_iff₀ hm1 (pow_pos hl1 2)]
  have hsq : (lam - 1) ^ 2 ≤ (mu - 1) ^ 2 := by nlinarith
  have k1 : (n - mu) * (lam - 1) ^ 2 ≤ (n - mu) * (mu - 1) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by linarith)
  have k2 : (n - mu) * (mu - 1) ^ 2 < (n - lam) * (mu - 1) ^ 2 :=
    mul_lt_mul_of_pos_right (by linarith) hm1
  have hn1 : 0 < (n - 1) ^ 2 := pow_pos (by linarith) 2
  nlinarith [mul_lt_mul_of_pos_left (k1.trans_lt k2) hn1]

/-- The total remainder determines `λ` on `[n/2, n]` (`n > 2`): equal totals force `λ = μ`.
Elementary; it does not prove Yau. -/
theorem zetaExcess_tsum_remainder_tsum_injective {lam mu n : ℝ} (hn : 2 < n)
    (hl : n / 2 ≤ lam) (hle : lam ≤ n) (hm : n / 2 ≤ mu) (hmu : mu ≤ n)
    (h : (∑' m : ℕ, ((n - 1) ^ 2 * ∑' i : ℕ, zetaExcess lam n i
        - ∑ j ∈ Finset.range m, (n - lam) ^ (j + 1) / (n - 1) ^ j))
      = ∑' m : ℕ, ((n - 1) ^ 2 * ∑' i : ℕ, zetaExcess mu n i
        - ∑ j ∈ Finset.range m, (n - mu) ^ (j + 1) / (n - 1) ^ j)) : lam = mu := by
  rcases lt_trichotomy lam mu with hlt | heq | hgt
  · exact absurd h (zetaExcess_tsum_remainder_tsum_strictAnti hn hl hlt hmu).ne'
  · exact heq
  · exact absurd h (zetaExcess_tsum_remainder_tsum_strictAnti hn hm hgt hle).ne

/-! ### Iteration 547: the total remainder separates `λ` at least linearly -/

/-- For `n > 2` and `n/2 ≤ λ ≤ μ ≤ n`, the drop of the total remainder from `λ` to `μ` is at
least `μ - λ`. Elementary; it does not prove Yau. -/
theorem zetaExcess_tsum_remainder_tsum_sub_ge {lam mu n : ℝ} (hn : 2 < n)
    (hl : n / 2 ≤ lam) (hlm : lam ≤ mu) (hmu : mu ≤ n) :
    mu - lam ≤ (∑' m : ℕ, ((n - 1) ^ 2 * ∑' i : ℕ, zetaExcess lam n i
        - ∑ j ∈ Finset.range m, (n - lam) ^ (j + 1) / (n - 1) ^ j))
      - ∑' m : ℕ, ((n - 1) ^ 2 * ∑' i : ℕ, zetaExcess mu n i
        - ∑ j ∈ Finset.range m, (n - mu) ^ (j + 1) / (n - 1) ^ j) := by
  rw [(zetaExcess_tsum_remainder_hasSum hn (hl.trans hlm) hmu).tsum_eq,
    (zetaExcess_tsum_remainder_hasSum hn hl (hlm.trans hmu)).tsum_eq]
  have hl1 : 0 < lam - 1 := by linarith
  have hm1 : 0 < mu - 1 := by linarith
  have hA : (n - 1) ^ 2 * (n - lam) / (lam - 1) ^ 2
      ≥ (n - 1) ^ 2 * (n - lam) / (mu - 1) ^ 2 :=
    div_le_div_of_nonneg_left (by nlinarith) (pow_pos hl1 2) (by nlinarith)
  have hB : (n - 1) ^ 2 * (n - lam) / (mu - 1) ^ 2 - (n - 1) ^ 2 * (n - mu) / (mu - 1) ^ 2
      = (n - 1) ^ 2 * (mu - lam) / (mu - 1) ^ 2 := by ring
  have hC : mu - lam ≤ (n - 1) ^ 2 * (mu - lam) / (mu - 1) ^ 2 := by
    rw [le_div_iff₀ (pow_pos hm1 2)]
    have : (mu - 1) ^ 2 ≤ (n - 1) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (sub_nonneg.mpr hlm)]
  linarith


/-! ### Iteration 548: the total remainder drop is Lipschitz in `λ` on `[n/2, n]` -/

/-- Algebraic core: for `0 < c ≤ a ≤ b ≤ N`, `(N-a)/a² - (N-b)/b² ≤ (b-a)(2N-c)/c³`. -/
theorem remainder_core_lipschitz {a b c N : ℝ} (hc : 0 < c) (hca : c ≤ a) (hab : a ≤ b)
    (hbN : b ≤ N) :
    (N - a) / a ^ 2 - (N - b) / b ^ 2 ≤ (b - a) * (2 * N - c) / c ^ 3 := by
  have ha : 0 < a := hc.trans_le hca
  have hb : 0 < b := ha.trans_le hab
  have hkey : (N - a) / a ^ 2 - (N - b) / b ^ 2
      = (b - a) * (N * (a + b) - a * b) / (a ^ 2 * b ^ 2) := by
    field_simp; ring
  rw [hkey, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (N * (a + b) - a * b) * c ^ 2 ≤ (N * (c + b) - c * b) * a ^ 2 := by
    have : 0 ≤ (a - c) * (N * a * c + b * (N * (a + c) - a * c)) := by
      apply mul_nonneg (by linarith)
      have h0 : 0 ≤ N * (a + c) - a * c := by nlinarith
      have hN : 0 ≤ N := by linarith
      exact add_nonneg (mul_nonneg (mul_nonneg hN ha.le) hc.le) (mul_nonneg hb.le h0)
    nlinarith
  have h2 : (N * (c + b) - c * b) * c ≤ (2 * N - c) * b ^ 2 := by
    have : 0 ≤ (b - c) * (N * (2 * b + c) - c * b) := by
      apply mul_nonneg (by linarith); nlinarith
    nlinarith
  have h3 : (N * (a + b) - a * b) * c ^ 3 ≤ (2 * N - c) * (a ^ 2 * b ^ 2) := by
    have e1 := mul_le_mul_of_nonneg_right h1 hc.le
    have e2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg a)
    nlinarith
  have hba : 0 ≤ b - a := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h3 hba]

/-- For `n > 2` and `n/2 ≤ λ ≤ μ ≤ n`, the drop of the total remainder from `λ` to `μ` is at
most `4(n-1)²(3n-2)(μ-λ)/(n-2)³` (sharp Lipschitz constant, attained as `λ, μ → n/2`). With
iteration 547 this sandwiches the drop between constant multiples of `μ - λ`.
Elementary; it does not prove Yau. -/
theorem zetaExcess_tsum_remainder_tsum_sub_le {lam mu n : ℝ} (hn : 2 < n)
    (hl : n / 2 ≤ lam) (hlm : lam ≤ mu) (hmu : mu ≤ n) :
    (∑' m : ℕ, ((n - 1) ^ 2 * ∑' i : ℕ, zetaExcess lam n i
        - ∑ j ∈ Finset.range m, (n - lam) ^ (j + 1) / (n - 1) ^ j))
      - ∑' m : ℕ, ((n - 1) ^ 2 * ∑' i : ℕ, zetaExcess mu n i
        - ∑ j ∈ Finset.range m, (n - mu) ^ (j + 1) / (n - 1) ^ j)
      ≤ 4 * (n - 1) ^ 2 * (3 * n - 2) * (mu - lam) / (n - 2) ^ 3 := by
  rw [(zetaExcess_tsum_remainder_hasSum hn (hl.trans hlm) hmu).tsum_eq,
    (zetaExcess_tsum_remainder_hasSum hn hl (hlm.trans hmu)).tsum_eq]
  have hc : 0 < (n - 2) / 2 := by linarith
  have hcore := remainder_core_lipschitz (N := n - 1) hc (by linarith : (n - 2) / 2 ≤ lam - 1)
    (by linarith : lam - 1 ≤ mu - 1) (by linarith : mu - 1 ≤ n - 1)
  have e1 : n - 1 - (lam - 1) = n - lam := by ring
  have e2 : n - 1 - (mu - 1) = n - mu := by ring
  have e3 : mu - 1 - (lam - 1) = mu - lam := by ring
  rw [e1, e2, e3] at hcore
  have hn2 : (n - 2) ^ 3 ≠ 0 := pow_ne_zero 3 (by linarith)
  have e4 : (mu - lam) * (2 * (n - 1) - (n - 2) / 2) / ((n - 2) / 2) ^ 3
      = 4 * (3 * n - 2) * (mu - lam) / (n - 2) ^ 3 := by
    field_simp; ring
  rw [e4] at hcore
  have hsplit : (n - 1) ^ 2 * (n - lam) / (lam - 1) ^ 2 - (n - 1) ^ 2 * (n - mu) / (mu - 1) ^ 2
      = (n - 1) ^ 2 * ((n - lam) / (lam - 1) ^ 2 - (n - mu) / (mu - 1) ^ 2) := by ring
  have hfin : 4 * (n - 1) ^ 2 * (3 * n - 2) * (mu - lam) / (n - 2) ^ 3
      = (n - 1) ^ 2 * (4 * (3 * n - 2) * (mu - lam) / (n - 2) ^ 3) := by ring
  rw [hsplit, hfin]
  exact mul_le_mul_of_nonneg_left hcore (sq_nonneg _)

/-! ### Iteration 549: the total remainder is midpoint-convex in `λ` on `[n/2, n]` -/

/-- Tangent-line inequality for `f(y) = (N-y)/y²` on `(0, N]`: the gap equals
`(a-m)²(N(m+2a)-am)/(a²m³) ≥ 0`. Elementary. -/
theorem remainder_core_tangent {a m N : ℝ} (ha : 0 < a) (hm : 0 < m) (haN : a ≤ N) :
    (N - m) / m ^ 2 - (2 * N - m) * (a - m) / m ^ 3 ≤ (N - a) / a ^ 2 := by
  rw [← sub_nonneg]
  have key : (N - a) / a ^ 2 - ((N - m) / m ^ 2 - (2 * N - m) * (a - m) / m ^ 3)
      = (a - m) ^ 2 * (N * (m + 2 * a) - a * m) / (a ^ 2 * m ^ 3) := by
    field_simp; ring
  rw [key]
  apply div_nonneg _ (by positivity)
  exact mul_nonneg (sq_nonneg _) (by nlinarith)

/-- For `n > 2` and `λ, μ ∈ [n/2, n]`, the total remainder at the midpoint is at most the
average of the totals: `T((λ+μ)/2) ≤ (T(λ)+T(μ))/2`. Elementary; it does not prove Yau. -/
theorem zetaExcess_tsum_remainder_tsum_midpoint_convex {lam mu n : ℝ} (hn : 2 < n)
    (hl : n / 2 ≤ lam) (hle : lam ≤ n) (hm : n / 2 ≤ mu) (hme : mu ≤ n) :
    (∑' m : ℕ, ((n - 1) ^ 2 * ∑' i : ℕ, zetaExcess ((lam + mu) / 2) n i
        - ∑ j ∈ Finset.range m, (n - (lam + mu) / 2) ^ (j + 1) / (n - 1) ^ j))
      ≤ ((∑' m : ℕ, ((n - 1) ^ 2 * ∑' i : ℕ, zetaExcess lam n i
          - ∑ j ∈ Finset.range m, (n - lam) ^ (j + 1) / (n - 1) ^ j))
        + ∑' m : ℕ, ((n - 1) ^ 2 * ∑' i : ℕ, zetaExcess mu n i
          - ∑ j ∈ Finset.range m, (n - mu) ^ (j + 1) / (n - 1) ^ j)) / 2 := by
  rw [(zetaExcess_tsum_remainder_hasSum hn (by linarith : n / 2 ≤ (lam + mu) / 2)
      (by linarith : (lam + mu) / 2 ≤ n)).tsum_eq,
    (zetaExcess_tsum_remainder_hasSum hn hl hle).tsum_eq,
    (zetaExcess_tsum_remainder_hasSum hn hm hme).tsum_eq]
  set c := (lam + mu) / 2 - 1 with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  have t1 := remainder_core_tangent (N := n - 1) (by linarith : 0 < lam - 1) hc0
    (by linarith : lam - 1 ≤ n - 1)
  have t2 := remainder_core_tangent (N := n - 1) (by linarith : 0 < mu - 1) hc0
    (by linarith : mu - 1 ≤ n - 1)
  have e1 : n - 1 - (lam - 1) = n - lam := by ring
  have e2 : n - 1 - (mu - 1) = n - mu := by ring
  have e3 : n - 1 - c = n - (lam + mu) / 2 := by rw [hc]; ring
  rw [e1, e3] at t1
  rw [e2, e3] at t2
  have hsum : (2 * (n - 1) - c) * (lam - 1 - c) / c ^ 3
      + (2 * (n - 1) - c) * (mu - 1 - c) / c ^ 3 = 0 := by
    rw [← add_div, div_eq_zero_iff]; left; rw [hc]; ring
  have hconv : (n - (lam + mu) / 2) / ((lam + mu) / 2 - 1) ^ 2
      ≤ ((n - lam) / (lam - 1) ^ 2 + (n - mu) / (mu - 1) ^ 2) / 2 := by
    rw [← hc]; linarith
  have hN : 0 ≤ (n - 1) ^ 2 := sq_nonneg _
  have := mul_le_mul_of_nonneg_left hconv hN
  calc (n - 1) ^ 2 * (n - (lam + mu) / 2) / ((lam + mu) / 2 - 1) ^ 2
      = (n - 1) ^ 2 * ((n - (lam + mu) / 2) / ((lam + mu) / 2 - 1) ^ 2) := by ring
    _ ≤ (n - 1) ^ 2 * (((n - lam) / (lam - 1) ^ 2 + (n - mu) / (mu - 1) ^ 2) / 2) := this
    _ = ((n - 1) ^ 2 * (n - lam) / (lam - 1) ^ 2
        + (n - 1) ^ 2 * (n - mu) / (mu - 1) ^ 2) / 2 := by ring

/-! ### Iteration 550: the total remainder is convex in `λ` on `[n/2, n]` -/

/-- For `n > 2`, `λ, μ ∈ [n/2, n]` and `t ∈ [0, 1]`, with `x = tλ + (1-t)μ`, the total
remainder satisfies `T(x) ≤ t T(λ) + (1-t) T(μ)` (weighted Jensen). Elementary; not Yau. -/
theorem zetaExcess_tsum_remainder_tsum_convex {lam mu n t : ℝ} (hn : 2 < n)
    (hl : n / 2 ≤ lam) (hle : lam ≤ n) (hm : n / 2 ≤ mu) (hme : mu ≤ n)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (∑' m : ℕ, ((n - 1) ^ 2 * ∑' i : ℕ, zetaExcess (t * lam + (1 - t) * mu) n i
        - ∑ j ∈ Finset.range m, (n - (t * lam + (1 - t) * mu)) ^ (j + 1) / (n - 1) ^ j))
      ≤ t * (∑' m : ℕ, ((n - 1) ^ 2 * ∑' i : ℕ, zetaExcess lam n i
          - ∑ j ∈ Finset.range m, (n - lam) ^ (j + 1) / (n - 1) ^ j))
        + (1 - t) * ∑' m : ℕ, ((n - 1) ^ 2 * ∑' i : ℕ, zetaExcess mu n i
          - ∑ j ∈ Finset.range m, (n - mu) ^ (j + 1) / (n - 1) ^ j) := by
  have hx1 : n / 2 ≤ t * lam + (1 - t) * mu := by nlinarith
  have hx2 : t * lam + (1 - t) * mu ≤ n := by nlinarith
  rw [(zetaExcess_tsum_remainder_hasSum hn hx1 hx2).tsum_eq,
    (zetaExcess_tsum_remainder_hasSum hn hl hle).tsum_eq,
    (zetaExcess_tsum_remainder_hasSum hn hm hme).tsum_eq]
  set c := t * lam + (1 - t) * mu - 1 with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  have t1 := remainder_core_tangent (N := n - 1) (by linarith : 0 < lam - 1) hc0
    (by linarith : lam - 1 ≤ n - 1)
  have t2 := remainder_core_tangent (N := n - 1) (by linarith : 0 < mu - 1) hc0
    (by linarith : mu - 1 ≤ n - 1)
  have e1 : n - 1 - (lam - 1) = n - lam := by ring
  have e2 : n - 1 - (mu - 1) = n - mu := by ring
  have e3 : n - 1 - c = n - (t * lam + (1 - t) * mu) := by rw [hc]; ring
  rw [e1, e3] at t1
  rw [e2, e3] at t2
  have hsum : t * ((2 * (n - 1) - c) * (lam - 1 - c) / c ^ 3)
      + (1 - t) * ((2 * (n - 1) - c) * (mu - 1 - c) / c ^ 3) = 0 := by
    have : t * (lam - 1 - c) + (1 - t) * (mu - 1 - c) = 0 := by rw [hc]; ring
    have h : t * ((2 * (n - 1) - c) * (lam - 1 - c) / c ^ 3)
        + (1 - t) * ((2 * (n - 1) - c) * (mu - 1 - c) / c ^ 3)
        = (2 * (n - 1) - c) * (t * (lam - 1 - c) + (1 - t) * (mu - 1 - c)) / c ^ 3 := by ring
    rw [h, this]; simp
  have m1 := mul_le_mul_of_nonneg_left t1 ht0
  have m2 := mul_le_mul_of_nonneg_left t2 (by linarith : 0 ≤ 1 - t)
  have hconv : (n - (t * lam + (1 - t) * mu)) / c ^ 2
      ≤ t * ((n - lam) / (lam - 1) ^ 2) + (1 - t) * ((n - mu) / (mu - 1) ^ 2) := by
    nlinarith
  rw [hc] at hconv
  have := mul_le_mul_of_nonneg_left hconv (sq_nonneg (n - 1))
  calc (n - 1) ^ 2 * (n - (t * lam + (1 - t) * mu)) / (t * lam + (1 - t) * mu - 1) ^ 2
      = (n - 1) ^ 2 * ((n - (t * lam + (1 - t) * mu)) / (t * lam + (1 - t) * mu - 1) ^ 2) := by
        ring
    _ ≤ (n - 1) ^ 2 * (t * ((n - lam) / (lam - 1) ^ 2)
        + (1 - t) * ((n - mu) / (mu - 1) ^ 2)) := this
    _ = t * ((n - 1) ^ 2 * (n - lam) / (lam - 1) ^ 2)
        + (1 - t) * ((n - 1) ^ 2 * (n - mu) / (mu - 1) ^ 2) := by ring

/-! ### Iteration 551: chord bound for the total remainder on `[n/2, n]` -/

/-- For `n > 2` and `λ ∈ [n/2, n]`, the total remainder lies below the chord through
`(n, 0)`: `T(λ) ≤ 4(n-1)²(n-λ)/(n-2)²`, with equality at `λ = n/2` and `λ = n`.
Elementary; it does not prove Yau. -/
theorem zetaExcess_tsum_remainder_tsum_le_chord {lam n : ℝ} (hn : 2 < n)
    (hl : n / 2 ≤ lam) (hle : lam ≤ n) :
    (∑' m : ℕ, ((n - 1) ^ 2 * ∑' i : ℕ, zetaExcess lam n i
        - ∑ j ∈ Finset.range m, (n - lam) ^ (j + 1) / (n - 1) ^ j))
      ≤ 4 * (n - 1) ^ 2 * (n - lam) / (n - 2) ^ 2 := by
  rw [(zetaExcess_tsum_remainder_hasSum hn hl hle).tsum_eq]
  have h1 : 0 < n - 2 := by linarith
  have h2 : n - 2 ≤ 2 * (lam - 1) := by linarith
  have hsq : (n - 2) ^ 2 ≤ 4 * (lam - 1) ^ 2 := by nlinarith
  have hA : 0 ≤ (n - 1) ^ 2 * (n - lam) := mul_nonneg (sq_nonneg _) (by linarith)
  rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hsq hA]

/-! ### Iteration 552: strict gap lower bound for the total remainder off `λ = n` -/

/-- For `n > 2` and `n/2 ≤ λ < n`, the total remainder strictly exceeds the gap:
`n - λ < (n-1)²(n-λ)/(λ-1)²`, since `(λ-1)² < (n-1)²`. Strict refinement of
`zetaExcess_tsum_remainder_tsum_ge_gap`. Elementary; it does not prove Yau. -/
theorem zetaExcess_tsum_remainder_tsum_gt_gap {lam n : ℝ} (hn : 2 < n)
    (hl : n / 2 ≤ lam) (hlt : lam < n) :
    n - lam < ∑' m : ℕ, ((n - 1) ^ 2 * ∑' i : ℕ, zetaExcess lam n i
        - ∑ j ∈ Finset.range m, (n - lam) ^ (j + 1) / (n - 1) ^ j) := by
  rw [(zetaExcess_tsum_remainder_hasSum hn hl hlt.le).tsum_eq]
  have hl1 : 0 < lam - 1 := by linarith
  rw [lt_div_iff₀ (pow_pos hl1 2)]
  have hsq : (lam - 1) ^ 2 < (n - 1) ^ 2 := by nlinarith
  nlinarith [mul_lt_mul_of_pos_left hsq (by linarith : (0 : ℝ) < n - lam)]

/-! ### Iteration 553: strict chord bound for the total remainder on `(n/2, n)` -/

/-- For `n > 2` and `n/2 < λ < n`, the total remainder lies strictly below the chord:
`T(λ) < 4(n-1)²(n-λ)/(n-2)²`, since `(n-2)² < 4(λ-1)²`. Strict refinement of
`zetaExcess_tsum_remainder_tsum_le_chord`. Elementary; it does not prove Yau. -/
theorem zetaExcess_tsum_remainder_tsum_lt_chord {lam n : ℝ} (hn : 2 < n)
    (hl : n / 2 < lam) (hlt : lam < n) :
    (∑' m : ℕ, ((n - 1) ^ 2 * ∑' i : ℕ, zetaExcess lam n i
        - ∑ j ∈ Finset.range m, (n - lam) ^ (j + 1) / (n - 1) ^ j))
      < 4 * (n - 1) ^ 2 * (n - lam) / (n - 2) ^ 2 := by
  rw [(zetaExcess_tsum_remainder_hasSum hn hl.le hlt.le).tsum_eq]
  have h1 : 0 < n - 2 := by linarith
  have h2 : n - 2 < 2 * (lam - 1) := by linarith
  have hsq : (n - 2) ^ 2 < 4 * (lam - 1) ^ 2 := by nlinarith
  have hA : 0 < (n - 1) ^ 2 * (n - lam) :=
    mul_pos (pow_pos (by linarith) 2) (by linarith)
  rw [div_lt_div_iff₀ (by nlinarith) (by positivity)]
  nlinarith [mul_lt_mul_of_pos_left hsq hA]

/-! ### Iteration 554: quadratic lower bound for the total remainder -/

/-- For `n > 2` and `n/2 ≤ λ ≤ n`, the total remainder dominates a quadratic in the gap:
`(n-λ) + 2(n-λ)²/(n-1) ≤ T(λ)`, from `a³d - d(a+2d)(a-d)² = d³(3a-2d) ≥ 0` with
`a = n-1`, `d = n-λ`. Refines `zetaExcess_tsum_remainder_tsum_ge_gap`. Elementary; not Yau. -/
theorem zetaExcess_tsum_remainder_tsum_ge_quadratic {lam n : ℝ} (hn : 2 < n)
    (hl : n / 2 ≤ lam) (hle : lam ≤ n) :
    (n - lam) + 2 * (n - lam) ^ 2 / (n - 1)
      ≤ ∑' m : ℕ, ((n - 1) ^ 2 * ∑' i : ℕ, zetaExcess lam n i
        - ∑ j ∈ Finset.range m, (n - lam) ^ (j + 1) / (n - 1) ^ j) := by
  rw [(zetaExcess_tsum_remainder_hasSum hn hl hle).tsum_eq]
  have hl1 : 0 < lam - 1 := by linarith
  have hn1 : 0 < n - 1 := by linarith
  have key : ((n - lam) + 2 * (n - lam) ^ 2 / (n - 1)) * (lam - 1) ^ 2
      = (n - lam) * ((n - 1) + 2 * (n - lam)) * (lam - 1) ^ 2 / (n - 1) := by
    field_simp
  rw [le_div_iff₀ (pow_pos hl1 2), key, div_le_iff₀ hn1]
  have hd : 0 ≤ n - lam := by linarith
  have h3 : 0 ≤ 3 * (n - 1) - 2 * (n - lam) := by linarith
  nlinarith [mul_nonneg (mul_nonneg hd (sq_nonneg (n - lam))) h3]

/-! ### Iteration 555: strict quadratic lower bound for the total remainder -/

/-- For `n > 2` and `n/2 ≤ λ < n`, the quadratic lower bound is strict:
`(n-λ) + 2(n-λ)²/(n-1) < T(λ)`, since `d³(3a-2d) > 0` for `d = n-λ > 0`, `a = n-1`.
Refines `zetaExcess_tsum_remainder_tsum_ge_quadratic`. Elementary; not Yau. -/
theorem zetaExcess_tsum_remainder_tsum_gt_quadratic {lam n : ℝ} (hn : 2 < n)
    (hl : n / 2 ≤ lam) (hlt : lam < n) :
    (n - lam) + 2 * (n - lam) ^ 2 / (n - 1)
      < ∑' m : ℕ, ((n - 1) ^ 2 * ∑' i : ℕ, zetaExcess lam n i
        - ∑ j ∈ Finset.range m, (n - lam) ^ (j + 1) / (n - 1) ^ j) := by
  rw [(zetaExcess_tsum_remainder_hasSum hn hl hlt.le).tsum_eq]
  have hl1 : 0 < lam - 1 := by linarith
  have hn1 : 0 < n - 1 := by linarith
  have key : ((n - lam) + 2 * (n - lam) ^ 2 / (n - 1)) * (lam - 1) ^ 2
      = (n - lam) * ((n - 1) + 2 * (n - lam)) * (lam - 1) ^ 2 / (n - 1) := by
    field_simp
  rw [lt_div_iff₀ (pow_pos hl1 2), key, div_lt_iff₀ hn1]
  have hd : 0 < n - lam := by linarith
  have h3 : 0 < 3 * (n - 1) - 2 * (n - lam) := by linarith
  nlinarith [mul_pos (mul_pos hd (pow_pos hd 2)) h3]

/-! ### Iteration 556: cubic lower bound for the total remainder -/

/-- For `n > 2` and `n/2 ≤ λ ≤ n`, the total remainder `T(λ)` dominates the cubic
`(n-λ) + 2(n-λ)²/(n-1) + 3(n-λ)³/(n-1)²`, since with `a = n-1`, `d = n-λ` the gap times
`a²(λ-1)²` is `d⁴(4a-3d) ≥ 0`. Refines `zetaExcess_tsum_remainder_tsum_ge_quadratic`.
Elementary; not Yau. -/
theorem zetaExcess_tsum_remainder_tsum_ge_cubic {lam n : ℝ} (hn : 2 < n)
    (hl : n / 2 ≤ lam) (hle : lam ≤ n) :
    (n - lam) + 2 * (n - lam) ^ 2 / (n - 1) + 3 * (n - lam) ^ 3 / (n - 1) ^ 2
      ≤ ∑' m : ℕ, ((n - 1) ^ 2 * ∑' i : ℕ, zetaExcess lam n i
        - ∑ j ∈ Finset.range m, (n - lam) ^ (j + 1) / (n - 1) ^ j) := by
  rw [(zetaExcess_tsum_remainder_hasSum hn hl hle).tsum_eq]
  have hl1 : 0 < lam - 1 := by linarith
  have hn1 : 0 < n - 1 := by linarith
  have key : ((n - lam) + 2 * (n - lam) ^ 2 / (n - 1) + 3 * (n - lam) ^ 3 / (n - 1) ^ 2)
        * (lam - 1) ^ 2
      = (n - lam) * ((n - 1) ^ 2 + 2 * (n - lam) * (n - 1) + 3 * (n - lam) ^ 2)
        * (lam - 1) ^ 2 / (n - 1) ^ 2 := by
    field_simp
  rw [le_div_iff₀ (pow_pos hl1 2), key, div_le_iff₀ (pow_pos hn1 2)]
  have hd : 0 ≤ n - lam := by linarith
  have h4 : 0 ≤ 4 * (n - 1) - 3 * (n - lam) := by linarith
  nlinarith [mul_nonneg (pow_nonneg hd 4) h4]

/-! ### Iteration 557: quartic lower bound for the total remainder -/

/-- For `n > 2` and `n/2 ≤ λ ≤ n`, `T(λ)` dominates the quartic partial sum
`d + 2d²/a + 3d³/a² + 4d⁴/a³` (`a = n-1`, `d = n-λ`): the gap times `a³(λ-1)²` is
`d⁵(5a-4d) ≥ 0`. Refines `zetaExcess_tsum_remainder_tsum_ge_cubic`. Elementary; not Yau. -/
theorem zetaExcess_tsum_remainder_tsum_ge_quartic {lam n : ℝ} (hn : 2 < n)
    (hl : n / 2 ≤ lam) (hle : lam ≤ n) :
    (n - lam) + 2 * (n - lam) ^ 2 / (n - 1) + 3 * (n - lam) ^ 3 / (n - 1) ^ 2
        + 4 * (n - lam) ^ 4 / (n - 1) ^ 3
      ≤ ∑' m : ℕ, ((n - 1) ^ 2 * ∑' i : ℕ, zetaExcess lam n i
        - ∑ j ∈ Finset.range m, (n - lam) ^ (j + 1) / (n - 1) ^ j) := by
  rw [(zetaExcess_tsum_remainder_hasSum hn hl hle).tsum_eq]
  have hl1 : 0 < lam - 1 := by linarith
  have hn1 : 0 < n - 1 := by linarith
  have key : ((n - lam) + 2 * (n - lam) ^ 2 / (n - 1) + 3 * (n - lam) ^ 3 / (n - 1) ^ 2
        + 4 * (n - lam) ^ 4 / (n - 1) ^ 3) * (lam - 1) ^ 2
      = (n - lam) * ((n - 1) ^ 3 + 2 * (n - lam) * (n - 1) ^ 2
          + 3 * (n - lam) ^ 2 * (n - 1) + 4 * (n - lam) ^ 3)
        * (lam - 1) ^ 2 / (n - 1) ^ 3 := by
    field_simp
  rw [le_div_iff₀ (pow_pos hl1 2), key, div_le_iff₀ (pow_pos hn1 3)]
  have hd : 0 ≤ n - lam := by linarith
  have h5 : 0 ≤ 5 * (n - 1) - 4 * (n - lam) := by linarith
  nlinarith [mul_nonneg (pow_nonneg hd 5) h5]

/-! ### Iteration 558: strict quartic lower bound for the total remainder -/

/-- For `n > 2` and `n/2 ≤ λ < n`, the quartic lower bound is strict:
`d + 2d²/a + 3d³/a² + 4d⁴/a³ < T(λ)` (`a = n-1`, `d = n-λ`), since `d⁵(5a-4d) > 0`.
Refines `zetaExcess_tsum_remainder_tsum_ge_quartic`. Elementary; not Yau. -/
theorem zetaExcess_tsum_remainder_tsum_gt_quartic {lam n : ℝ} (hn : 2 < n)
    (hl : n / 2 ≤ lam) (hlt : lam < n) :
    (n - lam) + 2 * (n - lam) ^ 2 / (n - 1) + 3 * (n - lam) ^ 3 / (n - 1) ^ 2
        + 4 * (n - lam) ^ 4 / (n - 1) ^ 3
      < ∑' m : ℕ, ((n - 1) ^ 2 * ∑' i : ℕ, zetaExcess lam n i
        - ∑ j ∈ Finset.range m, (n - lam) ^ (j + 1) / (n - 1) ^ j) := by
  rw [(zetaExcess_tsum_remainder_hasSum hn hl hlt.le).tsum_eq]
  have hl1 : 0 < lam - 1 := by linarith
  have hn1 : 0 < n - 1 := by linarith
  have key : ((n - lam) + 2 * (n - lam) ^ 2 / (n - 1) + 3 * (n - lam) ^ 3 / (n - 1) ^ 2
        + 4 * (n - lam) ^ 4 / (n - 1) ^ 3) * (lam - 1) ^ 2
      = (n - lam) * ((n - 1) ^ 3 + 2 * (n - lam) * (n - 1) ^ 2
          + 3 * (n - lam) ^ 2 * (n - 1) + 4 * (n - lam) ^ 3)
        * (lam - 1) ^ 2 / (n - 1) ^ 3 := by
    field_simp
  rw [lt_div_iff₀ (pow_pos hl1 2), key, div_lt_iff₀ (pow_pos hn1 3)]
  have hd : 0 < n - lam := by linarith
  have h5 : 0 < 5 * (n - 1) - 4 * (n - lam) := by linarith
  nlinarith [mul_pos (pow_pos hd 5) h5]

/-! ### Iteration 559: strict quintic lower bound for the total remainder -/

/-- For `n > 2` and `n/2 ≤ λ < n`, `T(λ)` strictly dominates the quintic partial sum
`d + 2d²/a + 3d³/a² + 4d⁴/a³ + 5d⁵/a⁴` (`a = n-1`, `d = n-λ`): the gap times
`a⁴(λ-1)²` is `d⁶(6a-5d) > 0`. Refines `zetaExcess_tsum_remainder_tsum_gt_quartic`.
Elementary; not Yau. -/
theorem zetaExcess_tsum_remainder_tsum_gt_quintic {lam n : ℝ} (hn : 2 < n)
    (hl : n / 2 ≤ lam) (hlt : lam < n) :
    (n - lam) + 2 * (n - lam) ^ 2 / (n - 1) + 3 * (n - lam) ^ 3 / (n - 1) ^ 2
        + 4 * (n - lam) ^ 4 / (n - 1) ^ 3 + 5 * (n - lam) ^ 5 / (n - 1) ^ 4
      < ∑' m : ℕ, ((n - 1) ^ 2 * ∑' i : ℕ, zetaExcess lam n i
        - ∑ j ∈ Finset.range m, (n - lam) ^ (j + 1) / (n - 1) ^ j) := by
  rw [(zetaExcess_tsum_remainder_hasSum hn hl hlt.le).tsum_eq]
  have hl1 : 0 < lam - 1 := by linarith
  have hn1 : 0 < n - 1 := by linarith
  have key : ((n - lam) + 2 * (n - lam) ^ 2 / (n - 1) + 3 * (n - lam) ^ 3 / (n - 1) ^ 2
        + 4 * (n - lam) ^ 4 / (n - 1) ^ 3 + 5 * (n - lam) ^ 5 / (n - 1) ^ 4) * (lam - 1) ^ 2
      = (n - lam) * ((n - 1) ^ 4 + 2 * (n - lam) * (n - 1) ^ 3
          + 3 * (n - lam) ^ 2 * (n - 1) ^ 2 + 4 * (n - lam) ^ 3 * (n - 1)
          + 5 * (n - lam) ^ 4) * (lam - 1) ^ 2 / (n - 1) ^ 4 := by
    field_simp
  rw [lt_div_iff₀ (pow_pos hl1 2), key, div_lt_iff₀ (pow_pos hn1 4)]
  have hd : 0 < n - lam := by linarith
  have h6 : 0 < 6 * (n - 1) - 5 * (n - lam) := by linarith
  nlinarith [mul_pos (pow_pos hd 6) h6]

/-! ### Iteration 560: strict bound by every partial sum (uniform in the order `K`) -/

/-- For `n > 2`, `n/2 ≤ λ < n` and every `K`, `T(λ)` strictly exceeds the order-`K` partial
sum `Σ_{k<K} (k+1) dᵏ⁺¹/aᵏ` (`a = n-1`, `d = n-λ`). Indeed `T = d/(1-r)² = d Σ (k+1) rᵏ`
with `r = d/a ∈ (0,1)`. Subsumes the linear … quintic bounds of iterations 554–559.
Elementary; not Yau. -/
theorem zetaExcess_tsum_remainder_tsum_gt_partial {lam n : ℝ} (hn : 2 < n)
    (hl : n / 2 ≤ lam) (hlt : lam < n) (K : ℕ) :
    ∑ k ∈ Finset.range K, ((k : ℝ) + 1) * (n - lam) ^ (k + 1) / (n - 1) ^ k
      < ∑' m : ℕ, ((n - 1) ^ 2 * ∑' i : ℕ, zetaExcess lam n i
        - ∑ j ∈ Finset.range m, (n - lam) ^ (j + 1) / (n - 1) ^ j) := by
  rw [(zetaExcess_tsum_remainder_hasSum hn hl hlt.le).tsum_eq]
  have hl1 : 0 < lam - 1 := by linarith
  have hn1 : 0 < n - 1 := by linarith
  have hd : 0 < n - lam := by linarith
  set r := (n - lam) / (n - 1) with hr
  have hr0 : 0 < r := div_pos hd hn1
  have hr1 : r < 1 := (div_lt_one hn1).2 (by linarith)
  have hg : HasSum (fun k : ℕ => ((k : ℝ) + 1) * r ^ k) (r / (1 - r) ^ 2 + (1 - r)⁻¹) := by
    have h1 := hasSum_coe_mul_geometric_of_norm_lt_one
      (show ‖r‖ < 1 by rw [Real.norm_eq_abs, abs_of_pos hr0]; exact hr1)
    have h2 := hasSum_geometric_of_lt_one hr0.le hr1
    convert h1.add h2 using 1
    funext k; ring
  have hf := hg.mul_left (n - lam)
  have hterm : ∀ k : ℕ, ((k : ℝ) + 1) * (n - lam) ^ (k + 1) / (n - 1) ^ k
      = (n - lam) * (((k : ℝ) + 1) * r ^ k) := by
    intro k; rw [hr, div_pow]; field_simp; ring
  have hsum : (n - 1) ^ 2 * (n - lam) / (lam - 1) ^ 2
      = (n - lam) * (r / (1 - r) ^ 2 + (1 - r)⁻¹) := by
    have h1r : 1 - r = (lam - 1) / (n - 1) := by rw [hr]; field_simp; ring
    rw [h1r, hr]; field_simp; ring
  simp_rw [hterm]
  rw [hsum]
  have hpos : ∀ k : ℕ, 0 < (n - lam) * (((k : ℝ) + 1) * r ^ k) := fun k =>
    mul_pos hd (mul_pos (by positivity) (pow_pos hr0 k))
  calc ∑ k ∈ Finset.range K, (n - lam) * (((k : ℝ) + 1) * r ^ k)
      < ∑ k ∈ Finset.range (K + 1), (n - lam) * (((k : ℝ) + 1) * r ^ k) := by
        rw [Finset.sum_range_succ]; linarith [hpos K]
    _ ≤ _ := sum_le_hasSum _ (fun k _ => (hpos k).le) hf

end YauFirstEigenvalue.ZetaNoncommutative
