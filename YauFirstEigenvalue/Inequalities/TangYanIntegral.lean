module

public import YauFirstEigenvalue.Inequalities.Isoparametric

/-!
# Tang–Yan as an integral-orthogonality condition, and a unified spectral classification

## Integral form of the Tang–Yan hypothesis

`TangYanAlignment` asks for the gradient-alignment bound whenever `∫u x = 0`.
`TangYanIntegral` asks for it only when also `∫F u = 0`, where `F` is the Cartan–Münzner
polynomial. So `TangYanIntegral` is formally weaker (`tangYanIntegral_of_alignment`).

This extra condition is automatic. `Σ` is a level set `F = t`, so `∫F u = t ∫u`, and
`∫u = 0` because `lam ∫u = -∫Δu = 0` on a closed manifold. Under these two standard facts
(`LevelHypotheses`) the two forms are equivalent (`tangYanAlignment_of_integral`), so
`λ₁ = n` follows from the weaker hypothesis. The analytic inequality itself is still assumed.

## Unified classification

`spectral_classification` combines Choi–Wang (`n/2 ≤ λ₁`), the coordinate bound
(`λ₁ ≤ n`), Simons' gap (`|A|² ∈ {0, n}` under pinching) and the isoparametric value
`|A|² = (g-1) n`. It shows that the isoparametric value lies in Simons' range iff `g ≤ 2`.
-/

@[expose] public section

namespace YauFirstEigenvalue.Isoparametric

/-- Integrals involving the Cartan–Münzner polynomial `F`: `uMean = ∫u`, `fu = ∫F u`, and
`level = t`, the constant value of `F` on `Σ`. -/
structure LevelData where
  uMean : ℝ
  fu : ℝ
  level : ℝ

/-- Standard facts: `F|_Σ ≡ t`, and `∫Δu = 0` on closed `Σ`. -/
structure LevelHypotheses (S : SpectralData) (L : LevelData) : Prop where
  f_level : L.fu = L.level * L.uMean
  mean_zero : S.lam * L.uMean = 0

/-- **Tang–Yan, integral-orthogonality form (hypothesis).** The alignment bound is needed only
for eigenfunctions orthogonal to both the coordinate function and `F`. -/
structure TangYanIntegral (n : ℕ) (S : SpectralData) (L : LevelData) : Prop where
  alignment : S.ux = 0 → L.fu = 0 → S.alignQ ≤ S.hessSq - S.lam ^ 2 * S.uSq / n

/-- The eigenfunction is `L²`-orthogonal to `F`. -/
theorem fu_eq_zero {n : ℕ} {S : SpectralData} {L : LevelData} (H : StandardHypotheses n S)
    (HL : LevelHypotheses S L) : L.fu = 0 := by
  have h : L.uMean = 0 := (mul_eq_zero.mp HL.mean_zero).resolve_left H.lam_pos.ne'
  rw [HL.f_level, h, mul_zero]

/-- The integral form is weaker than the alignment form. -/
theorem tangYanIntegral_of_alignment {n : ℕ} {S : SpectralData} (L : LevelData)
    (TY : TangYanAlignment n S) : TangYanIntegral n S L :=
  ⟨fun h _ => TY.alignment h⟩

/-- Under the level hypotheses, the integral form gives back the alignment form. -/
theorem tangYanAlignment_of_integral {n : ℕ} {S : SpectralData} {L : LevelData}
    (H : StandardHypotheses n S) (HL : LevelHypotheses S L) (TI : TangYanIntegral n S L) :
    TangYanAlignment n S :=
  ⟨fun h => TI.alignment h (fu_eq_zero H HL)⟩

/-- **`λ₁ = n` from the integral-orthogonality form of Tang–Yan.** -/
theorem isoparametric_lambda1_eq_n_integral (n : ℕ) (S : SpectralData) (L : LevelData)
    (H : StandardHypotheses n S) (HL : LevelHypotheses S L) (TI : TangYanIntegral n S L) :
    S.lam = n :=
  isoparametric_lambda1_eq_n_conditional n S H (tangYanAlignment_of_integral H HL TI)

/-- **Unified spectral classification.** For `Σⁿ ⊂ Sⁿ⁺¹` minimal:
* Choi–Wang and the coordinate bound give `n/2 ≤ λ₁ ≤ n`;
* Simons' identity with pinching gives `|A|² ∈ {0, n}`;
* for a minimal isoparametric `Σ` with data `D`, `|A|² = (g-1) n`, which lies in Simons'
  set `{0, n}` iff `g ≤ 2`;
* under the integral Tang–Yan hypothesis, `λ₁ = n`. -/
theorem spectral_classification (D : MunznerData) (X : ℝ) (hreg : D.g % 2 = 0 → X ≠ 0)
    (hmin : D.curvSum X = 0) (S : SpectralData) (L : LevelData)
    (H : StandardHypotheses D.dim S) (HL : LevelHypotheses S L)
    (TI : TangYanIntegral D.dim S L) (h_choi_wang : (D.dim : ℝ) / 2 ≤ S.lam) :
    ((D.dim : ℝ) / 2 ≤ S.lam ∧ S.lam ≤ D.dim) ∧
    D.curvSqSum X = ((D.g : ℝ) - 1) * D.dim ∧
    ((D.curvSqSum X = 0 ∨ D.curvSqSum X = D.dim) ↔ D.g ≤ 2) ∧
    S.lam = D.dim := by
  have hA := D.normA_sq_of_minimal X hreg hmin
  have hpos : (0 : ℝ) < D.dim := by exact_mod_cast D.dim_pos
  refine ⟨⟨h_choi_wang, coordinate_upper D.dim S H⟩, hA, ?_,
    isoparametric_lambda1_eq_n_integral D.dim S L H HL TI⟩
  rw [hA]
  constructor
  · rintro (h | h)
    · have : (D.g : ℝ) - 1 = 0 := by
        rcases mul_eq_zero.mp h with h | h
        · exact h
        · exact absurd h hpos.ne'
      have : (D.g : ℝ) = 1 := by linarith
      have : D.g = 1 := by exact_mod_cast this
      omega
    · have : ((D.g : ℝ) - 2) * D.dim = 0 := by linarith
      have : (D.g : ℝ) - 2 = 0 := (mul_eq_zero.mp this).resolve_right hpos.ne'
      have : D.g = 2 := by exact_mod_cast (by linarith : (D.g : ℝ) = 2)
      omega
  · intro hg
    have : D.g = 1 ∨ D.g = 2 := by rcases D.hg with h | h | h | h | h <;> omega
    rcases this with h | h
    · left; rw [h]; norm_num
    · right; rw [h]; norm_num

end YauFirstEigenvalue.Isoparametric
