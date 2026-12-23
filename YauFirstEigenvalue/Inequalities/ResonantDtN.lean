module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Tactic

/-!
# The resonant two-sided Dirichlet-to-Neumann operator of a minimal hypersurface

`Σⁿ ⊂ Sⁿ⁺¹` closed, embedded, minimal. For `u` on `Σ` let `-Δ f = (n+1) f` on both sides with
`f = u` on `Σ`, and let `M u` be the sum of the two outward normal derivatives. Then
`⟨M u, u⟩ = min E(F)` over extensions `F` of `u`, with `E(F) = ∫ |∇F|² - (n+1) F²` on `Sⁿ⁺¹`.

Main result (`bulk_poincare`): if `∫_Σ F = 0` then `E(F) ≥ 0`, i.e.
`∫ |∇F|² ≥ (n+1) ∫ F²` with the mean taken over `Σ` instead of the sphere. So `M ≥ 0` on
mean-zero functions, the exact analogue for `M` of Yau's conjecture for `-Δ_Σ - n`.

Proof. Let `f` have unit normal jump on `Σ` (`E(f, v) = ∫_Σ v`). The two-sided Reilly formula
with `∫_Σ 1 · Δu = 0` gives `n E(f, f) = -∫ |∇²f + f g|² ≤ 0` (`unit_jump_energy_nonpos`), and
`E` is nonnegative on functions of mean zero over the sphere, so it has at most one negative
direction and `f` uses it up.
-/

@[expose] public section

namespace YauFirstEigenvalue.ResonantDtN

/-- Resonant two-sided Reilly formula for the unit-jump potential: `E = ∫|∇f|²`, `F = ∫f²`,
`D = ∫|∇²f|²`, `T` the trace-free part. The boundary terms vanish: opposite normals, `H = 0`, and
`∫_Σ (∂_ν f₁ + ∂_ν f₂) Δu = ∫_Σ Δu = 0`. Hence `n (E - (n+1) F) = -T ≤ 0`. -/
theorem unit_jump_energy_nonpos (n E F D T : ℝ) (hn : 0 < n)
    (hReilly : (n + 1) ^ 2 * F - D = n * E) (hD : D = T + (n + 1) * F) (hT : 0 ≤ T) :
    E - (n + 1) * F ≤ 0 := by
  have h : n * (E - (n + 1) * F) = -T := by linear_combination -hReilly - hD
  by_contra! hpos
  linarith [mul_pos hn hpos]

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **One negative direction.** `E` is a symmetric form, nonnegative on `ker m`. If `f`
represents `ℓ` (`E f v = ℓ v`), `E f f ≤ 0` and `m f ≠ 0`, then `E` is nonnegative on `ker ℓ`. -/
theorem nonneg_on_ker (E : LinearMap.BilinForm ℝ V) (hE : ∀ v w, E v w = E w v)
    (m l : V →ₗ[ℝ] ℝ) (hm : ∀ v, m v = 0 → 0 ≤ E v v) (f : V) (hf : ∀ v, E f v = l v)
    (hff : E f f ≤ 0) (hmf : m f ≠ 0) (v : V) (hv : l v = 0) : 0 ≤ E v v := by
  have hfv : E f v = 0 := (hf v).trans hv
  have hvf : E v f = 0 := (hE v f).trans hfv
  have h := hm (m v • f - m f • v) (by simp [mul_comm])
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hfv,
    hvf] at h
  have h2 : 0 ≤ m v ^ 2 * E f f + m f ^ 2 * E v v := by linarith
  have h3 : 0 ≤ m f ^ 2 * E v v := by nlinarith [mul_nonneg (sq_nonneg (m v)) (neg_nonneg.2 hff)]
  exact nonneg_of_mul_nonneg_right h3 (by positivity)

/-- **Bulk Poincaré inequality with the mean over `Σ`.** `Dir` and `Mass` are `∫⟨∇F,∇G⟩` and
`∫FG` on `Sⁿ⁺¹`, `m = ∫_S`, `l = ∫_Σ`. Inputs: the first eigenvalue `n+1` of the sphere, the
unit-jump potential `f` with its Reilly formula, and `(n+1) ∫_S f = -|Σ| ≠ 0`. -/
theorem bulk_poincare (Dir Mass : LinearMap.BilinForm ℝ V) (hDir : ∀ v w, Dir v w = Dir w v)
    (hMass : ∀ v w, Mass v w = Mass w v) (m l : V →ₗ[ℝ] ℝ) (n area D T : ℝ) (hn : 0 < n)
    (hsphere : ∀ v, m v = 0 → (n + 1) * Mass v v ≤ Dir v v) (f : V)
    (hf : ∀ v, Dir f v - (n + 1) * Mass f v = l v)
    (hReilly : (n + 1) ^ 2 * Mass f f - D = n * Dir f f)
    (hD : D = T + (n + 1) * Mass f f) (hT : 0 ≤ T)
    (harea : 0 < area) (hmf : (n + 1) * m f = -area) (v : V) (hv : l v = 0) :
    (n + 1) * Mass v v ≤ Dir v v := by
  have h := nonneg_on_ker (Dir - (n + 1) • Mass)
    (fun v w => by simp [hDir v w, hMass v w]) m l
    (fun v h0 => by simpa using hsphere v h0) f (fun v => by simpa using hf v)
    (by simpa using unit_jump_energy_nonpos n _ _ D T hn hReilly hD hT)
    (by rintro h0; rw [h0] at hmf; linarith) v hv
  simpa using h

/-- **From the bulk to `Σ`.** If the surface deficit of an eigenfunction dominates `c ≥ 0` times
the bulk deficit of *some* extension, then `n ≤ λ`. The comparison `hcmp` is the open part. -/
theorem le_eigenvalue_of_bulk_comparison (n lam c N Edir Emass : ℝ) (hN : 0 < N) (hc : 0 ≤ c)
    (hbulk : (n + 1) * Emass ≤ Edir)
    (hcmp : c * (Edir - (n + 1) * Emass) ≤ lam * N - n * N) : n ≤ lam := by
  have h : 0 ≤ (lam - n) * N := by
    linarith [mul_nonneg hc (sub_nonneg.2 hbulk)]
  linarith [nonneg_of_mul_nonneg_left h hN]

end YauFirstEigenvalue.ResonantDtN
