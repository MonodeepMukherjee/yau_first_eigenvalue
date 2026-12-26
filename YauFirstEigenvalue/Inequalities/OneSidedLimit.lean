module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# No universal lower bound for `T / W` on one side

Let `s` be the signed distance to a great sphere `Sⁿ ⊂ Sⁿ⁺¹` and `f` a function of `s` with
`f' = 1 / cosⁿ s` (`f = tan s` for `n = 2`). The level sets are umbilic with principal curvatures
`tan s`, so `∇²f` has the eigenvalues `f'' = n tan s f'` and `-tan s f'` (`n` times). It is
trace-free: `f` is harmonic, and `|∇²f|² = n (n + 1) tan² s |∇f|²`.

* `hasDerivAt_profile`: the formula for `f''`.
* `hessian_profile`: the trace and the norm of `∇²f`.
* `thin_region`: `T ≤ n (n + 1) tan² ε W` in every region of the slab `|s| ≤ ε`.
* `no_universal_constant`: if embedded minimal surfaces bound regions in slabs with `ε → 0`, then no
  `c > 0` satisfies `T ≥ c W` for all of them. The doubled great spheres of Kapouleas are such
  surfaces; their existence enters as the family in the hypotheses.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace YauFirstEigenvalue.OneSidedLimit

/-- `f'' = n tan s f'` for `f' = 1 / cosⁿ s`. -/
theorem hasDerivAt_profile (n : ℕ) {s : ℝ} (hs : Real.cos s ≠ 0) :
    HasDerivAt (fun x => (Real.cos x ^ n)⁻¹) (n * Real.tan s * (Real.cos s ^ n)⁻¹) s := by
  have h := ((Real.hasDerivAt_cos s).pow n).inv (pow_ne_zero n hs)
  refine h.congr_deriv ?_
  rw [Real.tan_eq_sin_div_cos]
  rcases n with _ | n
  · simp
  · simp only [Nat.add_sub_cancel, Pi.pow_apply]
    field_simp
    ring

/-- **The Hessian of `f`**, with `t = tan s` and `g = f'`: its trace is zero, and its square norm is
`n (n + 1) t² g²`. -/
theorem hessian_profile (n t g : ℝ) : n * t * g + n * (-(t * g)) = 0 ∧
    (n * t * g) ^ 2 + n * (-(t * g)) ^ 2 = n * (n + 1) * Real.tan (Real.arctan t) ^ 2 * g ^ 2 := by
  rw [Real.tan_arctan]
  constructor <;> ring

/-- **Thin regions have small `T / W`.** `Ω` lies in the slab `|s| ≤ ε`, and `g = |∇f|`. -/
theorem thin_region {X : Type*} [MeasurableSpace X] (m : Measure X) (Ω : Set X)
    (hΩ : MeasurableSet Ω) (s g : X → ℝ) (n : ℕ) {ε : ℝ} (hε : ε < Real.pi / 2)
    (hs : ∀ x ∈ Ω, |s x| ≤ ε)
    (hT : IntegrableOn (fun x => n * (n + 1) * Real.tan (s x) ^ 2 * g x ^ 2) Ω m)
    (hW : IntegrableOn (fun x => g x ^ 2) Ω m) :
    ∫ x in Ω, n * (n + 1) * Real.tan (s x) ^ 2 * g x ^ 2 ∂m ≤
      n * (n + 1) * Real.tan ε ^ 2 * ∫ x in Ω, g x ^ 2 ∂m := by
  rw [← integral_const_mul]
  refine setIntegral_mono_on hT (hW.const_mul _) hΩ fun x hx => ?_
  have h1 := abs_le.1 (hs x hx)
  have hmono : ∀ {a b : ℝ}, -(Real.pi / 2) < a → b < Real.pi / 2 → a ≤ b →
      Real.tan a ≤ Real.tan b := fun ha hb hab => by
    rcases hab.eq_or_lt with h | h
    · rw [h]
    · exact (Real.tan_lt_tan_of_lt_of_lt_pi_div_two ha hb h).le
  have h2 : |Real.tan (s x)| ≤ Real.tan ε := by
    refine abs_le.2 ⟨?_, hmono (by linarith) hε h1.2⟩
    rw [← Real.tan_neg]
    exact hmono (by linarith) (by linarith) h1.1
  have h3 : Real.tan (s x) ^ 2 ≤ Real.tan ε ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  gcongr

/-- **No universal constant on one side.** `T i`, `W i` belong to the function `f` on the thin side
of the `i`-th surface, which lies in the slab `|s| ≤ ε i`. -/
theorem no_universal_constant (n : ℕ) (T W ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hW : ∀ i, 0 < W i) (thin : ∀ i, T i ≤ n * (n + 1) * Real.tan (ε i) ^ 2 * W i) {c : ℝ}
    (hc : ∀ i, c * W i ≤ T i) : c ≤ 0 := by
  have h : ∀ i, c ≤ n * (n + 1) * Real.tan (ε i) ^ 2 := fun i =>
    le_of_mul_le_mul_right ((hc i).trans (thin i)) (hW i)
  have ht : Tendsto (fun i => Real.tan (ε i)) atTop (𝓝 (Real.tan 0)) :=
    ((Real.continuousAt_tan.2 (by simp)).tendsto).comp hε
  have hl : Tendsto (fun i => n * (n + 1) * Real.tan (ε i) ^ 2) atTop (𝓝 0) := by
    simpa using (ht.pow 2).const_mul ((n : ℝ) * (n + 1))
  exact ge_of_tendsto' hl h

end YauFirstEigenvalue.OneSidedLimit
