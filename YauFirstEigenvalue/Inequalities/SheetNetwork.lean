module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Networks of sheets: one sign change is enough

Finitely many sheets over a minimal surface are joined by necks in any pattern; `c i j ≥ 0` is the
coupling of the sheets `i` and `j`. Balance says `∑ j, c i j (h i - h j) = κ h i` for the heights.

* `ground_state`: the energy minus `κ ∑ u²` is `½ ∑ c h_i h_j (w_i - w_j)²` with `u = h w`.
* `network_gap`: if `h` changes sign across at most one junction, `κ` is the smallest nonzero
  eigenvalue. So the base surface cuts the stack into two connected pieces, at a single junction.

This contains the ordered stacks of `StackGap` with no sheet at height `0`, but asks for no order.
-/

@[expose] public section

open Finset

namespace YauFirstEigenvalue.Network

variable {V : Type*} [Fintype V] {c : V → V → ℝ} {h : V → ℝ} {κ : ℝ}

/-- Energy minus `κ` times the square norm. -/
noncomputable def form (c : V → V → ℝ) (κ : ℝ) (u : V → ℝ) : ℝ :=
  (∑ i, ∑ j, c i j * (u i - u j) ^ 2) / 2 - κ * ∑ i, u i ^ 2

/-- The ground state substitution `u = h w`. -/
theorem ground_state (hsymm : ∀ i j, c i j = c j i) (h0 : ∀ i, h i ≠ 0)
    (hbal : ∀ i, ∑ j, c i j * (h i - h j) = κ * h i) (u : V → ℝ) :
    form c κ u = (∑ i, ∑ j, c i j * (h i * h j) * (u i / h i - u j / h j) ^ 2) / 2 := by
  have h1 : ∑ i, ∑ j, c i j * (h i - h j) * (u i ^ 2 / h i) = κ * ∑ i, u i ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_mul, hbal i]
    field_simp [h0 i]
  have h2 : ∑ i, ∑ j, c i j * (h j - h i) * (u j ^ 2 / h j) = κ * ∑ i, u i ^ 2 := by
    rw [sum_comm, ← h1]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hsymm j i]
  have h3 : ∑ i, ∑ j, c i j * (u i - u j) ^ 2 =
      ∑ i, ∑ j, c i j * (h i * h j) * (u i / h i - u j / h j) ^ 2
        + ∑ i, ∑ j, c i j * (h i - h j) * (u i ^ 2 / h i)
        + ∑ i, ∑ j, c i j * (h j - h i) * (u j ^ 2 / h j) := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have := h0 i
    have := h0 j
    field_simp
    ring
  rw [form, h3, h1, h2]
  ring

/-- For `u` of mean zero, constants split off. -/
theorem form_split (s t : ℝ) {u : V → ℝ} (hu : ∑ i, u i = 0) :
    form c κ (fun i => s + t * u i) = t ^ 2 * form c κ u - κ * s ^ 2 * Fintype.card V := by
  have h1 : ∑ i, ∑ j, c i j * (s + t * u i - (s + t * u j)) ^ 2
      = t ^ 2 * ∑ i, ∑ j, c i j * (u i - u j) ^ 2 := by
    simp only [mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h2 : ∑ i, (s + t * u i) ^ 2 = s ^ 2 * Fintype.card V + t ^ 2 * ∑ i, u i ^ 2 := by
    have : ∀ i, (s + t * u i) ^ 2 = s ^ 2 + 2 * s * t * u i + t ^ 2 * u i ^ 2 := fun i => by ring
    simp only [this, sum_add_distrib, ← mul_sum, hu, sum_const, card_univ, nsmul_eq_mul]
    ring
  rw [form, h1, h2, form]
  ring

/-- **One sign change is enough.** If the balanced heights change sign across at most the junction
`{a, b}`, then `κ ∑ u² ≤ ½ ∑ c (u i - u j)²` for all `u` of mean zero. -/
theorem network_gap (hsymm : ∀ i j, c i j = c j i) (hc : ∀ i j, 0 ≤ c i j) (hκ : 0 ≤ κ)
    (h0 : ∀ i, h i ≠ 0) (hbal : ∀ i, ∑ j, c i j * (h i - h j) = κ * h i) (a b : V)
    (hone : ∀ i j, c i j ≠ 0 → h i * h j < 0 → (i = a ∧ j = b) ∨ (i = b ∧ j = a))
    {u : V → ℝ} (hu : ∑ i, u i = 0) :
    κ * ∑ i, u i ^ 2 ≤ (∑ i, ∑ j, c i j * (u i - u j) ^ 2) / 2 := by
  have key : ∀ v : V → ℝ, (h a * h b < 0 → v a / h a = v b / h b) → 0 ≤ form c κ v := by
    intro v hv
    rw [ground_state hsymm h0 hbal]
    refine div_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ => ?_) zero_le_two
    rcases eq_or_ne (c i j) 0 with hz | hz
    · simp [hz]
    rcases lt_or_ge (h i * h j) 0 with hneg | hpos
    · rcases hone i j hz hneg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [hv hneg]
      · simp [hv (by linarith [mul_comm (h i) (h j)])]
    · exact mul_nonneg (mul_nonneg (hc i j) hpos) (sq_nonneg _)
  suffices 0 ≤ form c κ u by unfold form at this; linarith
  by_cases hab : h a * h b < 0
  · set p := 1 / h a - 1 / h b with hp
    set q := u a / h a - u b / h b with hq
    have hp0 : p ≠ 0 := by
      intro hz
      have : h a = h b := by
        have := h0 a
        have := h0 b
        rw [hp, sub_eq_zero] at hz
        field_simp at hz
        linarith
      rw [this] at hab
      nlinarith [mul_self_nonneg (h b)]
    have h1 := key (fun i => q + -p * u i) fun _ => by
      rw [add_div, add_div, hp, hq]
      ring
    rw [form_split q (-p) hu] at h1
    have h2 : 0 ≤ κ * q ^ 2 * Fintype.card V := by positivity
    have h3 : 0 ≤ (-p) ^ 2 * form c κ u := by linarith
    exact nonneg_of_mul_nonneg_right h3 (by have := neg_ne_zero.2 hp0; positivity)
  · exact key u fun hlt => absurd hlt hab

end YauFirstEigenvalue.Network
