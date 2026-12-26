module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Positivity
public import Mathlib.Basic.Real.Basic

/-!
# Stacked sheets: the balanced heights are the first coupling mode

`N + 1` nearly parallel sheets `0, …, N` over a Clifford torus are joined by many small necks. In
the limit the necks between the sheets `i - 1` and `i` act as a coupling of strength `c i > 0`, and
balancing says that the heights `h` satisfy `L h = κ h` with `κ = 2 + |A|² = 4`, where `L` is the
Laplacian of the weighted path.

* `chain_gap`: since the sheets are ordered, `κ` is the *smallest* nonzero eigenvalue of `L`.
* `stack_mode`: a mode of the stack with `lam < μ + κ` is the same on all sheets.
* `unordered_stack`: without the ordering this fails: the balanced heights `1, -2, 1` allow the
  eigenvalue `4 / 3 < 2`.
* `stack_clifford`: over the Clifford torus the stack has no eigenvalue in `(0, 4)` except `2`.
-/

@[expose] public section

open Finset

namespace YauFirstEigenvalue.Stack

/-- The Laplacian of a path with the coupling `c i` between the sites `i - 1` and `i`. -/
def lap (c u : ℕ → ℝ) (i : ℕ) : ℝ := c i * (u i - u (i - 1)) + c (i + 1) * (u i - u (i + 1))

/-- Partial sums of `L u` are fluxes. -/
theorem sum_lap {c : ℕ → ℝ} (h0 : c 0 = 0) (u : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range (n + 1), lap c u i = -(c (n + 1) * (u (n + 1) - u n)) := by
  induction n with
  | zero => simp [lap, h0]; ring
  | succ n ih => rw [sum_range_succ, ih]; simp only [lap, Nat.add_sub_cancel]; ring

/-- Summation by parts. -/
theorem sum_sq (u : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range (n + 1), u i ^ 2 = u n * ∑ i ∈ range (n + 1), u i
      - ∑ i ∈ range n, (∑ j ∈ range (i + 1), u j) * (u (i + 1) - u i) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ _ (n + 1),
      sum_range_succ (fun i => (∑ j ∈ range (i + 1), u j) * (u (i + 1) - u i)) n]
    ring

/-- The quadratic form of `L`. -/
theorem sum_mul_lap {c : ℕ → ℝ} (h0 : c 0 = 0) (u : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range (n + 1), u i * lap c u i = ∑ i ∈ range n, c (i + 1) * (u (i + 1) - u i) ^ 2
      - u n * (c (n + 1) * (u (n + 1) - u n)) := by
  induction n with
  | zero => simp [lap, h0]; ring
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ _ n]; simp only [lap, Nat.add_sub_cancel]; ring

/-- The pointwise inequality behind Barta's method. -/
theorem barta_step {a b H K : ℝ} (hH : H < 0) (hK : K < 0) :
    (H - K) * (a ^ 2 / H - b ^ 2 / K) ≤ (a - b) ^ 2 := by
  have h : (a - b) ^ 2 - (H - K) * (a ^ 2 / H - b ^ 2 / K) = (a * K - b * H) ^ 2 / (H * K) := by
    have := hH.ne
    have := hK.ne
    field_simp
    ring
  have : 0 ≤ (a * K - b * H) ^ 2 / (H * K) :=
    div_nonneg (sq_nonneg _) (mul_pos_of_neg_of_neg hH hK).le
  linarith

variable {N : ℕ} {c h : ℕ → ℝ} {κ : ℝ}

/-- **Ordered balanced heights are the first coupling mode.** If `h` is strictly increasing and
`L h = κ h` on the sheets `0, …, N`, then `κ ∑ u² ≤ ∑ c (Δu)²` whenever `∑ u = 0`. -/
theorem chain_gap (h0 : c 0 = 0) (hN : c (N + 1) = 0) (hc : ∀ i < N, 0 < c (i + 1)) (hκ : 0 < κ)
    (hh : ∀ i < N, h i < h (i + 1)) (hbal : ∀ i ≤ N, lap c h i = κ * h i)
    {u : ℕ → ℝ} (hu : ∑ i ∈ range (N + 1), u i = 0) :
    κ * ∑ i ∈ range (N + 1), u i ^ 2 ≤ ∑ i ∈ range N, c (i + 1) * (u (i + 1) - u i) ^ 2 := by
  set H : ℕ → ℝ := fun n => ∑ i ∈ range n, h i with hHdef
  set U : ℕ → ℝ := fun n => ∑ i ∈ range n, u i with hUdef
  have hflux : ∀ n ≤ N, κ * H (n + 1) = -(c (n + 1) * (h (n + 1) - h n)) := fun n hn => by
    rw [← sum_lap h0, hHdef, mul_sum]
    exact sum_congr rfl fun i hi => (hbal i (by have := mem_range.1 hi; omega)).symm
  have hneg : ∀ n < N, H (n + 1) < 0 := fun n hn => by
    have := mul_pos (hc n hn) (sub_pos.2 (hh n hn))
    have := hflux n hn.le
    by_contra! hge
    nlinarith [mul_nonneg hκ.le hge]
  have hHN : H (N + 1) = 0 := by
    have := hflux N le_rfl
    rw [hN] at this
    simpa [hκ.ne'] using this
  have hsH : ∀ n, H (n + 1) = H n + h n := fun n => sum_range_succ _ _
  have hsU : ∀ n, U (n + 1) = U n + u n := fun n => sum_range_succ _ _
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · have : u 0 = 0 := by simpa using hu
    simp [this]
  have key : ∀ n < N, h (n + 1) * (U (n + 1) ^ 2 / H (n + 1))
      - ∑ i ∈ range (n + 1), (h (i + 1) - h i) * (U (i + 1) ^ 2 / H (i + 1))
      ≤ ∑ i ∈ range (n + 1), u i ^ 2 := by
    intro n
    induction n with
    | zero =>
      intro hn
      have hne : h 0 ≠ 0 := by have := hneg 0 hn; simp [hHdef] at this; exact this.ne
      simp only [zero_add, range_one, sum_singleton, hHdef, hUdef]
      apply le_of_eq
      field_simp
      ring
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := barta_step (a := U (n + 2)) (b := U (n + 1)) (hneg (n + 1) hn) (hneg n (by omega))
      have e1 := hsH (n + 1)
      have e2 := hsU (n + 1)
      rw [show H (n + 1 + 1) - H (n + 1) = h (n + 1) by linarith,
        show U (n + 2) - U (n + 1) = u (n + 1) by rw [e2]; ring] at h2
      rw [sum_range_succ _ (n + 1), sum_range_succ _ (n + 1)]
      have e3 : U (n + 1 + 1) = U (n + 2) := rfl
      rw [e3]
      linarith
  have hA : -∑ i ∈ range N, (h (i + 1) - h i) * (U (i + 1) ^ 2 / H (i + 1))
      ≤ ∑ i ∈ range (N + 1), u i ^ 2 := by
    have h1 := key (N - 1) (by omega)
    rw [Nat.sub_add_cancel hpos] at h1
    have h2 : H N < 0 := by simpa [Nat.sub_add_cancel hpos] using hneg (N - 1) (by omega)
    have e1 := hsH N
    have e2 := hsU N
    have e3 : U (N + 1) = 0 := hu
    rw [sum_range_succ _ N, show u N = -U N by linarith]
    have : h N * (U N ^ 2 / H N) = -U N ^ 2 := by
      rw [show h N = -H N by linarith]
      field_simp [h2.ne]
    linarith
  have hB : κ * ∑ i ∈ range (N + 1), u i ^ 2
      ≤ (∑ i ∈ range N, c (i + 1) * (u (i + 1) - u i) ^ 2) / 2
        + κ * (-∑ i ∈ range N, (h (i + 1) - h i) * (U (i + 1) ^ 2 / H (i + 1))) / 2 := by
    rw [sum_sq, hu, mul_zero, zero_sub, ← sum_neg_distrib, ← sum_neg_distrib, mul_sum, mul_sum,
      sum_div, sum_div, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have hi := mem_range.1 hi
    have hc' := hc i hi
    have hH := hneg i hi
    have hf := hflux i hi.le
    have e : κ * -((h (i + 1) - h i) * (U (i + 1) ^ 2 / H (i + 1)))
        = (κ * U (i + 1)) ^ 2 / c (i + 1) := by
      rw [show h (i + 1) - h i = -(κ * H (i + 1)) / c (i + 1) by rw [hf]; field_simp]
      field_simp [hH.ne]
    rw [e]
    have : 0 ≤ (c (i + 1) * (u (i + 1) - u i) + κ * U (i + 1)) ^ 2 / c (i + 1) := by positivity
    have e' : (c (i + 1) * (u (i + 1) - u i) + κ * U (i + 1)) ^ 2 / c (i + 1)
        = c (i + 1) * (u (i + 1) - u i) ^ 2 + 2 * (κ * (U (i + 1) * (u (i + 1) - u i)))
          + (κ * U (i + 1)) ^ 2 / c (i + 1) := by
      field_simp
      ring
    have e4 : κ * -((∑ j ∈ range (i + 1), u j) * (u (i + 1) - u i))
        = -(κ * (U (i + 1) * (u (i + 1) - u i))) := by simp [hUdef]
    rw [e4]
    linarith
  have := mul_le_mul_of_nonneg_left hA hκ.le
  linarith

/-- **Low modes of a stack are the same on every sheet.** `μ` is the eigenvalue of the base. -/
theorem stack_mode (h0 : c 0 = 0) (hN : c (N + 1) = 0) (hc : ∀ i < N, 0 < c (i + 1)) (hκ : 0 < κ)
    (hh : ∀ i < N, h i < h (i + 1)) (hbal : ∀ i ≤ N, lap c h i = κ * h i)
    {μ lam : ℝ} {u : ℕ → ℝ} (hmode : ∀ i ≤ N, μ * u i + lap c u i = lam * u i)
    (hne : ∃ i ≤ N, u i ≠ 0) (hlt : lam < μ + κ) : lam = μ ∧ ∀ i ≤ N, u i = u 0 := by
  have hL : ∀ i ∈ range (N + 1), lap c u i = (lam - μ) * u i := fun i hi => by
    linarith [hmode i (by have := mem_range.1 hi; omega)]
  have hflux := sum_lap h0 u N
  have hform := sum_mul_lap h0 u N
  rw [hN, zero_mul, neg_zero, sum_congr rfl hL, ← mul_sum] at hflux
  rw [hN, zero_mul, mul_zero, sub_zero, sum_congr rfl fun i hi => by rw [hL i hi]] at hform
  have hform' : (lam - μ) * ∑ i ∈ range (N + 1), u i ^ 2
      = ∑ i ∈ range N, c (i + 1) * (u (i + 1) - u i) ^ 2 := by
    rw [← hform, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  obtain ⟨k, hk, hk0⟩ := hne
  have hsq : 0 < ∑ i ∈ range (N + 1), u i ^ 2 :=
    sum_pos' (fun i _ => sq_nonneg _) ⟨k, by simp; omega, by positivity⟩
  rcases mul_eq_zero.1 hflux with hl | hs
  · refine ⟨by linarith, fun i hi => ?_⟩
    rw [hl, zero_mul] at hform'
    have hz := (sum_eq_zero_iff_of_nonneg fun i hi =>
      mul_nonneg (hc i (mem_range.1 hi)).le (sq_nonneg _)).1 hform'.symm
    induction i with
    | zero => rfl
    | succ i ih =>
      have h1 := hz i (mem_range.2 (by omega))
      have h2 := pow_eq_zero_iff two_ne_zero |>.1
        ((mul_eq_zero.1 h1).resolve_left (hc i (by omega)).ne')
      linarith [ih (by omega)]
  · have := chain_gap h0 hN hc hκ hh hbal hs
    rw [← hform'] at this
    have := le_of_mul_le_mul_right this hsq
    linarith

/-- **Spectral gap of stacked Clifford tori.** On the Fourier mode `(p, q)` the torus has the
eigenvalue `2 (p² + q²)`. A stack balanced with `κ = 4` has only `0` and `2` below `4`. -/
theorem stack_clifford (h0 : c 0 = 0) (hN : c (N + 1) = 0) (hc : ∀ i < N, 0 < c (i + 1))
    (hh : ∀ i < N, h i < h (i + 1)) (hbal : ∀ i ≤ N, lap c h i = 4 * h i)
    {p q : ℤ} {lam : ℝ} {u : ℕ → ℝ}
    (hmode : ∀ i ≤ N, 2 * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) * u i + lap c u i = lam * u i)
    (hne : ∃ i ≤ N, u i ≠ 0) (hlt : lam < 4) :
    (lam = 0 ∨ lam = 2) ∧ ∀ i ≤ N, u i = u 0 := by
  have hpq : (0 : ℝ) ≤ (p : ℝ) ^ 2 + (q : ℝ) ^ 2 := by positivity
  obtain ⟨rfl, hu⟩ := stack_mode h0 hN hc four_pos hh hbal hmode hne (by linarith)
  refine ⟨?_, hu⟩
  have h1 : p ^ 2 + q ^ 2 < 2 := by exact_mod_cast (by linarith : (p : ℝ) ^ 2 + (q : ℝ) ^ 2 < 2)
  have h2 : 0 ≤ p ^ 2 + q ^ 2 := by positivity
  rcases (by omega : p ^ 2 + q ^ 2 = 0 ∨ p ^ 2 + q ^ 2 = 1) with h | h
  · left
    have : (p : ℝ) ^ 2 + (q : ℝ) ^ 2 = 0 := by exact_mod_cast h
    rw [this, mul_zero]
  · right
    have : (p : ℝ) ^ 2 + (q : ℝ) ^ 2 = 1 := by exact_mod_cast h
    rw [this, mul_one]

/-- **The ordering is needed.** With both couplings `4 / 3` the heights `1, -2, 1` are balanced, but
`1, 0, -1` is a mode with eigenvalue `4 / 3 < 2`. -/
theorem unordered_stack : ∃ c h u : ℕ → ℝ, c 0 = 0 ∧ c 3 = 0 ∧ (∀ i < 2, 0 < c (i + 1)) ∧
    (∀ i ≤ 2, lap c h i = 4 * h i) ∧ (∀ i ≤ 2, lap c u i = 4 / 3 * u i) ∧ u 0 ≠ 0 := by
  refine ⟨fun i => if i = 1 ∨ i = 2 then 4 / 3 else 0, fun i => if i = 1 then -2 else 1,
    fun i => 1 - i, by simp, by simp, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, by simp⟩
  all_goals interval_cases i <;> norm_num [lap]

end YauFirstEigenvalue.Stack
