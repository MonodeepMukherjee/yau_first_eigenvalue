module

public import YauFirstEigenvalue.Inequalities.HalfTorusPencil
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The spectral gap of crossing Clifford tori, and Yau's bound for high genus

Let `W_k` be the union of the `k` Clifford tori `{θ₂ - θ₁ ∈ (π / k) ℤ}`, the limit of the
desingularizations of Choe-Soret and Kapouleas-Wiygul.

* `clifford_gap`: `W_k` has no eigenvalue in `(0, 4)` except `2`, and `2` only occurs in the
  sectors `e^{±ix}`.
* `Mode.eq_coordinates`: there the eigenfunctions are `A cos y + B e^{ijφ} sin y`, that is, the
  restrictions of the coordinates `z₁`, `z₂` or their conjugates. So `2` has multiplicity `4`.
* `eventually_first_eigenvalue_eq_two`: if closed surfaces have the eigenvalue `2` with multiplicity
  at least `4`, and their fifth nonzero eigenvalue has a limit inferior above `2`, then
  `λ₁ = 2` for all but finitely many of them.

The passage from `W_k` to the smooth surfaces (lower semicontinuity of eigenvalues) is argued in
`results_gluing/HIGH_GENUS.md` and is not formalized.
-/

@[expose] public section

open Real Set Finset Filter
open Complex (I)

namespace YauFirstEigenvalue.Pencil

variable {ι : Type*} [Fintype ι]

/-- At `λ = 2` in the sectors `j = ±1` every mode is a combination of coordinates. -/
theorem Mode.eq_coordinates {w φ : ι → ℝ} {j : ℤ} {u v : ι → ℝ → ℂ} (hj : j ^ 2 = 1)
    (h : Mode w φ j 2 u v) :
    ∃ A B : ℂ, ∀ a y, u a y = A * (cos y : ℝ) + B * Complex.exp (j * φ a * I) * (sin y : ℝ) := by
  obtain ⟨A, hA⟩ := h.left
  obtain ⟨B, hB⟩ := h.right
  have hκ : (j : ℝ) ^ 2 - 2 = -1 ^ 2 := by
    have : (j : ℝ) ^ 2 = 1 := by exact_mod_cast hj
    rw [this]; norm_num
  have hb : Basis ((j : ℝ) ^ 2 - 2) cos sin := by
    rw [hκ]
    simpa using basis_cos one_pos
  refine ⟨A, B, fun a y => ?_⟩
  have h1 := (hb.repr (h.deriv a) (h.deriv₂ a) (π / 2)).1
  rw [hB a, cos_pi_div_two, sin_pi_div_two] at h1
  rw [(hb.repr (h.deriv a) (h.deriv₂ a) y).1, hA a, h1]
  push_cast
  ring

/-- The forces of `W_k` vanish in the sectors `±1` for `k ≥ 1`. -/
theorem force_clifford (k : ℕ) (hk : 0 < k) :
    force (fun _ : Fin (2 * k) => 1) (fun a => π * a / k) 1 = 0 := by
  have : Nonempty (Fin (2 * k)) := ⟨⟨0, by lia⟩⟩
  have h := (pencil_eq_two_iff fun _ => one_pos).1 (lamOne_clifford k hk)
  simpa [force] using h

/-- **Spectral gap of the crossing tori.** Below `4` the only eigenvalues of `W_k` are `0` and `2`,
and `2` belongs to the sectors `j = ±1`. -/
theorem clifford_gap (k : ℕ) (hk : 0 < k) {j : ℤ} {lam : ℝ} {u v : Fin (2 * k) → ℝ → ℂ}
    (h : Mode (fun _ : Fin (2 * k) => 1) (fun a => π * a / k) j lam u v) (hne : ∃ a y, u a y ≠ 0)
    (h0 : 0 < lam) (h4 : lam < 4) : lam = 2 ∧ (j = 1 ∨ j = -1) := by
  have : Nonempty (Fin (2 * k)) := ⟨⟨0, by lia⟩⟩
  obtain ⟨a, y, hne⟩ := hne
  set w : Fin (2 * k) → ℝ := fun _ => 1
  set φ : Fin (2 * k) → ℝ := fun a => π * a / k
  have hw : ∀ a, 0 < w a := fun _ => one_pos
  have hW : 0 < ∑ a, w a := sum_pos (fun a _ => hw a) univ_nonempty
  have hj2 : (0 : ℝ) ≤ (j : ℝ) ^ 2 := sq_nonneg _
  have hF := norm_force_le (φ := φ) hw j
  rcases (by omega : j = 0 ∨ (j = 1 ∨ j = -1) ∨ (2 ≤ j ∨ j ≤ -2)) with rfl | hj | hj
  · obtain ⟨c, s, hb, hs, hc0, -, -⟩ := exists_basis (κ := ((0 : ℤ) : ℝ) ^ 2 - lam) (by linarith)
    refine absurd (h.eq_zero hb hs (fun heq => ?_) a y) hne
    have h1 : ‖force w φ 0‖ = ∑ a, w a := by
      have : force w φ 0 = ((∑ a, w a : ℝ) : ℂ) := by simp [force]
      rw [this, Complex.norm_real, Real.norm_of_nonneg hW.le]
    have h3 := hc0 (by simpa using h0)
    rw [h1, mul_pow] at heq
    nlinarith [pow_pos hW 2]
  · refine ⟨?_, hj⟩
    have hj1 : (j : ℝ) ^ 2 = 1 := by rcases hj with rfl | rfl <;> norm_num
    have hS : ‖force w φ j‖ = 0 := by
      rcases hj with rfl | rfl
      · rw [force_clifford k hk, norm_zero]
      · rw [norm_force_neg_one, force_clifford k hk, norm_zero]
    by_contra hl
    rcases lt_or_ge lam 2 with hlt | hge
    · obtain ⟨c, s, hb, hs, -, -, hc1⟩ := exists_basis (κ := (j : ℝ) ^ 2 - lam) (by linarith)
      refine absurd (h.eq_zero hb hs (fun heq => ?_) a y) hne
      have h1 := hc1 0 (by simp) (by
        rw [arccos_zero, show 2 / π * (π / 2) = 1 by field_simp]; linarith)
      rw [hS] at heq
      have := pow_pos (mul_pos h1 hW) 2
      linarith
    · have hgt : 2 < lam := lt_of_le_of_ne hge (Ne.symm hl)
      obtain ⟨μ, hμ, hμ2⟩ : ∃ μ : ℝ, 0 < μ ∧ μ ^ 2 = lam - 1 :=
        ⟨√(lam - 1), sqrt_pos.2 (by linarith), sq_sqrt (by linarith)⟩
      have hb := basis_cos hμ
      rw [show -μ ^ 2 = (j : ℝ) ^ 2 - lam by rw [hj1, hμ2]; ring] at hb
      have hm1 : 1 < μ := by nlinarith
      have hm2 : μ < 2 := by nlinarith
      have hπ := pi_pos
      refine absurd (h.eq_zero hb (div_pos (sin_pos_of_pos_of_lt_pi (by positivity)
        (by nlinarith)) hμ) (fun heq => ?_) a y) hne
      have h1 : cos (μ * (π / 2)) < 0 :=
        cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by nlinarith)
      rw [hS] at heq
      have := pow_pos (mul_pos_of_neg_of_neg h1 (neg_neg_of_pos hW)) 2
      nlinarith
  · have hj4 : (4 : ℝ) ≤ (j : ℝ) ^ 2 := by
      rcases hj with hj | hj
      · have : (2 : ℝ) ≤ j := by exact_mod_cast hj
        nlinarith
      · have : (j : ℝ) ≤ -2 := by exact_mod_cast hj
        nlinarith
    obtain ⟨c, s, hb, hs, -, hc2, -⟩ := exists_basis (κ := (j : ℝ) ^ 2 - lam) (by linarith)
    refine absurd (h.eq_zero hb hs (fun heq => ?_) a y) hne
    have h3 := mul_lt_mul_of_pos_right (hc2 (by linarith)) hW
    rw [one_mul] at h3
    have := pow_lt_pow_left₀ (hF.trans_lt h3) (norm_nonneg _) two_ne_zero
    linarith

/-- **No room for a fifth low eigenvalue.** `lam l` lists the eigenvalues of the `l`-th surface in
increasing order with multiplicity. If `2` occurs at four positions `≥ 1` and `lam l 5` has a limit
inferior above `2`, then `lam l 1 = 2` for all large `l`. -/
theorem eventually_first_eigenvalue_eq_two {lam : ℕ → ℕ → ℝ} (hmono : ∀ l, Monotone (lam l))
    (hcoord : ∀ l, ∃ s : Finset ℕ, s.card = 4 ∧ ∀ i ∈ s, 1 ≤ i ∧ lam l i = 2)
    {g : ℝ} (hg : 2 < g) (hlim : ∀ᶠ l in atTop, g ≤ lam l 5) :
    ∀ᶠ l in atTop, lam l 1 = 2 := by
  filter_upwards [hlim] with l hl
  obtain ⟨s, hs, h⟩ := hcoord l
  have hsub : s ⊆ Finset.Icc 1 4 := fun i hi => by
    rw [Finset.mem_Icc]
    refine ⟨(h i hi).1, ?_⟩
    by_contra! h5
    have := hmono l (show 5 ≤ i by omega)
    linarith [(h i hi).2]
  have heq : s = Finset.Icc 1 4 := Finset.eq_of_subset_of_card_le hsub (by simp [hs])
  exact (h 1 (by simp [heq])).2

end YauFirstEigenvalue.Pencil
