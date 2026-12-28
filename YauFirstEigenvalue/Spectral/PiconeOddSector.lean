module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Tactic

/-!
# Picone / Barta argument for the mirror-odd sector (finite weighted graphs)

Discrete analogue of the following fact. Let `Σⁿ ⊂ Sⁿ⁺¹` be minimal and symmetric under the
reflection `σ` in `ν^⊥`. Then `φ = ⟨x, ν⟩` is `σ`-odd with `-Δφ = nφ`, and every `σ`-odd `f`
satisfies `∫|∇f|² ≥ n ∫ f²`. So an eigenfunction with eigenvalue `< n` is `σ`-even.

Here `Σ` is replaced by a finite set `V` with symmetric weights `w` and masses `m`. All theorems
are about finite graphs: **no statement about smooth surfaces is proved, nor is Yau's conjecture**.

* `picone_dirichlet`: `φ > 0` off a Dirichlet set and `Lφ ≥ c m φ` there give `E(f) ≥ c ∑ m f²`.
* `odd_sector_energy`: the same for `σ`-odd `f`. Edges may cross the mirror, provided the
  reflected weight is dominated: `w x (σ y) ≤ w x y` for distinct `x, y` on the same side.
* `eigenfunction_even`, `eigenfunction_invariant_closure`: below `c` every eigenfunction is
  invariant under each such mirror, hence under the group the mirrors generate.
* `eigenfunction_constant`: if that group is transitive, every eigenfunction below `c` is constant.

The side `{φ > 0}` need not be connected. The remaining, open part is the sector invariant under
all mirrors, about which nothing is said here.
-/

@[expose] public section

namespace YauFirstEigenvalue.Spectral.Picone

variable {V : Type*} [Fintype V]

/-- Weighted graph Laplacian (positive sign convention), before dividing by the mass. -/
noncomputable def lap (w : V → V → ℝ) (f : V → ℝ) (x : V) : ℝ :=
  ∑ y, w x y * (f x - f y)

/-- Dirichlet energy, each unordered edge counted once. -/
noncomputable def energy (w : V → V → ℝ) (f : V → ℝ) : ℝ :=
  (1 / 2) * ∑ x, ∑ y, w x y * (f x - f y) ^ 2

/-- Discrete Green formula. -/
theorem green (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x) (g u : V → ℝ) :
    ∑ x, g x * lap w u x = (1 / 2) * ∑ x, ∑ y, w x y * ((u x - u y) * (g x - g y)) := by
  have h1 : ∑ x, g x * lap w u x = ∑ x, ∑ y, w x y * ((u x - u y) * g x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [lap, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have h2 : ∑ x, g x * lap w u x = ∑ x, ∑ y, w x y * ((u y - u x) * g y) := by
    rw [h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hw y x]
  have h3 : ∑ x, ∑ y, w x y * ((u x - u y) * (g x - g y)) =
      ∑ x, ∑ y, w x y * ((u x - u y) * g x) + ∑ x, ∑ y, w x y * ((u y - u x) * g y) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [h3, ← h1, ← h2]
  ring

theorem energy_eq_sum_mul_lap (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x) (f : V → ℝ) :
    energy w f = ∑ x, f x * lap w f x := by
  rw [green w hw, energy]
  congr 1
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- Picone's inequality for an edge and its mirror image. Taking `w₂ = 0` gives the usual
`(p - q)(a²/p - b²/q) ≤ (a - b)²`. Division by zero is harmless since `p = 0` forces `a = 0`. -/
theorem picone_pair (a b p q w₁ w₂ : ℝ) (hp : p = 0 → a = 0) (hq : q = 0 → b = 0)
    (h : 0 ≤ (w₁ - w₂) * (p * q) ∨ a * q = b * p) :
    w₁ * ((p - q) * (a ^ 2 / p - b ^ 2 / q)) + w₂ * ((p + q) * (a ^ 2 / p + b ^ 2 / q)) ≤
      w₁ * (a - b) ^ 2 + w₂ * (a + b) ^ 2 := by
  have cancel : ∀ s t : ℝ, (t = 0 → s = 0) → t * (s ^ 2 / t) = s ^ 2 := by
    intro s t hst
    by_cases ht : t = 0
    · simp [ht, hst ht]
    · field_simp
  have ha := cancel a p hp
  have hb := cancel b q hq
  by_cases hp0 : p = 0
  · have ha0 := hp hp0
    subst hp0 ha0
    apply le_of_eq
    linear_combination (w₁ + w₂) * hb
  by_cases hq0 : q = 0
  · have hb0 := hq hq0
    subst hq0 hb0
    apply le_of_eq
    linear_combination (w₁ + w₂) * ha
  have key : w₁ * (a - b) ^ 2 + w₂ * (a + b) ^ 2 -
      (w₁ * ((p - q) * (a ^ 2 / p - b ^ 2 / q)) + w₂ * ((p + q) * (a ^ 2 / p + b ^ 2 / q))) =
      (w₁ - w₂) * (p * q) * ((a * q - b * p) / (p * q)) ^ 2 := by
    field_simp
    ring
  have hnn : 0 ≤ (w₁ - w₂) * (p * q) * ((a * q - b * p) / (p * q)) ^ 2 := by
    rcases h with h | h
    · exact mul_nonneg h (sq_nonneg _)
    · rw [h]
      simp
  linarith

/-- The zero-order half: a (signed) supersolution tested against `f² / φ`. -/
theorem mass_le_test (w : V → V → ℝ) (m φ f : V → ℝ) (c : ℝ)
    (hsuper : ∀ x, φ x ≠ 0 → c * m x * φ x ^ 2 ≤ φ x * lap w φ x)
    (hf : ∀ x, φ x = 0 → f x = 0) :
    c * ∑ x, m x * f x ^ 2 ≤ ∑ x, f x ^ 2 / φ x * lap w φ x := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases h0 : φ x = 0
  · simp [h0, hf x h0]
  · have h1 := mul_le_mul_of_nonneg_left (hsuper x h0) (sq_nonneg (f x / φ x))
    have e1 : (f x / φ x) ^ 2 * (c * m x * φ x ^ 2) = c * (m x * f x ^ 2) := by
      field_simp
    have e2 : (f x / φ x) ^ 2 * (φ x * lap w φ x) = f x ^ 2 / φ x * lap w φ x := by
      field_simp
    linarith

/-- **Discrete Barta/Picone bound, Dirichlet form.** `φ ≥ 0` is a supersolution where it is
positive, and `f` vanishes where `φ` does. -/
theorem picone_dirichlet (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x) (hw0 : ∀ x y, 0 ≤ w x y)
    (m φ f : V → ℝ) (c : ℝ) (hφ : ∀ x, 0 ≤ φ x)
    (hsuper : ∀ x, 0 < φ x → c * m x * φ x ≤ lap w φ x)
    (hf : ∀ x, φ x = 0 → f x = 0) :
    c * ∑ x, m x * f x ^ 2 ≤ energy w f := by
  refine (mass_le_test w m φ f c (fun x hx => ?_) hf).trans ?_
  · have hpos := lt_of_le_of_ne (hφ x) (Ne.symm hx)
    have := mul_le_mul_of_nonneg_left (hsuper x hpos) (hφ x)
    linarith
  · rw [green w hw, energy]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    have h := picone_pair (f x) (f y) (φ x) (φ y) (w x y) 0 (hf x) (hf y)
      (Or.inl (by simpa using mul_nonneg (hw0 x y) (mul_nonneg (hφ x) (hφ y))))
    linarith

/-- `φ` is an odd ground state for the mirror `σ`: the discrete counterpart of the coordinate
`⟨x, ν⟩` on a minimal hypersurface symmetric under reflection in `ν^⊥`. -/
structure IsMirrorGroundState (w : V → V → ℝ) (m : V → ℝ) (c : ℝ) (σ : Equiv.Perm V)
    (φ : V → ℝ) : Prop where
  /-- `σ` is an involution. -/
  invol : ∀ x, σ (σ x) = x
  /-- `σ` preserves the weights. -/
  w_inv : ∀ x y, w (σ x) (σ y) = w x y
  /-- `σ` preserves the masses. -/
  m_inv : ∀ x, m (σ x) = m x
  /-- `φ` is odd. -/
  odd : ∀ x, φ (σ x) = -φ x
  /-- `φ` vanishes only on the mirror. -/
  zero_fixed : ∀ x, φ x = 0 → σ x = x
  /-- Points on the same side are joined at least as strongly as after reflecting one. -/
  dom : ∀ x y, x ≠ y → 0 < φ x * φ y → w x (σ y) ≤ w x y
  /-- `Lφ ≥ c m φ` where `φ > 0`, and the mirrored inequality where `φ < 0`. -/
  super : ∀ x, c * m x * φ x ^ 2 ≤ φ x * lap w φ x

theorem sum_reflect (σ : Equiv.Perm V) (F : V → V → ℝ) :
    ∑ x, ∑ y, F x y = (1 / 2) * ∑ x, ∑ y, (F x y + F x (σ y)) := by
  have h : ∀ x, ∑ y, F x (σ y) = ∑ y, F x y := fun x => Equiv.sum_comp σ (F x)
  simp only [Finset.sum_add_distrib, h]
  ring

/-- **Odd sector bound.** Every mirror-odd `f` has energy at least `c ∑ m f²`. -/
theorem odd_sector_energy {w : V → V → ℝ} (hw : ∀ x y, w x y = w y x) {m φ : V → ℝ} {c : ℝ}
    {σ : Equiv.Perm V} (h : IsMirrorGroundState w m c σ φ) (f : V → ℝ)
    (hodd : ∀ x, f (σ x) = -f x) :
    c * ∑ x, m x * f x ^ 2 ≤ energy w f := by
  have hf : ∀ x, φ x = 0 → f x = 0 := fun x hx => by
    have h1 := hodd x
    rw [h.zero_fixed x hx] at h1
    linarith
  refine (mass_le_test w m φ f c (fun x _ => h.super x) hf).trans ?_
  rw [green w hw, energy, sum_reflect σ, sum_reflect σ (fun x y => w x y * (f x - f y) ^ 2)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by norm_num)
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  have hsign : 0 ≤ (w x y - w x (σ y)) * (φ x * φ y) ∨ f x * φ y = f y * φ x := by
    rcases lt_trichotomy (φ x * φ y) 0 with hs | hs | hs
    · by_cases hxy : x = σ y
      · right
        rw [hxy, h.odd, hodd]
        ring
      · left
        have hd := h.dom x (σ y) hxy (by rw [h.odd]; linarith)
        rw [h.invol] at hd
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) hs.le
    · left
      simp [hs]
    · by_cases hxy : x = y
      · right
        rw [hxy]
      · left
        exact mul_nonneg (by linarith [h.dom x y hxy hs]) hs.le
  have hp := picone_pair (f x) (f y) (φ x) (φ y) (w x y) (w x (σ y)) (hf x) (hf y) hsign
  have e : f (σ y) ^ 2 / φ (σ y) = -(f y ^ 2 / φ y) := by
    rw [hodd, h.odd, neg_sq, div_neg]
  rw [e, h.odd, hodd]
  linarith

/-- An odd eigenfunction has eigenvalue at least `c`. -/
theorem odd_eigenvalue_ge {w : V → V → ℝ} (hw : ∀ x y, w x y = w y x) {m φ : V → ℝ} {c : ℝ}
    (hm : ∀ x, 0 < m x) {σ : Equiv.Perm V} (h : IsMirrorGroundState w m c σ φ)
    (f : V → ℝ) (lam : ℝ) (hodd : ∀ x, f (σ x) = -f x) (hne : ∃ x, f x ≠ 0)
    (heig : ∀ x, lap w f x = lam * m x * f x) : c ≤ lam := by
  have h1 := odd_sector_energy hw h f hodd
  have h2 : energy w f = lam * ∑ x, m x * f x ^ 2 := by
    rw [energy_eq_sum_mul_lap w hw, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [heig]; ring
  have h3 : 0 < ∑ x, m x * f x ^ 2 := by
    obtain ⟨x, hx⟩ := hne
    exact Finset.sum_pos' (fun y _ => mul_nonneg (hm y).le (sq_nonneg _))
      ⟨x, Finset.mem_univ x, mul_pos (hm x) (by positivity)⟩
  rw [h2] at h1
  exact le_of_mul_le_mul_right h1 h3

/-- **Below `c` every eigenfunction is mirror-even.** -/
theorem eigenfunction_even {w : V → V → ℝ} (hw : ∀ x y, w x y = w y x) {m φ : V → ℝ} {c : ℝ}
    (hm : ∀ x, 0 < m x) {σ : Equiv.Perm V} (h : IsMirrorGroundState w m c σ φ)
    (f : V → ℝ) (lam : ℝ) (hlt : lam < c)
    (heig : ∀ x, lap w f x = lam * m x * f x) (x : V) : f (σ x) = f x := by
  by_contra hx
  have hlapσ : ∀ z, lap w (fun y => f (σ y)) z = lap w f (σ z) := fun z => by
    have hs := Equiv.sum_comp σ (fun y => w (σ z) y * (f (σ z) - f y))
    simp only [lap]
    rw [← hs]
    exact Finset.sum_congr rfl fun y _ => by rw [h.w_inv]
  refine absurd (odd_eigenvalue_ge hw hm h (fun z => f z - f (σ z)) lam (fun z => ?_)
    ⟨x, fun h0 => hx (sub_eq_zero.mp h0).symm⟩ (fun z => ?_)) (not_le.mpr hlt)
  · simp only [h.invol]
    ring
  · have hsub : lap w (fun y => f y - f (σ y)) z = lap w f z - lap w (fun y => f (σ y)) z := by
      simp only [lap, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [hsub, hlapσ, heig, heig, h.m_inv]
    ring

/-- Below `c`, eigenfunctions are invariant under the group generated by all such mirrors. -/
theorem eigenfunction_invariant_closure {w : V → V → ℝ} (hw : ∀ x y, w x y = w y x)
    {m : V → ℝ} {c : ℝ} (hm : ∀ x, 0 < m x) (S : Set (Equiv.Perm V))
    (hS : ∀ σ ∈ S, ∃ φ, IsMirrorGroundState w m c σ φ)
    (f : V → ℝ) (lam : ℝ) (hlt : lam < c) (heig : ∀ x, lap w f x = lam * m x * f x)
    (g : Equiv.Perm V) (hg : g ∈ Subgroup.closure S) : ∀ x, f (g x) = f x := by
  induction hg using Subgroup.closure_induction with
  | mem σ hσ =>
    obtain ⟨φ, hφ⟩ := hS σ hσ
    exact eigenfunction_even hw hm hφ f lam hlt heig
  | one => exact fun x => rfl
  | mul a b _ _ ha hb => exact fun x => (ha (b x)).trans (hb x)
  | inv a _ ha =>
    intro x
    have h1 := ha (a⁻¹ x)
    have h2 : a (a⁻¹ x) = x := a.apply_symm_apply x
    rw [h2] at h1
    exact h1.symm

/-- If the mirrors generate a transitive group, every eigenfunction below `c` is constant:
the first nonzero eigenvalue is at least `c`. -/
theorem eigenfunction_constant {w : V → V → ℝ} (hw : ∀ x y, w x y = w y x)
    {m : V → ℝ} {c : ℝ} (hm : ∀ x, 0 < m x) (S : Set (Equiv.Perm V))
    (hS : ∀ σ ∈ S, ∃ φ, IsMirrorGroundState w m c σ φ)
    (htrans : ∀ x y, ∃ g ∈ Subgroup.closure S, g x = y)
    (f : V → ℝ) (lam : ℝ) (hlt : lam < c) (heig : ∀ x, lap w f x = lam * m x * f x)
    (x y : V) : f x = f y := by
  obtain ⟨g, hg, hxy⟩ := htrans x y
  rw [← hxy, eigenfunction_invariant_closure hw hm S hS f lam hlt heig g hg x]

/-- Path `0 - 1 - 2` with unit weights. -/
def pathWeight : Fin 3 → Fin 3 → ℝ := ![![0, 1, 0], ![1, 0, 1], ![0, 1, 0]]

/-- The hypotheses are satisfiable: the path with mirror `0 ↔ 2`, `φ = (1, 0, -1)`, `c = 1`. -/
theorem path_isMirrorGroundState :
    IsMirrorGroundState pathWeight (fun _ => 1) 1 (Equiv.swap 0 2) ![1, 0, -1] := by
  have s0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := by decide
  have s1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  have s2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
  constructor
  · decide
  · intro x y
    fin_cases x <;> fin_cases y <;> norm_num [s0, s1, s2, pathWeight]
  · intro x
    rfl
  · intro x
    fin_cases x <;> norm_num [s0, s1, s2]
  · intro x
    fin_cases x <;> norm_num [s1]
  · intro x y
    fin_cases x <;> fin_cases y <;> norm_num [s0, s1, s2, pathWeight]
  · intro x
    fin_cases x <;> norm_num [lap, pathWeight, Fin.sum_univ_three]

end YauFirstEigenvalue.Spectral.Picone
