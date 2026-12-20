module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic

/-!
# Moment polytopes and the spectrum of torus-equivariant minimal hypersurfaces

Let `T^r` act isometrically on a closed minimal hypersurface `Σⁿ ⊂ Sⁿ⁺¹` with momentum map
`μ : Σ → P ⊂ ℝ^r` onto a convex (Delzant / Newton) polytope `P`. Functions on `Σ` split into
`T^r`-weight spaces indexed by lattice vectors `m ∈ ℤ^r`; on the weight-`m` space the
Laplacian is bounded below by a lattice quadratic form `⟨Q_P m, m⟩`.

We discretise the Duistermaat–Heckman pushforward `μ_*(dvol)` as finitely many atoms
`yᵢ ∈ E` with positive weights `cᵢ`.

## Proved here (unconditionally)

* `firstMoment_eq_zero_iff`: the first moment `∑ cᵢ (yᵢ - y₀)` vanishes iff `y₀` is the
  DH barycenter.
* `lattice_shell_ge`: if every diagonal entry of `Q_P` is at least `n`, every nonzero lattice
  shell satisfies `⟨Q_P m, m⟩ ≥ n`.
* `unit_shell_eq`: the unit lattice weights realise `⟨Q_P eᵢ, eᵢ⟩ = qᵢ`, so with `qᵢ = n` the
  lowest nontrivial shell sits exactly at `n`.
* `clifford_torus_shells`: for the Clifford torus (`Q = 2 I₂`, `n = 2`) the nonzero shells are
  `≥ 2`, with equality at the unit weights.

## Assumed (explicit structure fields, not proved)

`EquivariantMinimalHypersurface` records the Hersch/Takahashi coordinate upper bound under
DH balancing and the weight-space lower bound. `moment_polytope_barycenter_yau` is therefore
**conditional** on these fields and on the width hypothesis `qᵢ ≥ n`; it is not a proof of
Yau's conjecture, which remains open.
-/

@[expose] public section

namespace YauFirstEigenvalue.Tropical

open Finset

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- First moment `∑ cᵢ (yᵢ - y₀)` of a discrete Duistermaat–Heckman measure. -/
def firstMoment {N : ℕ} (c : Fin N → ℝ) (y : Fin N → E) (y₀ : E) : E :=
  ∑ i, c i • (y i - y₀)

theorem firstMoment_eq {N : ℕ} (c : Fin N → ℝ) (y : Fin N → E) (y₀ : E) :
    firstMoment c y y₀ = ∑ i, c i • y i - (∑ i, c i) • y₀ := by
  simp [firstMoment, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]

/-- **DH barycenter.** The first moment vanishes iff `y₀` is the weighted barycenter. -/
theorem firstMoment_eq_zero_iff {N : ℕ} (c : Fin N → ℝ) (y : Fin N → E) (y₀ : E)
    (hc : 0 < ∑ i, c i) :
    firstMoment c y y₀ = 0 ↔ y₀ = (∑ i, c i)⁻¹ • ∑ i, c i • y i := by
  have hne : (∑ i, c i) ≠ 0 := hc.ne'
  rw [firstMoment_eq, sub_eq_zero]
  constructor
  · intro h
    rw [h, smul_smul, inv_mul_cancel₀ hne, one_smul]
  · intro h
    rw [h, smul_smul, mul_inv_cancel₀ hne, one_smul]

/-- Lattice shell value `⟨Q m, m⟩ = ∑ qᵢ mᵢ²` for a diagonal polytope form `Q`. -/
def shell {r : ℕ} (q : Fin r → ℝ) (m : Fin r → ℤ) : ℝ :=
  ∑ i, q i * ((m i : ℝ) ^ 2)

/-- **Lattice shells.** Under the width hypothesis `qᵢ ≥ n > 0`, every nonzero weight has
`⟨Q m, m⟩ ≥ n`. -/
theorem lattice_shell_ge {r : ℕ} (q : Fin r → ℝ) (n : ℝ) (hn : 0 < n)
    (hq : ∀ i, n ≤ q i) (m : Fin r → ℤ) (hm : m ≠ 0) : n ≤ shell q m := by
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra h
    push Not at h
    exact hm (funext h)
  have h1 : (1 : ℝ) ≤ (m i : ℝ) ^ 2 := by
    have h := Int.one_le_abs hi
    have h' : (1 : ℝ) ≤ |(m i : ℝ)| := by exact_mod_cast h
    nlinarith [abs_nonneg (m i : ℝ), sq_abs (m i : ℝ)]
  have hterm : n ≤ q i * (m i : ℝ) ^ 2 := by
    have hqi := hq i
    have hq0 : (0 : ℝ) ≤ q i := by linarith
    have hx0 : (0 : ℝ) ≤ (m i : ℝ) ^ 2 - 1 := by linarith
    nlinarith [mul_nonneg hq0 hx0]
  have hle : q i * (m i : ℝ) ^ 2 ≤ shell q m :=
    Finset.single_le_sum (f := fun j => q j * ((m j : ℝ) ^ 2))
      (fun j _ => mul_nonneg (by linarith [hq j]) (sq_nonneg _)) (Finset.mem_univ i)
  linarith

/-- The unit lattice weight `eᵢ` sits on the shell `qᵢ`. -/
theorem unit_shell_eq {r : ℕ} (q : Fin r → ℝ) (i : Fin r) :
    shell q (Pi.single i 1) = q i := by
  unfold shell
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- Clifford torus `S¹(1/√2) × S¹(1/√2) ⊂ S³`: `Q = 2 I₂`, nonzero shells `≥ 2`, attained. -/
theorem clifford_torus_shells :
    (∀ m : Fin 2 → ℤ, m ≠ 0 → (2 : ℝ) ≤ shell (fun _ => 2) m) ∧
      shell (fun _ : Fin 2 => (2 : ℝ)) (Pi.single 0 1) = 2 :=
  ⟨fun m hm => lattice_shell_ge _ 2 (by norm_num) (fun _ => le_refl _) m hm,
   unit_shell_eq _ 0⟩

/-- A `T^r`-equivariant minimal hypersurface in `Sⁿ⁺¹` with a discretised DH measure. -/
structure EquivariantMinimalHypersurface (r N : ℕ) (E : Type*) [AddCommGroup E]
    [Module ℝ E] where
  n : ℝ
  n_pos : 0 < n
  /-- First nonzero Laplace eigenvalue of `Σ`. -/
  lam1 : ℝ
  /-- First nonzero eigenvalue on `T^r`-invariant functions (reduced orbit-space problem). -/
  lamInv : ℝ
  /-- Diagonal of the polytope form `Q_P`. -/
  q : Fin r → ℝ
  /-- DH atoms and weights. -/
  dhWeight : Fin N → ℝ
  atoms : Fin N → E
  center : E
  mass_pos : 0 < ∑ i, dhWeight i
  /-- Hypothesis (Hersch / Takahashi): balanced coordinates give `λ₁ ≤ n`. -/
  coord_upper : firstMoment dhWeight atoms center = 0 → lam1 ≤ n
  /-- Hypothesis: weight decomposition — `λ₁` is at least the least of the invariant
  eigenvalue and the nonzero lattice shells. -/
  weight_lower : n ≤ lamInv → (∀ m : Fin r → ℤ, m ≠ 0 → n ≤ shell q m) → n ≤ lam1

/-- **Moment-polytope barycenter theorem (conditional).** If the centre is the DH
barycenter, the polytope width gives `qᵢ ≥ n`, and the invariant spectrum is `≥ n`, then
`λ₁(Σ) = n`. -/
theorem moment_polytope_barycenter_yau {r N : ℕ} (H : EquivariantMinimalHypersurface r N E)
    (hbal : H.center = (∑ i, H.dhWeight i)⁻¹ • ∑ i, H.dhWeight i • H.atoms i)
    (hwidth : ∀ i, H.n ≤ H.q i) (hinv : H.n ≤ H.lamInv) : H.lam1 = H.n := by
  have hm : firstMoment H.dhWeight H.atoms H.center = 0 :=
    (firstMoment_eq_zero_iff _ _ _ H.mass_pos).mpr hbal
  have hup := H.coord_upper hm
  have hlow := H.weight_lower hinv
    (fun m hm => lattice_shell_ge H.q H.n H.n_pos hwidth m hm)
  linarith

end YauFirstEigenvalue.Tropical

end
