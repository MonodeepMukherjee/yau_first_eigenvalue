module

public import YauFirstEigenvalue.Inequalities.JacobiIndexCount
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Morse index, spectral flow and nullity of a counterexample

For a closed minimal surface in `S³` let `D`, `M`, `P` be the forms `∫ ∇u·∇v`, `∫ u v`,
`∫ |A|² u v`. The Jacobi form is `D - 2 M - P`, and `D - 2 M - s P`, `0 ≤ s ≤ 1`, joins the form
that detects Laplace eigenvalues below `2` to it.

* `morseIndex_eq_low_add_flow`: `index = dim L + dim F`, where `L` is spanned by the eigenfunctions
  with eigenvalue `≤ 2` and `F` by the solutions of `-Δu - 2u = s |A|² u` with `0 < s < 1`.
* `yau_iff_flow`: so the surface satisfies Yau's conjecture iff `index = 5 + dim F`.
* `finrank_low_le_index`: in every sector, a subspace on which `D ≤ 2 M` has at most the dimension
  of the index. A sector without index has no eigenvalue `≤ 2`.
* `eigenvalue_gt_of_jacobi`: `λ_j > 2 + μ_j` for the `j`-th eigenvalues of `-Δ` and the Jacobi
  operator, in every sector.
* `finrank_nonpos_le_count`: `index + nullity ≤ #{λ ≤ 2 + max |A|²}`.

The forms live on an arbitrary real vector space `E`, which can be the space of all smooth functions
or one symmetry type. The spectral decompositions are hypotheses.
-/

@[expose] public section

namespace YauFirstEigenvalue.JacobiIndex

open Module Submodule

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A subspace that is larger than a complement of `H` meets `H`. -/
theorem exists_mem_inf_ne_zero {N H V : Submodule ℝ E} [FiniteDimensional ℝ N]
    [FiniteDimensional ℝ V] (hNH : N ⊔ H = ⊤) (hlt : finrank ℝ N < finrank ℝ V) :
    ∃ v ∈ V, v ∈ H ∧ v ≠ 0 := by
  by_contra! h
  have hinj : Function.Injective (H.mkQ ∘ₗ V.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    exact Subtype.ext (h v v.2 (by simpa using hv))
  have hsurj : Function.Surjective (H.mkQ ∘ₗ N.subtype) := by
    intro q
    obtain ⟨x, rfl⟩ := H.mkQ_surjective q
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.1 (hNH ▸ mem_top : x ∈ N ⊔ H)
    refine ⟨⟨a, ha⟩, ?_⟩
    simpa [Submodule.Quotient.eq] using hb
  have : FiniteDimensional ℝ (E ⧸ H) := Module.Finite.of_surjective _ hsurj
  have h1 := LinearMap.finrank_le_finrank_of_injective hinj
  have h2 := LinearMap.finrank_le_finrank_of_surjective hsurj
  omega

/-- If `Q` is negative definite on `N` and nonnegative on a complement, its index is `dim N`. -/
theorem morseIndex_eq_finrank {Q : LinearMap.BilinForm ℝ E} {N H : Submodule ℝ E}
    [FiniteDimensional ℝ N] (hN : NegDefOn Q N) (hH : ∀ u ∈ H, 0 ≤ Q u u) (hNH : N ⊔ H = ⊤) :
    morseIndex Q = finrank ℝ N := by
  refine le_antisymm (iSup₂_le fun V hV => ?_) (finrank_le_morseIndex hN)
  by_contra! hlt
  have hlt' : finrank ℝ N < finrank ℝ V := by exact_mod_cast hlt
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨v, hv, hvH, hv0⟩ := exists_mem_inf_ne_zero hNH hlt'
  linarith [hV v hv hv0, hH v hvH]

/-- **Index equals low eigenfunctions plus spectral flow.** `L`: the Rayleigh quotient is `≤ 2`.
`F`: `0 ≤ -Δ - 2 < |A|²`. `H`: `-Δ - 2 ≥ |A|²`. For the eigenfunctions of
`-Δu - 2u = s |A|² u` these are the cases `s ≤ 0`, `0 < s < 1` and `1 ≤ s`; eigenfunctions with
different `s` are orthogonal for both forms. -/
theorem morseIndex_eq_low_add_flow (D M P : LinearMap.BilinForm ℝ E) (L F H : Submodule ℝ E)
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ F]
    (hL : ∀ u ∈ L, D u u ≤ 2 * M u u) (hP : ∀ u ∈ L, u ≠ 0 → 0 < P u u)
    (hF : ∀ u ∈ F, u ≠ 0 → D u u - 2 * M u u < P u u)
    (hH : ∀ u ∈ H, P u u ≤ D u u - 2 * M u u)
    (horth : ∀ u ∈ L, ∀ v ∈ F, (D - 2 • M - P) u v = 0 ∧ (D - 2 • M - P) v u = 0)
    (hdisj : Disjoint L F) (htop : L ⊔ F ⊔ H = ⊤) :
    morseIndex (D - 2 • M - P) = finrank ℝ L + finrank ℝ F := by
  have hneg : NegDefOn (D - 2 • M - P) (L ⊔ F) := by
    intro w hw hw0
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_sup.1 hw
    have hQL := negDefOn_jacobi D M P L hL hP
    have hQF : NegDefOn (D - 2 • M - P) F := fun v hv hv0 => by
      have := hF v hv hv0
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
      linarith
    have hexp : (D - 2 • M - P) (u + v) (u + v)
        = (D - 2 • M - P) u u + (D - 2 • M - P) v v := by
      rw [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
        LinearMap.BilinForm.add_right, (horth u hu v hv).1, (horth u hu v hv).2]
      ring
    rw [hexp]
    by_cases hu0 : u = 0
    · subst hu0
      simpa using hQF v hv (by simpa using hw0)
    · by_cases hv0 : v = 0
      · subst hv0
        simpa using hQL u hu hu0
      · linarith [hQL u hu hu0, hQF v hv hv0]
  have hnn : ∀ u ∈ H, 0 ≤ (D - 2 • M - P) u u := fun u hu => by
    have := hH u hu
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
    linarith
  have hdim := finrank_sup_add_finrank_inf_eq L F
  rw [hdisj.eq_bot, finrank_bot, add_zero] at hdim
  rw [morseIndex_eq_finrank hneg hnn htop, hdim]
  push_cast
  rfl

/-- **Yau's conjecture in terms of the index.** With `dim L = 5 + N`, where `N` counts the
eigenvalues in `(0, 2)`: there are none iff the index is `5` plus the spectral flow. -/
theorem yau_iff_flow (D M P : LinearMap.BilinForm ℝ E) (L F H : Submodule ℝ E) (N : ℕ)
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ F]
    (hL : ∀ u ∈ L, D u u ≤ 2 * M u u) (hP : ∀ u ∈ L, u ≠ 0 → 0 < P u u)
    (hF : ∀ u ∈ F, u ≠ 0 → D u u - 2 * M u u < P u u)
    (hH : ∀ u ∈ H, P u u ≤ D u u - 2 * M u u)
    (horth : ∀ u ∈ L, ∀ v ∈ F, (D - 2 • M - P) u v = 0 ∧ (D - 2 • M - P) v u = 0)
    (hdisj : Disjoint L F) (htop : L ⊔ F ⊔ H = ⊤) (hdim : finrank ℝ L = 5 + N) :
    N = 0 ↔ morseIndex (D - 2 • M - P) = 5 + finrank ℝ F := by
  rw [morseIndex_eq_low_add_flow D M P L F H hL hP hF hH horth hdisj htop, hdim]
  norm_cast
  omega

/-- **Sector criterion.** If the index of a sector is finite, functions of that sector with
Rayleigh quotient `≤ 2` span at most that many dimensions. In particular a sector on which the
Jacobi form is nonnegative has no eigenvalue `≤ 2`. -/
theorem finrank_low_le_index (D M P : LinearMap.BilinForm ℝ E) (V : Submodule ℝ E) (i : ℕ)
    (hV : ∀ u ∈ V, D u u ≤ 2 * M u u) (hP : ∀ u ∈ V, u ≠ 0 → 0 < P u u)
    (hi : morseIndex (D - 2 • M - P) = i) : finrank ℝ V ≤ i := by
  exact_mod_cast hi ▸ finrank_le_morseIndex (negDefOn_jacobi D M P V hV hP)

/-- **Eigenvalue comparison** `λ_j > 2 + μ_j`. `V` carries the eigenfunctions up to `λ_j`, so
`dim V = j + 1`; `N` those of the Jacobi operator below `μ_j`, so `dim N = j`. -/
theorem eigenvalue_gt_of_jacobi (D M P : LinearMap.BilinForm ℝ E) (V N H : Submodule ℝ E)
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ N] {lam mu : ℝ}
    (hM : ∀ u, u ≠ 0 → 0 < M u u) (hP : ∀ u ∈ V, u ≠ 0 → 0 < P u u)
    (hV : ∀ u ∈ V, D u u ≤ lam * M u u)
    (hH : ∀ u ∈ H, mu * M u u ≤ (D - 2 • M - P) u u)
    (hNH : N ⊔ H = ⊤) (hlt : finrank ℝ N < finrank ℝ V) : 2 + mu < lam := by
  obtain ⟨v, hv, hvH, hv0⟩ := exists_mem_inf_ne_zero hNH hlt
  have h1 := hH v hvH
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, nsmul_eq_mul, Nat.cast_ofNat] at h1
  have h2 : 0 < (lam - (2 + mu)) * M v v := by nlinarith [hV v hv, hP v hv hv0]
  linarith [pos_of_mul_pos_left h2 (hM v hv0).le]

/-- **Index plus nullity from above.** `Z` carries index and nullity, `|A|² ≤ a`, and `N` the
eigenfunctions of `-Δ` with eigenvalue `≤ 2 + a`. -/
theorem finrank_nonpos_le_count (D M P : LinearMap.BilinForm ℝ E) (Z N H : Submodule ℝ E)
    [FiniteDimensional ℝ Z] [FiniteDimensional ℝ N] {a : ℝ}
    (hP : ∀ u, P u u ≤ a * M u u) (hZ : ∀ u ∈ Z, (D - 2 • M - P) u u ≤ 0)
    (hH : ∀ u ∈ H, u ≠ 0 → (2 + a) * M u u < D u u) (hNH : N ⊔ H = ⊤) :
    finrank ℝ Z ≤ finrank ℝ N := by
  by_contra! hlt
  obtain ⟨v, hv, hvH, hv0⟩ := exists_mem_inf_ne_zero hNH hlt
  have h1 := hZ v hv
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, nsmul_eq_mul, Nat.cast_ofNat] at h1
  linarith [hH v hvH hv0, hP v]

end YauFirstEigenvalue.JacobiIndex
