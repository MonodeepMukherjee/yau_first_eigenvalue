module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic

/-!
# Eigenspaces of surfaces with a perfect symmetry group

Let a group `Γ` act by isometries on a closed manifold `Σ`. It acts orthogonally on each eigenspace.
If `Γ` is perfect, this action is trivial in dimension `≤ 2`:

* `eq_one_of_finrank_le_two`: every orthogonal representation of a perfect group on a real space of
  dimension `≤ 2` is trivial. So an eigenvalue of `Σ` of multiplicity `≤ 2` is an eigenvalue of
  `Σ/Γ`.
* `three_le_finrank_of_no_invariant`: an eigenspace without invariant functions has dimension `≥ 3`.
* `commutator_SL_two_five`: the binary icosahedral group `SL(2, 5)` is perfect. It is the
  fundamental group of the Poincaré homology sphere `S³/2I`.

For Yau's conjecture: if a `2I`-invariant minimal surface in `S³` has `λ₁ < 2`, then `λ₁` has
multiplicity at least `3`, or it is already seen on the quotient surface in the Poincaré sphere.
-/

@[expose] public section

open Module Matrix
open scoped InnerProductSpace commutatorElement

namespace YauFirstEigenvalue.PerfectSymmetry

variable {Γ : Type*} [Group Γ]

/-- A homomorphism of a perfect group with commuting values is trivial. -/
theorem eq_one_of_commute {M : Type*} [Monoid M] (hΓ : commutator Γ = ⊤) (φ : Γ →* M)
    (hc : ∀ g h, φ g * φ h = φ h * φ g) (g : Γ) : φ g = 1 := by
  have hle : commutator Γ ≤ φ.toHomUnits.ker := by
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, commutatorElement_def]
    have hab : φ.toHomUnits (a * b) = φ.toHomUnits (b * a) := by
      ext
      simp [hc a b]
    rw [show a * b * a⁻¹ * b⁻¹ = (a * b) * (b * a)⁻¹ by group, map_mul, map_inv, hab,
      mul_inv_cancel]
  have hg : g ∈ φ.toHomUnits.ker := hle (hΓ ▸ Subgroup.mem_top g)
  simpa using congrArg Units.val (MonoidHom.mem_ker.1 hg)

/-- Rotations of a space of dimension `≤ 2` commute. -/
theorem commute_of_rotation {d : ℕ} (hd : d ≤ 2) {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1) (dA : A.det = 1) (dB : B.det = 1) : A * B = B * A := by
  -- a rotation equals its cofactor matrix
  have cof : ∀ C : Matrix (Fin d) (Fin d) ℝ, Cᵀ * C = 1 → C.det = 1 → Cᵀ = C.adjugate := by
    intro C h1 h2
    have h3 : C * C.adjugate = 1 := by rw [mul_adjugate, h2, one_smul]
    calc Cᵀ = Cᵀ * (C * C.adjugate) := by rw [h3, mul_one]
      _ = C.adjugate := by rw [← mul_assoc, h1, one_mul]
  have eA := cof A hA dA
  have eB := cof B hB dB
  match d, hd with
  | 0, _ => exact Subsingleton.elim _ _
  | 1, _ =>
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_one, Fin.sum_univ_one, mul_comm]
  | 2, _ =>
    rw [adjugate_fin_two] at eA eB
    have a1 : A 0 0 = A 1 1 := congrFun (congrFun eA 0) 0
    have a2 : A 1 0 = -A 0 1 := congrFun (congrFun eA 0) 1
    have b1 : B 0 0 = B 1 1 := congrFun (congrFun eB 0) 0
    have b2 : B 1 0 = -B 0 1 := congrFun (congrFun eB 0) 1
    rw [eta_fin_two A, eta_fin_two B, a1, a2, b1, b2, mul_fin_two, mul_fin_two]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The matrices of an orthogonal representation in an orthonormal basis. -/
noncomputable def repMatrix {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ V) (ρ : Γ →* (V ≃ₗᵢ[ℝ] V)) :
    Γ →* Matrix (Fin d) (Fin d) ℝ where
  toFun g := LinearMap.toMatrix b.toBasis b.toBasis (ρ g).toLinearEquiv.toLinearMap
  map_one' := by
    rw [map_one]
    exact LinearMap.toMatrix_id b.toBasis
  map_mul' g h := by
    rw [map_mul, ← LinearMap.toMatrix_comp]
    rfl

omit [FiniteDimensional ℝ V] in
theorem repMatrix_apply {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ V) (ρ : Γ →* (V ≃ₗᵢ[ℝ] V)) (g : Γ)
    (k l : Fin d) : repMatrix b ρ g k l = ⟪b k, ρ g (b l)⟫_ℝ := by
  change LinearMap.toMatrix b.toBasis b.toBasis (ρ g).toLinearEquiv.toLinearMap k l = _
  rw [LinearMap.toMatrix_apply]
  simp [b.repr_apply_apply]

omit [FiniteDimensional ℝ V] in
theorem repMatrix_orth {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ V) (ρ : Γ →* (V ≃ₗᵢ[ℝ] V)) (g : Γ) :
    (repMatrix b ρ g)ᵀ * repMatrix b ρ g = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  calc ∑ k, (repMatrix b ρ g)ᵀ i k * repMatrix b ρ g k j
      = ∑ k, ⟪ρ g (b i), b k⟫_ℝ * ⟪b k, ρ g (b j)⟫_ℝ :=
        Finset.sum_congr rfl fun k _ => by
          rw [transpose_apply, repMatrix_apply, repMatrix_apply, real_inner_comm]
    _ = ⟪ρ g (b i), ρ g (b j)⟫_ℝ := b.sum_inner_mul_inner _ _
    _ = (1 : Matrix _ _ ℝ) i j := by
        rw [LinearIsometryEquiv.inner_map_map, b.inner_eq_ite, Matrix.one_apply]

/-- **Small orthogonal representations of a perfect group are trivial.** -/
theorem eq_one_of_finrank_le_two (hΓ : commutator Γ = ⊤) (ρ : Γ →* (V ≃ₗᵢ[ℝ] V))
    (hV : finrank ℝ V ≤ 2) (g : Γ) (v : V) : ρ g v = v := by
  let b := stdOrthonormalBasis ℝ V
  have hdet : ∀ g, (repMatrix b ρ g).det = 1 := fun g =>
    eq_one_of_commute hΓ (detMonoidHom.comp (repMatrix b ρ)) (fun _ _ => mul_comm _ _) g
  have h1 : repMatrix b ρ g = 1 := eq_one_of_commute hΓ _ (fun g h =>
    commute_of_rotation hV (repMatrix_orth b ρ g) (repMatrix_orth b ρ h) (hdet g) (hdet h)) g
  have h2 : (ρ g).toLinearEquiv.toLinearMap = LinearMap.id := by
    apply (LinearMap.toMatrix b.toBasis b.toBasis).injective
    rw [LinearMap.toMatrix_id]
    exact h1
  exact congrArg (fun f : V →ₗ[ℝ] V => f v) h2

/-- **Multiplicity bound.** An eigenspace without nonzero invariant vectors has dimension `≥ 3`. -/
theorem three_le_finrank_of_no_invariant (hΓ : commutator Γ = ⊤) (ρ : Γ →* (V ≃ₗᵢ[ℝ] V))
    [Nontrivial V] (h0 : ∀ v, (∀ g, ρ g v = v) → v = 0) : 3 ≤ finrank ℝ V := by
  by_contra! h
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact hv (h0 v fun g => eq_one_of_finrank_le_two hΓ ρ (by omega) g v)

/-! ### The binary icosahedral group -/

/-- Upper unipotent matrices over `𝔽₅`. -/
def U (x : ZMod 5) : SpecialLinearGroup (Fin 2) (ZMod 5) := ⟨!![1, x; 0, 1], by simp⟩

/-- Lower unipotent matrices over `𝔽₅`. -/
def L (x : ZMod 5) : SpecialLinearGroup (Fin 2) (ZMod 5) := ⟨!![1, 0; x, 1], by simp⟩

/-- `diag(2, 3)`, of determinant `6 = 1`. -/
def D : SpecialLinearGroup (Fin 2) (ZMod 5) := ⟨!![2, 0; 0, 3], by decide⟩

theorem U_eq (x : ZMod 5) : U x = ⁅D, U (2 * x)⁆ := by
  rw [commutatorElement_def, eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq]
  apply Subtype.ext
  revert x
  decide

theorem L_eq (x : ZMod 5) : L x = ⁅D, L (2 * x)⁆ := by
  rw [commutatorElement_def, eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq]
  apply Subtype.ext
  revert x
  decide

/-- Gauss elimination over `𝔽₅`, entry by entry; `c ^ 3` is the inverse of `c`. -/
theorem elimination : ∀ a b c d : ZMod 5, a * d - b * c = 1 → ∃ w : ZMod 5,
    (1 + (a - 1) * (c - w * a) ^ 3 * (c - w * a) = a) ∧
    ((1 + (a - 1) * (c - w * a) ^ 3 * (c - w * a)) * ((d - w * b - 1) * (c - w * a) ^ 3) +
      (a - 1) * (c - w * a) ^ 3 = b) ∧
    ((c - w * a) * ((d - w * b - 1) * (c - w * a) ^ 3) + 1 = d - w * b) := by decide

theorem eq_LULU (A : SpecialLinearGroup (Fin 2) (ZMod 5)) :
    ∃ x y z w, A = L w * (U x * L y * U z) := by
  have hA := A.det_coe
  rw [det_fin_two] at hA
  obtain ⟨w, h1, h2, h3⟩ := elimination _ _ _ _ hA
  refine ⟨(A 0 0 - 1) * (A 1 0 - w * A 0 0) ^ 3, A 1 0 - w * A 0 0,
    (A 1 1 - w * A 0 1 - 1) * (A 1 0 - w * A 0 0) ^ 3, w, ?_⟩
  apply Subtype.ext
  change A.1 = !![1, 0; w, 1] * (!![1, _; 0, 1] * !![1, 0; _, 1] * !![1, _; 0, 1])
  rw [mul_fin_two, mul_fin_two, mul_fin_two, eta_fin_two A.1]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination -h1
  · linear_combination -h2
  · linear_combination -w * h1
  · linear_combination -h3 - w * h2

/-- **`SL(2, 5)` is perfect.** -/
theorem commutator_SL_two_five : commutator (SpecialLinearGroup (Fin 2) (ZMod 5)) = ⊤ := by
  have hU : ∀ x, U x ∈ commutator (SpecialLinearGroup (Fin 2) (ZMod 5)) := fun x => by
    rw [U_eq]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hL : ∀ x, L x ∈ commutator (SpecialLinearGroup (Fin 2) (ZMod 5)) := fun x => by
    rw [L_eq]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  rw [eq_top_iff]
  intro A _
  obtain ⟨x, y, z, w, rfl⟩ := eq_LULU A
  exact mul_mem (hL w) (mul_mem (mul_mem (hU x) (hL y)) (hU z))

/-- An eigenspace of a `2I`-invariant surface has dimension `≥ 3` or contains only functions that
descend to the quotient by `2I`, which lies in the Poincaré homology sphere. -/
theorem poincare_dichotomy (ρ : SpecialLinearGroup (Fin 2) (ZMod 5) →* (V ≃ₗᵢ[ℝ] V)) :
    3 ≤ finrank ℝ V ∨ ∀ g v, ρ g v = v := by
  by_cases h : 3 ≤ finrank ℝ V
  · exact Or.inl h
  · exact Or.inr fun g v => eq_one_of_finrank_le_two commutator_SL_two_five ρ (by omega) g v

end YauFirstEigenvalue.PerfectSymmetry
