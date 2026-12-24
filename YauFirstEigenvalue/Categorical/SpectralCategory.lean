module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Tactic

/-!
# The category of spectral objects

A *spectral object* is a real vector space with an endomorphism `T` (read `T = -Δ`), that is, an
algebra over the identity functor of `ModuleCat ℝ`. Morphisms are the linear maps intertwining
the operators. `Gap c X` says that `X` has no eigenvalue `μ ≠ 0` with `μ < c`; Yau's conjecture
is `Gap n` for the object of an embedded minimal `Σⁿ ⊂ Sⁿ⁺¹`.

* `homLineEquiv`: eigenvectors are morphisms out of the one-dimensional object `line μ`.
* `gap_iff_hom_eq_zero`: `Gap c X` is right orthogonality to `line μ`, `0 ≠ μ < c`.
* `gap_of_injective`, `gap_extension`, `gap_pi`: the gap passes to subobjects, extensions and
  products.
* `gap_iff_sectors`: for a family of commuting-with-`T` involutions, the gap holds if and only
  if it holds on the invariant sector and on each odd sector.

These are formal facts. They move a gap between objects and never create one (`not_gap_line`).
-/

@[expose] public section

open CategoryTheory

namespace YauFirstEigenvalue.Categorical

/-- Vector spaces with an endomorphism, and intertwining maps. -/
abbrev Spec := Endofunctor.Algebra (𝟭 (ModuleCat.{0} ℝ))

/-- The operator of a spectral object. -/
def op (X : Spec) : X.a →ₗ[ℝ] X.a := X.str.hom

/-- The spectral object of an endomorphism. -/
def of (V : Type) [AddCommGroup V] [Module ℝ V] (T : V →ₗ[ℝ] V) : Spec :=
  ⟨ModuleCat.of ℝ V, ModuleCat.ofHom T⟩

/-- A morphism from a linear map intertwining the operators. -/
def homMk {X Y : Spec} (f : X.a →ₗ[ℝ] Y.a) (h : ∀ v, op Y (f v) = f (op X v)) : X ⟶ Y where
  f := ModuleCat.ofHom f
  h := ModuleCat.hom_ext (LinearMap.ext h)

theorem op_comm {X Y : Spec} (f : X ⟶ Y) (v : X.a) : op Y (f.f.hom v) = f.f.hom (op X v) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom f.h) v

/-- No eigenvalue `μ ≠ 0` below `c`. -/
def Gap (c : ℝ) (X : Spec) : Prop :=
  ∀ μ : ℝ, μ ≠ 0 → μ < c → ∀ v : X.a, op X v = μ • v → v = 0

/-! ### Eigenvectors are morphisms -/

/-- The one-dimensional object with eigenvalue `μ`. -/
def line (μ : ℝ) : Spec := of ℝ (μ • LinearMap.id)

/-- **Eigenspaces are representable**: `Hom(line μ, X)` is the `μ`-eigenspace of `X`. -/
def homLineEquiv (μ : ℝ) (X : Spec) : (line μ ⟶ X) ≃ {v : X.a // op X v = μ • v} where
  toFun f := ⟨f.f.hom (1 : ℝ), by
    have h := op_comm f (1 : ℝ)
    have h1 : op (line μ) (1 : ℝ) = μ • (1 : ℝ) := rfl
    rw [h1] at h
    exact h.trans (map_smul f.f.hom μ (1 : ℝ))⟩
  invFun v := homMk (X := line μ) (LinearMap.toSpanSingleton ℝ X.a v.1) fun (a : ℝ) => by
    change op X (a • v.1) = (μ * a) • v.1
    rw [map_smul, v.2, smul_smul, mul_comm]
  left_inv f := by
    apply Endofunctor.Algebra.Hom.ext
    apply ModuleCat.hom_ext
    exact LinearMap.ext_ring (one_smul ℝ _)
  right_inv v := Subtype.ext (one_smul ℝ v.1)

/-- **The gap is right orthogonality** to the lines below `c`. -/
theorem gap_iff_hom_eq_zero (c : ℝ) (X : Spec) :
    Gap c X ↔ ∀ μ : ℝ, μ ≠ 0 → μ < c → ∀ f : line μ ⟶ X, f.f.hom (1 : ℝ) = (0 : X.a) := by
  constructor
  · intro h μ h0 hc f
    have h1 : op (line μ) (1 : ℝ) = μ • (1 : ℝ) := rfl
    refine h μ h0 hc _ ((op_comm f (1 : ℝ)).trans ?_)
    rw [h1]
    exact map_smul f.f.hom μ (1 : ℝ)
  · intro h μ h0 hc v hv
    have := h μ h0 hc ((homLineEquiv μ X).symm ⟨v, hv⟩)
    change (1 : ℝ) • v = 0 at this
    rwa [one_smul] at this

/-- The formal properties cannot create a gap: `line 1` has none below `2`. -/
theorem not_gap_line : ¬ Gap 2 (line 1) := fun h => by
  have h1 : op (line 1) (1 : ℝ) = (1 : ℝ) • (1 : ℝ) := rfl
  exact one_ne_zero (α := ℝ) (h 1 one_ne_zero one_lt_two (1 : ℝ) h1)

/-! ### Closure properties -/

/-- The gap passes to subobjects. -/
theorem gap_of_injective {c : ℝ} {X Y : Spec} (f : X ⟶ Y) (hf : Function.Injective f.f.hom)
    (hY : Gap c Y) : Gap c X := fun μ h0 hc v hv => by
  refine hf ((hY μ h0 hc _ ?_).trans (map_zero _).symm)
  rw [op_comm, hv, map_smul]

/-- The gap is closed under extensions `0 → X → Y → Z`. -/
theorem gap_extension {c : ℝ} {X Y Z : Spec} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : Function.Injective f.f.hom) (hex : ∀ y, g.f.hom y = 0 → ∃ x, f.f.hom x = y)
    (hX : Gap c X) (hZ : Gap c Z) : Gap c Y := fun μ h0 hc y hy => by
  have hg : g.f.hom y = 0 := hZ μ h0 hc _ (by rw [op_comm, hy, map_smul])
  obtain ⟨x, hx⟩ := hex y hg
  have hxe : op X x = μ • x := hf (by rw [← op_comm, hx, hy, map_smul, hx])
  rw [← hx, hX μ h0 hc x hxe, map_zero]

/-- The product of a family of spectral objects. -/
def pi {ι : Type} (X : ι → Spec) : Spec :=
  of (∀ i, (X i).a) (LinearMap.pi fun i => (op (X i)).comp (LinearMap.proj i))

/-- The gap of a product is the gap of every factor. -/
theorem gap_pi {ι : Type} (c : ℝ) (X : ι → Spec) : Gap c (pi X) ↔ ∀ i, Gap c (X i) := by
  classical
  constructor
  · intro h i
    have hc : ∀ v, op (pi X) (LinearMap.single ℝ (fun j => (X j).a) i v) =
        LinearMap.single ℝ (fun j => (X j).a) i (op (X i) v) := fun v => by
      funext j
      exact Pi.apply_single (fun k => op (X k)) (fun _ => map_zero _) i v j
    exact gap_of_injective (homMk (Y := pi X) _ hc)
      (Pi.single_injective (M := fun j => (X j).a) i) h
  · intro h μ h0 hc v hv
    funext i
    exact h i μ h0 hc _ (congrFun hv i)

/-! ### Symmetry sectors -/

/-- A `T`-stable subspace, as a spectral object. -/
def sub (X : Spec) (W : Submodule ℝ X.a) (h : ∀ w ∈ W, op X w ∈ W) : Spec :=
  of W ((op X).restrict h)

theorem gap_sub_iff (c : ℝ) (X : Spec) (W : Submodule ℝ X.a) (h : ∀ w ∈ W, op X w ∈ W) :
    Gap c (sub X W h) ↔
      ∀ μ : ℝ, μ ≠ 0 → μ < c → ∀ v ∈ W, op X v = μ • v → v = 0 := by
  constructor
  · intro g μ h0 hc v hv he
    exact congrArg Subtype.val (g μ h0 hc (⟨v, hv⟩ : W) (Subtype.ext he))
  · intro g μ h0 hc v he
    exact Subtype.ext (g μ h0 hc _ (v : W).2 (congrArg Subtype.val he))

/-- Vectors fixed by every member of `S`. -/
def fixedSpace (X : Spec) (S : Set (X ⟶ X)) : Submodule ℝ X.a where
  carrier := {v | ∀ σ ∈ S, σ.f.hom v = v}
  add_mem' ha hb σ hσ := by rw [map_add, ha σ hσ, hb σ hσ]
  zero_mem' _ _ := map_zero _
  smul_mem' a v hv σ hσ := by rw [map_smul, hv σ hσ]

/-- Vectors that `σ` negates. -/
def oddSpace (X : Spec) (σ : X ⟶ X) : Submodule ℝ X.a where
  carrier := {v | σ.f.hom v = -v}
  add_mem' ha hb := by
    rw [Set.mem_ofPred_eq] at *
    rw [map_add, ha, hb, neg_add]
  zero_mem' := by rw [Set.mem_ofPred_eq, map_zero, neg_zero]
  smul_mem' a v hv := by
    rw [Set.mem_ofPred_eq] at *
    rw [map_smul, hv, smul_neg]

theorem fixedSpace_stable (X : Spec) (S : Set (X ⟶ X)) :
    ∀ w ∈ fixedSpace X S, op X w ∈ fixedSpace X S := fun w hw σ hσ => by
  rw [← op_comm, hw σ hσ]

theorem oddSpace_stable (X : Spec) (σ : X ⟶ X) :
    ∀ w ∈ oddSpace X σ, op X w ∈ oddSpace X σ := fun w hw => by
  change σ.f.hom (op X w) = -op X w
  rw [← op_comm, show σ.f.hom w = -w from hw, map_neg]

/-- **Sector decomposition**: for involutive symmetries, the gap of `X` is the gap of the
invariant sector together with the gap of every odd sector. -/
theorem gap_iff_sectors (c : ℝ) (X : Spec) (S : Set (X ⟶ X))
    (hS : ∀ σ ∈ S, ∀ v, σ.f.hom (σ.f.hom v) = v) :
    Gap c X ↔ Gap c (sub X _ (fixedSpace_stable X S)) ∧
      ∀ σ ∈ S, Gap c (sub X _ (oddSpace_stable X σ)) := by
  simp only [gap_sub_iff]
  constructor
  · exact fun h => ⟨fun μ h0 hc v _ => h μ h0 hc v, fun _ _ μ h0 hc v _ => h μ h0 hc v⟩
  · rintro ⟨hfix, hodd⟩ μ h0 hc v hv
    refine hfix μ h0 hc v (fun σ hσ => ?_) hv
    have h1 : v - σ.f.hom v = 0 := by
      refine hodd σ hσ μ h0 hc _ ?_ ?_
      · change σ.f.hom (v - σ.f.hom v) = -(v - σ.f.hom v)
        rw [map_sub, hS σ hσ, neg_sub]
      · rw [map_sub, op_comm, hv, map_smul, smul_sub]
    exact (sub_eq_zero.1 h1).symm

end YauFirstEigenvalue.Categorical
