module

public import YauFirstEigenvalue.Categorical.SpectralCategory
public import YauFirstEigenvalue.Inequalities.NodalBalance

/-!
# Only the invariant sector can violate Yau's bound

`gap_iff_sectors` splits the gap into symmetry sectors. For reflections of a minimal
`Σⁿ → Sⁿ⁺¹` the odd sectors are empty below `n` (`NodalBalance.odd_eigenfunction_false`), so
`Gap n` for `Σ` is equivalent to `Gap n` for the functions invariant under all reflections.

The Laplacian is any endomorphism `T` of a space `V` of functions commuting with the
reflections. Green's identity on nodal domains is a named hypothesis (`hnodal`).
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace YauFirstEigenvalue.Categorical

open NodalBalance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {A : Measure X} [A.IsOpenPosMeasure] {x : X → E} {n : ℝ}

/-- A reflection symmetry of `Σ` acting on the function space `V` and commuting with `T`. -/
structure ReflectionSymmetry (x : X → E) (V : Submodule ℝ (X → ℝ)) (T : V →ₗ[ℝ] V) where
  s : X → X
  normal : E
  normal_ne : normal ≠ 0
  involutive : Function.Involutive s
  fixes_mirror : ∀ p, ⟪x p, normal⟫_ℝ = 0 → s p = p
  mem : ∀ w ∈ V, w ∘ s ∈ V
  commutes : ∀ w : V, (T ⟨w.1 ∘ s, mem _ w.2⟩).1 = (T w).1 ∘ s

/-- Pullback along the reflection, as an endomorphism of the spectral object. -/
def ReflectionSymmetry.toHom {V : Submodule ℝ (X → ℝ)} {T : V →ₗ[ℝ] V}
    (r : ReflectionSymmetry x V T) : of V T ⟶ of V T :=
  homMk (X := of V T) (Y := of V T)
    ((LinearMap.funLeft ℝ ℝ r.s).restrict fun w hw => r.mem w hw)
    fun w => Subtype.ext (r.commutes w)

/-- **Reduction to the invariant sector.** -/
theorem gap_iff_gap_invariant {ι : Type*} (V : Submodule ℝ (X → ℝ)) (T : V →ₗ[ℝ] V)
    (r : ι → ReflectionSymmetry x V T) (hx : Continuous x)
    (hnodal : ∀ μ < n, ∀ w : V, T w = μ • w → w ≠ 0 → ∃ N,
      NodalDomain A x n μ w.1 N ∨ NodalDomain A x n μ (fun p => -w.1 p) N) :
    Gap n (of V T) ↔
      Gap n (sub (of V T) _ (fixedSpace_stable (of V T) (Set.range fun i => (r i).toHom))) := by
  rw [gap_iff_sectors n (of V T) (Set.range fun i => (r i).toHom)]
  · refine and_iff_left ?_
    rintro _ ⟨i, rfl⟩
    rw [gap_sub_iff]
    intro μ _ hμ w hodd he
    by_contra hw0
    have hodd' : ∀ p, (w : V).1 ((r i).s p) = -(w : V).1 p :=
      fun p => congrFun (congrArg Subtype.val hodd) p
    obtain ⟨N, h | h⟩ := hnodal μ hμ w he hw0
    · exact odd_eigenfunction_false h hx hμ (r i).normal_ne (r i).s (r i).fixes_mirror hodd'
    · exact odd_eigenfunction_false h hx hμ (r i).normal_ne (r i).s (r i).fixes_mirror
        fun p => by rw [hodd' p]
  · rintro _ ⟨i, rfl⟩ w
    refine Subtype.ext (funext fun p => ?_)
    exact congrArg (w : V).1 ((r i).involutive p)

end YauFirstEigenvalue.Categorical
