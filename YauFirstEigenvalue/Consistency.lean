module

public import YauFirstEigenvalue.Categorical.SymmetryReduction
public import YauFirstEigenvalue.ChoiWang.ReillyIdentity
public import YauFirstEigenvalue.ChoiWang.VerdierBoundaryDuality
public import YauFirstEigenvalue.Conformal.HerschCenterOfMass
public import YauFirstEigenvalue.GMT.BrakkeFlowGeneral
public import YauFirstEigenvalue.GMT.CalibratedCones
public import YauFirstEigenvalue.GMT.SpecialLagrangianSYZ
public import YauFirstEigenvalue.GMT.VarifoldMonotonicity
public import YauFirstEigenvalue.Inequalities.BakryEmeryGamma2
public import YauFirstEigenvalue.Inequalities.CechHemisphereSheaf
public import YauFirstEigenvalue.Inequalities.HyperkahlerReduction
public import YauFirstEigenvalue.Inequalities.MicrolocalSheafSpectrum
public import YauFirstEigenvalue.Inequalities.PerverseNodalSheaf
public import YauFirstEigenvalue.Inequalities.PinchedProfile
public import YauFirstEigenvalue.Inequalities.PoincareBall
public import YauFirstEigenvalue.Inequalities.PolarBody
public import YauFirstEigenvalue.Inequalities.PolyhedralNets
public import YauFirstEigenvalue.Inequalities.ProfileCertificates
public import YauFirstEigenvalue.Inequalities.RayleighGuard
public import YauFirstEigenvalue.Inequalities.SecondVariationDefect
public import YauFirstEigenvalue.Inequalities.SectionCriterion
public import YauFirstEigenvalue.Inequalities.SteklovEigenspace
public import YauFirstEigenvalue.Inequalities.TangYanIntegral
public import YauFirstEigenvalue.Inequalities.ThreeFactor
public import YauFirstEigenvalue.Reflection.CoxeterNodalDomains
public import YauFirstEigenvalue.Spectral.ReillySOEquivariant
public import YauFirstEigenvalue.Submanifold.FrolicherNijenhuis
public import YauFirstEigenvalue.Submanifold.JacobiOperator
public import YauFirstEigenvalue.Submanifold.TwistorHarmonicMaps
public import Mathlib.Analysis.Quaternion
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Every structure of hypotheses can be satisfied

A theorem about a structure with contradictory fields is vacuous, and `#print axioms` does not show
it. This file has a witness for every structure of the library, with nonzero data where the fields
allow it. `tests/test_structure_witnesses.py` fails if a structure is missing here.

A witness shows that the fields do not contradict each other. It does not show that they hold for
minimal hypersurfaces, and it does not cover the further hypotheses of each theorem.

**Structures whose fields contain the conclusion.** `SpectralTracking` and `TiledMinimalSurface` can
be satisfied, but only with `λ₁ = n`: see `spectralTracking_forces` and
`tiledMinimalSurface_forces`. Theorems that conclude `λ₁ = n` from them restate their hypotheses.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace

namespace YauFirstEigenvalue.Consistency

/-! ### Choi–Wang and Reilly -/

theorem embeddedMinimalHypersurface (n : ℕ) : Nonempty (EmbeddedMinimalHypersurface n) :=
  let ⟨M, _⟩ := exists_embeddedMinimalHypersurface n
  ⟨M⟩

/-- This includes `InteriorJet` and `BoundaryJet`. -/
theorem harmonicFilling (n : ℕ) : Nonempty (Reilly.HarmonicFilling n (Measure.dirac ())
    (Measure.dirac ()) ((n : ℝ) / 2)) :=
  let ⟨F, _⟩ := Reilly.exists_fillings n
  ⟨F⟩

theorem interiorJet (n : ℕ) : Nonempty (Reilly.InteriorJet n) :=
  let ⟨F⟩ := harmonicFilling n
  ⟨F.J ()⟩

theorem boundaryJet (n : ℕ) : Nonempty (Reilly.BoundaryJet n) :=
  let ⟨F⟩ := harmonicFilling n
  ⟨F.B ()⟩

theorem reillySteklovData (n : ℕ) :
    ∃ D : Steklov.ReillySteklovData n, D.lambda1 = n / 2 + 1 :=
  ⟨⟨n / 2 + 1, 1, 2, 0, 1, -(n / 2 + 1), by ring, rfl, by ring, by norm_num, by norm_num⟩, rfl⟩

theorem reillySOData (n : ℕ) : ∃ D : Spectral.ReillySOData n, D.lambda1 = n :=
  ⟨⟨n, n, 1, 1, 1 / 2, 1 / 2, rfl, by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)], le_rfl,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, rfl⟩

theorem relativeSequence : ∃ S : ChoiWang.Verdier.RelativeSequence ℝ (ℝ × ℝ) (ℝ × ℝ) ℝ,
    S.a ≠ 0 ∧ S.r ≠ 0 ∧ S.δ ≠ 0 := by
  refine ⟨⟨LinearMap.inl ℝ ℝ ℝ, (LinearMap.inl ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ ℝ),
    LinearMap.snd ℝ ℝ ℝ, LinearMap.inl_injective, ?_, ?_⟩, ?_, ?_, ?_⟩
  · ext ⟨x, y⟩; simp [Prod.ext_iff, eq_comm]
  · ext ⟨x, y⟩; simp [Prod.ext_iff, eq_comm]
  · exact fun h => by simpa using LinearMap.congr_fun h 1
  · exact fun h => by simpa using LinearMap.congr_fun h (0, 1)
  · exact fun h => by simpa using LinearMap.congr_fun h (0, 1)

theorem verdierPairing : ∃ P : ChoiWang.Verdier.VerdierPairing ℝ ℝ, P.flux ≠ 0 :=
  ⟨⟨LinearMap.mul ℝ ℝ, LinearMap.ker (LinearMap.mul ℝ ℝ), le_rfl, le_rfl⟩,
    fun h => by simpa using LinearMap.congr_fun (LinearMap.congr_fun h 1) 1⟩

/-! ### Geometric measure theory -/

theorem brakkeFlowData : Nonempty GMT.Brakke.BrakkeFlowData :=
  ⟨GMT.Brakke.staticFlow 1 0 1 zero_le_one⟩

theorem huiskenMonotone : Nonempty GMT.Brakke.HuiskenMonotone :=
  ⟨⟨fun _ => 1, fun _ _ _ => le_rfl, fun _ => le_rfl⟩⟩

theorem whiteRegular {A2 : ℝ → ℝ} {C : ℝ} (h : ∀ t, A2 t ≤ C) (Θ : ℝ → ℝ) :
    Nonempty (GMT.Brakke.WhiteRegular Θ A2) :=
  ⟨⟨1, C, one_pos, fun t _ _ => h t⟩⟩

theorem spectralTracking (n : ℕ) : ∃ S : GMT.Brakke.SpectralTracking, S.n = n :=
  ⟨⟨n, fun _ => n, n, le_rfl, le_rfl⟩, rfl⟩

/-- The fields are equivalent to the conclusion `λ₁ = n`. -/
theorem spectralTracking_forces (n : ℕ) (lamInf : ℝ) :
    (∃ S : GMT.Brakke.SpectralTracking, S.n = n ∧ S.lamInf = lamInf) ↔ lamInf = n :=
  ⟨fun ⟨S, h1, h2⟩ => by rw [← h1, ← h2]; exact GMT.Brakke.lambda1_eq_n S,
    fun h => ⟨⟨n, fun _ => 0, lamInf, h.le, h.ge⟩, rfl, rfl⟩⟩

theorem brakkeFlowN {n : ℕ} (hn : 2 ≤ n) : Nonempty (GMT.BrakkeGeneral.BrakkeFlowN n) :=
  ⟨⟨hn, fun t => -t, fun s t => t - s, fun _ _ => 0, fun _ _ h => sub_nonneg.2 h,
    fun s t _ => by linarith⟩⟩

theorem singularSet (n : ℕ) : Nonempty (GMT.BrakkeGeneral.SingularSet n) :=
  ⟨⟨n - 7, (n : ℝ) - 7 < 0, le_rfl, id⟩⟩

theorem capacityZero : Nonempty GMT.BrakkeGeneral.CapacityZero :=
  ⟨⟨1, 1, 1, one_pos, fun _ h => by linarith, fun _ h => by linarith⟩⟩

theorem multOneS3Limit (lam : ℝ) (h1 : 1 ≤ lam) (h2 : lam ≤ 2) :
    ∃ L : GMT.BrakkeGeneral.MultOneS3Limit, L.lamInf = lam :=
  ⟨⟨fun _ => lam, lam, h2, h1, fun ε hε => ⟨0, fun _ _ => by simpa using hε⟩⟩, rfl⟩

/-- The cross product of `ℝ³`. -/
theorem crossProduct : Nonempty (GMT.Calibrated.CrossProduct (EuclideanSpace ℝ (Fin 3))) := by
  refine ⟨⟨fun u v => !₂[u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0],
    fun u v => ?_, fun u v => ?_, fun u v => ?_⟩⟩
  · simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
  · simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
  · simp [PiLp.inner_apply, Fin.sum_univ_three, EuclideanSpace.norm_sq_eq]; ring

theorem specialLagrangianConeData (m : ℕ) :
    Nonempty (GMT.SpecialLagrangian.SpecialLagrangianConeData m) :=
  ⟨⟨0, 0, 1, by simp, fun _ => by simp⟩⟩

/-- A flat cone: mass `r^(n+1)`. -/
theorem stationaryConeData (n : ℕ) : Nonempty (GMT.StationaryConeData n) := by
  have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  refine ⟨⟨(n + 1 : ℕ), (n + 1 : ℕ), fun r => r ^ (n + 1), fun r => (n + 1 : ℕ) * r ^ n, hn, hn.le,
    fun r _ => by simpa using hasDerivAt_pow (n + 1) r, fun r _ => le_of_eq (by ring), ?_,
    fun R hR => ?_, fun R hR => ?_⟩⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have : (r : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hr)
    rw [div_self hn.ne', one_mul, div_self this]
  · rw [div_self hn.ne', one_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  · rw [div_self hn.ne', one_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _

/-! ### Conformal and reflection methods -/

theorem herschCenterOfMassSystem : Nonempty Conformal.HerschCenterOfMassSystem :=
  ⟨⟨1, by norm_num, 1, one_pos, 0, one_pos, 0, le_rfl, by norm_num⟩⟩

theorem tiledMinimalSurface (n : ℕ) : ∃ T : Reflection.TiledMinimalSurface, T.n = n :=
  ⟨⟨n, n, 2, le_rfl, le_rfl, fun h => absurd h (lt_irrefl _)⟩, rfl⟩

/-- The fields are equivalent to the conclusion `λ₁ = n`. -/
theorem tiledMinimalSurface_forces (n : ℕ) (lam : ℝ) :
    (∃ T : Reflection.TiledMinimalSurface, T.n = n ∧ T.lam1 = lam) ↔ lam = n := by
  constructor
  · rintro ⟨T, rfl, rfl⟩
    refine le_antisymm T.takahashi (not_lt.1 fun h => ?_)
    have := T.symmetryForcing h
    have := T.courant
    omega
  · rintro rfl
    exact ⟨⟨n, n, 2, le_rfl, le_rfl, fun h => absurd h (lt_irrefl _)⟩, rfl, rfl⟩

/-- The reflection of the line, acting on all functions. -/
theorem reflectionSymmetry : Nonempty (Categorical.ReflectionSymmetry (fun p : ℝ => p)
    (⊤ : Submodule ℝ (ℝ → ℝ)) LinearMap.id) :=
  ⟨⟨fun p => -p, 1, one_ne_zero, neg_neg, fun p h => by simp_all, fun _ _ => trivial,
    fun _ => rfl⟩⟩

theorem reflectionSymmetries : SectionCriterion.ReflectionSymmetries (fun p : ℝ => p)
    (⊤ : Submodule ℝ (ℝ → ℝ)) (fun _ : Unit => (1 : ℝ)) (fun _ p => -p) :=
  ⟨fun _ => one_ne_zero, fun _ => neg_neg, fun _ p h => by simp_all, fun _ _ _ => trivial⟩

/-- An interval around `0`, for every `lam`: also `lam < n` is consistent. -/
theorem nodalDomain (n lam : ℝ) : NodalBalance.NodalDomain (volume : Measure ℝ) (fun p : ℝ => p)
    n lam (fun _ => 1) (Ioo (-1) 1) where
  isOpen := isOpen_Ioo
  isPreconnected := isPreconnected_Ioo
  pos _ _ := one_pos
  integrable v := (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
  full v hv := ⟨1 / 2, by norm_num, by simpa using hv⟩
  green := ⟨0, by simp, fun v => by
    have h : ∫ p in Ioo (-1 : ℝ) 1, 1 * ⟪p, v⟫_ℝ = 0 := by
      have h1 : ∀ p : ℝ, 1 * ⟪p, v⟫_ℝ = v * p := fun p => by simp
      simp only [h1]
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
        intervalIntegral.integral_const_mul, integral_id]
      norm_num
    simp only [h, mul_zero, integral_zero_measure, add_zero]⟩

/-! ### Eigenfunctions in frames -/

/-- The equator `S²`, at a point: `λ = n = 2`, `|∇u|² = 2`, `∇²u = -u g`. -/
theorem minimalEigenData : ∃ D : Inequalities.BakryEmery.MinimalEigenData Unit 2,
    D.IBP (Measure.dirac ()) ∧ D.lam = 2 ∧ D.u () = 1 := by
  refine ⟨⟨fun _ => 1, fun _ _ => 1, fun _ i j => if i = j then -1 else 0, fun _ _ _ => 0, 2,
    fun _ _ _ => rfl, fun _ => by simp [Submanifold.trace],
    fun _ => by norm_num [Submanifold.trace]⟩, ⟨?_, ?_⟩, rfl, rfl⟩
  · norm_num [Inequalities.BakryEmery.MinimalEigenData.G2, Submanifold.trace, Submanifold.normSq,
      Inequalities.BakryEmery.bil, Inequalities.BakryEmery.ricGauss, Submanifold.gaussR,
      Submanifold.δ, Fin.sum_univ_two]
  · norm_num [Inequalities.BakryEmery.MinimalEigenData.G, Inequalities.BakryEmery.dot]

theorem frame (n : ℕ) : ∃ F : SecondVariation.Frame Unit (EuclideanSpace ℝ (Fin (n + 2))) n,
    F.u () = 1 := by
  have hb := (EuclideanSpace.basisFun (Fin (n + 2)) ℝ).orthonormal
  refine ⟨⟨fun _ => EuclideanSpace.basisFun _ ℝ 0, fun _ => EuclideanSpace.basisFun _ ℝ 1,
    fun _ k => EuclideanSpace.basisFun _ ℝ k.succ.succ, fun _ _ _ => 0, fun _ => 1, fun _ _ => 1,
    fun _ => hb.1 0, fun _ => hb.1 1,
    fun _ => hb.comp _ ((Fin.succ_injective _).comp (Fin.succ_injective _)),
    fun _ k => hb.2 (Fin.succ_ne_zero _).symm, fun _ k => hb.2 fun h => ?_⟩, rfl⟩
  exact Fin.succ_ne_zero k (Fin.succ_injective _ (h.symm.trans Fin.succ_zero_eq_one.symm))

theorem endJet (n : ℕ) : Nonempty (Submanifold.EndJet n) := ⟨.id⟩

/-- The Clifford torus: `h = diag(1, -1)` is parallel. -/
theorem simonsJet : ∃ J : Submanifold.SimonsJet 2, J.h 0 0 = 1 ∧ J.h 1 1 = -1 := by
  refine ⟨⟨!![1, 0; 0, -1], 0, 0, ?_, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, ?_⟩,
    rfl, rfl⟩
  · intro i j; fin_cases i <;> fin_cases j <;> rfl
  · intro i j k l
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [Submanifold.gaussR, Submanifold.δ, Fin.sum_univ_two]

theorem hessJet : ∃ (J : Submanifold.SimonsJet 2) (F : Submanifold.HessJet J),
    F.grad = fun _ => 1 := by
  obtain ⟨J, h1, h2⟩ := simonsJet
  have h01 := J.h_symm 0 1
  -- the third derivatives are determined by the curvature
  refine ⟨J, ⟨fun _ => 1, fun _ _ => 0, fun a i b => if a = 0 ∧ b = 1 then
    J.curvApply 0 1 (fun _ => 1) i else 0, fun _ _ => rfl, fun a i b => ?_⟩, rfl⟩
  fin_cases a <;> fin_cases b <;> fin_cases i <;>
    simp [Submanifold.SimonsJet.curvApply, Submanifold.gaussR, Submanifold.δ, Fin.sum_univ_two,
      h01] <;> ring

/-- The Clifford torus, at the point with `⟨x, a⟩ = ⟨ν, a⟩ = 1` and `⟨eₖ, a⟩ = 1`. -/
theorem frameJet : ∃ J : Submanifold.FrameJet 2, J.xa = 1 ∧ J.nua = 1 ∧ J.h 0 0 = 1 := by
  let h : Fin 2 → Fin 2 → ℝ := !![1, 0; 0, -1]
  exact ⟨⟨h, 0, 1, 1, fun _ => 1, fun _ => 1, fun i => -∑ k, h i k * 1,
    fun k j => h k j * 1 - Submanifold.δ k j * 1, fun i j => h i j * 1 - Submanifold.δ i j * 1,
    fun i j => -∑ k, (0 * 1 + h i k * (h k j * 1 - Submanifold.δ k j * 1)),
    fun i j => by fin_cases i <;> fin_cases j <;> rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, rfl, rfl, rfl⟩

open Quaternion in
/-- Left multiplication by `i`, `j`, `k` on the quaternions. -/
theorem hyperkahlerStr : Nonempty (Hyperkahler.HyperkahlerStr ℍ[ℝ]) := by
  refine ⟨⟨LinearMap.mulLeft ℝ ⟨0, 1, 0, 0⟩, LinearMap.mulLeft ℝ ⟨0, 0, 1, 0⟩,
    LinearMap.mulLeft ℝ ⟨0, 0, 0, 1⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  any_goals intro x; ext <;> simp
  all_goals intro x y; simp [Quaternion.inner_def]; ring

open Quaternion in
theorem quatStr : Nonempty (Submanifold.Twistor.QuatStr ℍ[ℝ]) :=
  let ⟨H⟩ := hyperkahlerStr
  ⟨⟨H.I, H.J, H.K, H.I_sq, H.J_sq, H.K_sq, H.IJ, H.JK, H.KI, H.I_skew, H.J_skew, H.K_skew⟩⟩

open Quaternion in
theorem twistorLiftData : Nonempty (Submanifold.Twistor.TwistorLiftData ℍ[ℝ]) := by
  obtain ⟨H⟩ := quatStr
  refine ⟨⟨H, fun _ => !![1, 0; 0, -1], ?_, ?_, ![1, 0, 0], ![0, 1, 0], by simp, by simp⟩⟩
  · intro _ i j; fin_cases i <;> fin_cases j <;> rfl
  · intro _; simp [Submanifold.trace]

theorem codazziJet : Nonempty Submanifold.Twistor.CodazziJet :=
  ⟨⟨fun _ _ _ _ => 1, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩⟩

/-! ### Sheaves -/

theorem fiveTerm : ∃ S : Inequalities.CechHemisphere.FiveTerm ℝ (ℝ × ℝ) (ℝ × ℝ) ℝ,
    S.i ≠ 0 ∧ S.p ≠ 0 ∧ S.d2 ≠ 0 :=
  let ⟨S, h1, h2, h3⟩ := relativeSequence
  ⟨⟨S.a, S.r, S.δ, S.a_inj, S.exact_bar, S.exact_S⟩, h1, h2, h3⟩

theorem twoTermComplex : Nonempty (Inequalities.Microlocal.TwoTermComplex ℝ ℝ) :=
  ⟨⟨LinearMap.id⟩⟩

theorem satoTriangle : ∃ S : Inequalities.Microlocal.SatoTriangle ℝ (ℝ × ℝ) (ℝ × ℝ),
    S.b ≠ 0 ∧ S.j ≠ 0 :=
  let ⟨S, h1, h2, _⟩ := relativeSequence
  ⟨⟨S.a, S.r, S.a_inj, S.exact_bar⟩, h1, h2⟩

theorem nodalStratification : Nonempty (Inequalities.PerverseNodal.NodalStratification ℝ) :=
  ⟨⟨id, fun _ => False⟩⟩

theorem intermediateExtension : Nonempty Inequalities.PerverseNodal.IntermediateExtension :=
  ⟨⟨1, 2, le_rfl⟩⟩

/-! ### Isoparametric hypersurfaces -/

theorem munznerData : Nonempty Isoparametric.MunznerData :=
  ⟨⟨2, 1, 1, by norm_num, le_rfl, le_rfl, fun _ => rfl⟩⟩

/-- All hypotheses of the Tang–Yan reduction together, with `λ = n = 2`: `SpectralData`,
`StandardHypotheses`, `TangYanAlignment`, `LevelData`, `LevelHypotheses`, `TangYanIntegral`. -/
theorem tangYan : ∃ (S : Isoparametric.SpectralData) (L : Isoparametric.LevelData),
    Isoparametric.StandardHypotheses 2 S ∧ Isoparametric.TangYanAlignment 2 S ∧
    Isoparametric.LevelHypotheses S L ∧ Isoparametric.TangYanIntegral 2 S L := by
  refine ⟨⟨2, 1, 2, 2, 2, 0, 0, 0, 0, 1, 2⟩, ⟨0, 0, 1⟩, ?_, ⟨fun _ => by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ⟨fun _ _ => by norm_num⟩⟩
  constructor <;> norm_num

theorem isotypicSpectrum {n : ℕ} (hn : 0 < n) : ∃ S : Hyperkahler.IsotypicSpectrum n, S.lam1 = n :=
  ⟨⟨fun _ => {(n : ℝ)}, n, by exact_mod_cast hn, ⟨0, rfl⟩,
    fun _ μ h _ => (mem_singleton_iff.1 h).ge, rfl⟩, rfl⟩

/-! ### Steklov, nets, measures, Rayleigh quotients -/

/-- `ℝ²` with constant function `e₀` and Dirichlet-to-Neumann map `diag(0, 1)`. -/
theorem steklovDomainData : ∃ S : Steklov.SteklovDomainData (EuclideanSpace ℝ (Fin 2)),
    S.admissible.Nonempty ∧ S.one ≠ 0 ∧ S.dtn ≠ 0 := by
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i => EuclideanSpace.single i 1
  let P : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ := (innerₛₗ ℝ) (e 1)
  have hP : ∀ u, P u = u 1 := fun u => by
    simp [P, e, PiLp.inner_apply]
  refine ⟨⟨P.smulRight (e 1), (innerₛₗ ℝ) (e 0), fun u => u 1 ^ 2, fun u => ?_,
    fun u => sq_nonneg _, fun u v => ?_, fun u => ?_, e 0, fun u => ?_⟩, ⟨e 1, ?_, ?_⟩, ?_, ?_⟩
  · simp [hP, e, PiLp.inner_apply, sq]
  · simp [hP, e, PiLp.inner_apply, mul_comm]
  · simp [hP, e, PiLp.inner_apply]
  · simp [real_inner_comm]
  · simp [e]
  · simp [e, PiLp.inner_apply]
  · simp [e]
  · intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) (LinearMap.congr_fun h (e 1))
    simp [hP, e] at this

theorem net : Nonempty (PolyhedralNets.Net (PolyhedralNets.RootVertex 3) (Fin 3)) :=
  ⟨PolyhedralNets.rootNet 3⟩

theorem sphereMeasure : PoincareBall.SphereMeasure (Measure.dirac (1 : ℝ)) (fun p : ℝ => p) :=
  ⟨inferInstance, aestronglyMeasurable_id, by simp⟩

/-- Diagonal forms on `ℝ²`, with a test function of quotient `1`. -/
theorem rayleighProblem : ∃ (A : RayleighGuard.Problem (Fin 2 → ℝ))
    (t : RayleighGuard.TestFunction A), A.R t = 1 := by
  refine ⟨⟨SecondVariation.diag ![0, 1], SecondVariation.diag fun _ => 1, ⊤, Pi.single 0 1, trivial,
    fun u _ => ?_, fun u _ => ?_, ?_⟩, ⟨Pi.single 1 1, trivial, ?_, ?_⟩, ?_⟩
  · simpa [SecondVariation.diag_apply, Fin.sum_univ_two] using mul_self_nonneg (u 1)
  · simpa [SecondVariation.diag_apply, Fin.sum_univ_two] using
      add_nonneg (mul_self_nonneg (u 0)) (mul_self_nonneg (u 1))
  all_goals simp [RayleighGuard.Problem.R, RayleighGuard.Problem.quotient,
    SecondVariation.diag_apply, Fin.sum_univ_two]

theorem certificate : ∃ K : RayleighCertificate.Certificate, K.Valid 4 :=
  ⟨_, RayleighCertificate.cert12_valid⟩

/-! ### Profile curves -/

section Profile

open CohomogeneityOne PinchedProfile

/-- `OrbitForm` with nonzero parts of mean zero: `H = ℝ²`, one factor. -/
theorem orbitForm : ∃ O : OrbitForm ![1, 1, 0] (EuclideanSpace ℝ (Fin 2)), ∃ x, O.P 0 x ≠ 0 := by
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i => EuclideanSpace.single i 1
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ e 0
  have h1 : ‖e 0‖ = 1 := by simp [e]
  have hK : e 0 ∈ K := Submodule.mem_span_singleton_self _
  have hKa : ∀ a : ℝ, K.starProjection (a • e 0) = a • e 0 := fun a =>
    Submodule.starProjection_eq_self_iff.2 (K.smul_mem a hK)
  refine ⟨OrbitForm.ofSubspace one_ne_zero one_ne_zero K (e 0) h1 hK univ
    (fun x => ‖x - K.starProjection x‖ ^ 2)
    (fun x => ‖K.starProjection x - ⟪e 0, x⟫_ℝ • e 0‖ ^ 2) (fun _ => mem_univ _)
    (fun a => by simp [hKa]) (fun a => by simp [hKa, inner_smul_right, h1])
    (fun x _ => by simp) (fun x _ => by simp), e 1, fun h => ?_⟩
  have h2 : e 1 - K.starProjection (e 1) = 0 := h
  have h3 : e 1 ∈ K := Submodule.starProjection_eq_self_iff.1 (sub_eq_zero.1 h2).symm
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h3
  simpa [e] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) ha

theorem exists_radius : ∃ b : ℝ, 0 < b ∧ 2 * b ^ 2 = 1 :=
  ⟨√(1 / 2), by positivity, by rw [Real.sq_sqrt (by norm_num)]; norm_num⟩

/-- The Clifford hypersurface `S¹ × S²`: profile curve, `IsEigenfunction`, `Solves`,
`CurvatureSystem` and a test function. -/
theorem cliffordProfile : ∃ (L : ℝ) (C : MinimalProfile ![1, 1, 0] L),
    (∃ l lam U dU, 0 < lam ∧ C.IsEigenfunction l lam U dU ∧
      Solves L C.V (C.potential l lam) U dU) ∧
    CurvatureSystem (1 : ℕ) (1 : ℕ) L C.V (C.orbitA 1) (C.orbitB 1)
      (fun s => C.T 0 s / C.γ 0 s) (fun s => C.T 1 s / C.γ 1 s) ∧
    ∃ u du, C.IsTest (OrbitForm.trivial ![1, 1, 0]) u du ∧
      C.mean (OrbitForm.trivial ![1, 1, 0]) u = 0 ∧ 0 < C.mass u := by
  have ha : (0 : ℝ) < √(1 / 3) := by positivity
  have hb : (0 : ℝ) < √(2 / 3) := by positivity
  have ha2 : √(1 / 3 : ℝ) ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
  have hb2 : √(2 / 3 : ℝ) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hab : √(1 / 3 : ℝ) ^ 2 + √(2 / 3 : ℝ) ^ 2 = 1 := by rw [ha2, hb2]; norm_num
  have hmin : (((1 : ℕ) : ℝ) + 1) * √(1 / 3 : ℝ) ^ 2 = ((1 : ℕ) : ℝ) * √(2 / 3 : ℝ) ^ 2 := by
    rw [ha2, hb2]; norm_num
  refine ⟨_, MinimalProfile.clifford ha hb hab hmin, ?_,
    MinimalProfile.curvatureSystem _ one_ne_zero one_ne_zero (one_pow 2), ?_⟩
  · obtain ⟨h, l, U, dU, hU⟩ :=
      (MinimalProfile.isLeast_dim_clifford ha hb hab hmin one_ne_zero).1
    exact ⟨l, _, U, dU, h, hU, hU.solves⟩
  · obtain ⟨h0, hL, hc⟩ := MinimalProfile.clifford_hypotheses ha hb hab hmin
    obtain ⟨u, du, h1, h2, h3, -⟩ := (MinimalProfile.isLeast_rayleigh_of_arc
      (MinimalProfile.clifford ha hb hab hmin) (OrbitForm.trivial ![1, 1, 0]) (k := 2) rfl
      (by simp [MinimalProfile.V, MinimalProfile.clifford, Fin.prod_univ_three])
      (by simp [MinimalProfile.V, MinimalProfile.clifford, Fin.prod_univ_three]) hc).1
    exact ⟨u, du, h1, h2, h3⟩

/-- The Clifford torus `S¹(b) × S¹(b)`, `2 b² = 1`, as a closed profile curve. -/
noncomputable def torus {b : ℝ} (hb : 0 < b) (h2 : 2 * b ^ 2 = 1) :
    ClosedProfile ![1, 0, 0] (b * (2 * Real.pi)) where
  γ i s := ![b, b * Real.cos (s / b), b * Real.sin (s / b)] i
  T i s := ![0, -Real.sin (s / b), Real.cos (s / b)] i
  ν i s := ![b, -(b * Real.cos (s / b)), -(b * Real.sin (s / b))] i
  L_pos := by positivity
  pos i hi s := by
    fin_cases i
    · simpa using hb
    · simp at hi
    · simp at hi
  frame s i j := by
    have h1 := Real.sin_sq_add_cos_sq (s / b)
    fin_cases i <;> fin_cases j <;> simp
    · linear_combination h2
    · linear_combination Real.cos (s / b) ^ 2 * h2 + h1
    · linear_combination Real.sin (s / b) * Real.cos (s / b) * h2
    · linear_combination Real.sin (s / b) * Real.cos (s / b) * h2
    · linear_combination Real.sin (s / b) ^ 2 * h2 + h1
  γ_deriv i s := by
    have h := (hasDerivAt_id s).div_const b
    fin_cases i
    · simpa using hasDerivAt_const s b
    · refine (h.cos.const_mul b).congr_deriv ?_
      simp
      field_simp
    · refine (h.sin.const_mul b).congr_deriv ?_
      simp
      field_simp
  T_deriv i s := by
    have h := (hasDerivAt_id s).div_const b
    have hk : ∑ j, ((![1, 0, 0] j : ℕ) : ℝ) *
        ![b, -(b * Real.cos (s / b)), -(b * Real.sin (s / b))] j /
          ![b, b * Real.cos (s / b), b * Real.sin (s / b)] j = 1 := by
      simp [Fin.sum_univ_three, hb.ne']
    rw [hk]
    fin_cases i
    · refine (hasDerivAt_const s (0 : ℝ)).congr_deriv ?_
      simp
    · refine h.sin.neg.congr_deriv ?_
      simp
      field_simp
      linear_combination Real.cos (s / b) * h2
    · refine h.cos.congr_deriv ?_
      simp
      field_simp
      linear_combination Real.sin (s / b) * h2
  periodic i s := by
    have h : (s + b * (2 * Real.pi)) / b = s / b + 2 * Real.pi := by field_simp
    fin_cases i <;> simp [h]

/-- `ClosedProfile` with `ClosedProfile.IsEigenfunction` and `ClosedProfile.Mirror`. -/
theorem closedProfile : ∃ (L : ℝ) (C : ClosedProfile ![1, 0, 0] L),
    (∃ U dU, C.IsEigenfunction 0 0 U dU) ∧ C.Mirror 1 2 (L / 8) := by
  obtain ⟨b, hb, h2⟩ := exists_radius
  refine ⟨_, torus hb h2, ⟨fun _ => 1, fun _ => 0, fun s => hasDerivAt_const s 1, fun s => ?_,
    fun _ => rfl, ⟨0, one_ne_zero⟩, fun _ _ => rfl⟩, rfl, fun k s => ?_⟩
  · simpa [ClosedProfile.potential] using hasDerivAt_const s (0 : ℝ)
  · have e1 : (b * (2 * Real.pi) / 8 - s) / b = Real.pi / 2 - (b * (2 * Real.pi) / 8 + s) / b := by
      field_simp; ring
    fin_cases k
    · rfl
    · simp [torus, e1, Real.cos_pi_div_two_sub, Equiv.swap_apply_left]
    · simp [torus, e1, Real.sin_pi_div_two_sub, Equiv.swap_apply_right]

/-- The half of the Clifford torus above the mirror: `IsHalfCurve`, `IsDoubledEigenfunction`. -/
theorem halfCurve : ∃ (L : ℝ) (C : MinimalProfile ![1, 0, 0] L), C.IsHalfCurve 2 ∧
    ∃ l lam U dU W dW, C.IsDoubledEigenfunction l lam U dU W dW := by
  obtain ⟨b, hb, h2⟩ := exists_radius
  have hL : 0 < b * Real.pi := by positivity
  refine ⟨_, (torus hb h2).arc 0 hL, ⟨rfl, ?_, ?_, fun s hs => ?_, ?_, ?_⟩, 0, 0, fun _ => 1,
    fun _ => 0, fun _ => 1, fun _ => 0, ?_, ?_, ⟨rfl, by simp⟩, ⟨rfl, by simp⟩,
    ⟨0, ⟨le_rfl, hL.le⟩, Or.inl one_ne_zero⟩, fun _ _ => rfl⟩
  · simp [ClosedProfile.arc, torus]
  · simp [ClosedProfile.arc, torus, hb.ne']
  · have := Real.sin_pos_of_pos_of_lt_pi (div_pos hs.1 hb)
      (by rw [div_lt_iff₀ hb, mul_comm]; exact hs.2)
    simpa [ClosedProfile.arc, torus] using mul_pos hb this
  · intro i hi; fin_cases i <;> simp_all [ClosedProfile.arc, torus]
  · intro i hi; fin_cases i <;> simp_all [ClosedProfile.arc, torus, hb.ne']
  all_goals exact ⟨continuousOn_const, continuousOn_const, fun s _ => hasDerivAt_const s 1,
    fun s _ => by simpa [MinimalProfile.potential] using hasDerivAt_const s (0 : ℝ)⟩

end Profile

end YauFirstEigenvalue.Consistency
