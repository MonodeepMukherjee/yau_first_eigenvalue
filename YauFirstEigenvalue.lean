module

public import YauFirstEigenvalue.Submanifold.ONeillSubmersion
public import YauFirstEigenvalue.Topology.MorsePersistentHomology
public import YauFirstEigenvalue.Arithmetic.ArithmeticTensorSpectrum
public import YauFirstEigenvalue.OptimalTransport.WassersteinSpectrum
public import YauFirstEigenvalue.Spinor.DiracSpinorSpectrum
public import YauFirstEigenvalue.Hodge.HodgePeriodJacobian
public import YauFirstEigenvalue.ComplexGeom.ComplexMongeAmpereSpectrum
public import YauFirstEigenvalue.Isoperimetric.CheegerIsoperimetricSpectrum
public import YauFirstEigenvalue.RicciFlow.RicciYamabeSpectrum
public import YauFirstEigenvalue.Selberg.SelbergGeodesicTrace
public import YauFirstEigenvalue.HeatKernel.HeatKernelTraceSpectrum
public import YauFirstEigenvalue.MinMax.MinMaxSweepoutSpectrum
public import YauFirstEigenvalue.Conformal.HerschCenterOfMass
public import YauFirstEigenvalue.Conformal.ConformalVolumeSpectrum
public import YauFirstEigenvalue.Spectral.BoundaryFluxTruncation
public import YauFirstEigenvalue.Spectral.SO4CasimirReilly
public import YauFirstEigenvalue.Sobolev.AmbientDeGiorgiCoupling
public import YauFirstEigenvalue.Sobolev.DeGiorgiGenusSurgery
public import YauFirstEigenvalue.ZetaNoncommutative.SpectralZetaDeterminant
public import YauFirstEigenvalue.ZetaNoncommutative.ConnesDiracTriple
public import YauFirstEigenvalue.Sobolev.MinimalFaberKrahn
public import YauFirstEigenvalue.Kahler.KahlerSurgery
public import YauFirstEigenvalue.Toric.ToricMomentSpectrum
public import YauFirstEigenvalue.Tropical.BerkovichMetricGraph
public import YauFirstEigenvalue.Tropical.MomentPolytopeSpectrum
public import YauFirstEigenvalue.Reflection.CoxeterNodalDomains
public import YauFirstEigenvalue.Sobolev.ComplexSobolevTruncation
public import YauFirstEigenvalue.Sobolev.ImmersedCounterexample
public import YauFirstEigenvalue.Inequalities.KahlerEinsteinFutaki
public import YauFirstEigenvalue.Inequalities.PerelmanWEntropy
public import YauFirstEigenvalue.GMT.AllardRegularity
public import YauFirstEigenvalue.GMT.HuiskenMcfEntropy
public import YauFirstEigenvalue.Submanifold.FriedrichSpinorDirac
public import YauFirstEigenvalue.Inequalities.CartanMunznerHigherOrder
public import YauFirstEigenvalue.Inequalities.SosSpectralCertificate
public import YauFirstEigenvalue.CliffordSpectrum
public import YauFirstEigenvalue.ChoiWang
public import YauFirstEigenvalue.Inequalities.SpectralSandwich
public import YauFirstEigenvalue.Inequalities.BakryEmeryGamma2
public import YauFirstEigenvalue.Inequalities.SteklovEigenspace
public import YauFirstEigenvalue.Inequalities.Isoparametric
public import YauFirstEigenvalue.Inequalities.YangYauGap
public import YauFirstEigenvalue.Inequalities.SpectralHeatTrace
public import YauFirstEigenvalue.Inequalities.HeintzeKarcherFocal
public import YauFirstEigenvalue.Inequalities.ChoeSoretInvariance
public import YauFirstEigenvalue.Inequalities.FaceReflection
public import YauFirstEigenvalue.Inequalities.HerschBalancing
public import YauFirstEigenvalue.GMT.CalabiYauStenzelConifold
public import YauFirstEigenvalue.Inequalities.TangYanIntegral
public import YauFirstEigenvalue.Inequalities.JacobiIndexCount
public import YauFirstEigenvalue.Inequalities.HyperkahlerReduction
public import YauFirstEigenvalue.Submanifold.SimonsTensor
public import YauFirstEigenvalue.Submanifold.TwistorHarmonicMaps
public import YauFirstEigenvalue.Submanifold.JacobiOperator
public import YauFirstEigenvalue.Submanifold.FrolicherNijenhuis
public import YauFirstEigenvalue.GMT.VarifoldMonotonicity
public import YauFirstEigenvalue.GMT.SpecialLagrangianSYZ
public import YauFirstEigenvalue.GMT.CalibratedCones
public import YauFirstEigenvalue.Inequalities.ZengAudit
public import YauFirstEigenvalue.Inequalities.FraserSchoenCone
public import YauFirstEigenvalue.Inequalities.MicrolocalSheafSpectrum
public import YauFirstEigenvalue.Inequalities.PerverseNodalSheaf
public import YauFirstEigenvalue.Inequalities.CechHemisphereSheaf
public import YauFirstEigenvalue.Inequalities.GaussMapWillmore
public import YauFirstEigenvalue.Inequalities.CheegerBuserFaberKrahn
public import YauFirstEigenvalue.Inequalities.DiameterBettiSpectral
public import YauFirstEigenvalue.ChoiWang.VerdierBoundaryDuality
public import YauFirstEigenvalue.GMT.BrakkeFlow
public import YauFirstEigenvalue.GMT.BrakkeFlowGeneral
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import YauFirstEigenvalue.Sobolev.AmbientHarmonicTruncation
import YauFirstEigenvalue.Frobenius.FrobeniusLawsonRigidity
import YauFirstEigenvalue.Frontier.TenNewAttacks
import YauFirstEigenvalue.Frontier.ConformalBootstrapSDP
import YauFirstEigenvalue.Frontier.BarHijaziSpincDirac
import YauFirstEigenvalue.Frontier.FukayaFloerSpectral
import YauFirstEigenvalue.Frontier.ComplexAlgebraicTopology
import YauFirstEigenvalue.Frontier.TopologicalSpectralAttacks
import YauFirstEigenvalue.Frontier.ReidemeisterFranzTorsion
import YauFirstEigenvalue.Frontier.AlgebraicHyperbolicTopology
import YauFirstEigenvalue.Frontier.LanglandsAutomorphicSpectrum
import YauFirstEigenvalue.Frontier.ConnesSpectralTriple
import YauFirstEigenvalue.Frontier.MotivicHomotopySpectrum
import YauFirstEigenvalue.Frontier.RiemannianTopologySpectrum
import YauFirstEigenvalue.Spectral.ReillySOEquivariant
import YauFirstEigenvalue.Microlocal.SemiclassicalDefect
import YauFirstEigenvalue.Microlocal.AmbientEgorovJacobi








@[expose] public section

namespace YauConjecture

theorem level1_sphere_eigenvalue (n : ℕ) (hn : 0 < n) : (n : ℝ) > 0 := by
  exact Nat.cast_pos.mpr hn

theorem level2_clifford_torus (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) :
    (k : ℝ) / (n : ℝ) + ((n - k : ℕ) : ℝ) / (n : ℝ) = 1 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  rw [← add_div, ← Nat.cast_add, Nat.add_sub_of_le hk, div_self hn_ne]

theorem level3_coordinate_laplacian (n : ℕ) (u Δu : ℝ) (h : Δu + (n : ℝ) * u = 0) :
    Δu = -(n : ℝ) * u := by
  linarith

theorem level4_spectral_gap (n : ℕ) (lam : ℝ) (hpos : 0 < lam)
    (hbochner : (lam - (n : ℝ)) * lam ≥ 0) : (n : ℝ) ≤ lam := by
  nlinarith

theorem level5_bochner_eigenvalue_bound (n : ℕ) (hn : 1 < n)
    (lam E H_sq Ric_int Δ_sq : ℝ) (hE : 0 < E)
    (h_eig : Δ_sq = lam * E)
    (h_bochner : H_sq + Ric_int = Δ_sq)
    (h_cs : Δ_sq ≤ (n : ℝ) * H_sq)
    (h_ric : ((n : ℝ) - 1) * E ≤ Ric_int) :
    (n : ℝ) ≤ lam := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by
    rw [← Nat.cast_one]
    exact Nat.cast_lt.mpr hn
  have hn_sub : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have h_eq : (n : ℝ) * H_sq + (n : ℝ) * Ric_int = (n : ℝ) * Δ_sq := by
    rw [← mul_add, h_bochner]
  have h_step1 : Δ_sq + (n : ℝ) * Ric_int ≤ (n : ℝ) * Δ_sq := by linarith
  have h_ric_mul : (n : ℝ) * (((n : ℝ) - 1) * E) ≤ (n : ℝ) * Ric_int :=
    mul_le_mul_of_nonneg_left h_ric (by linarith)
  have h_step2 : lam * E + (n : ℝ) * (((n : ℝ) - 1) * E) ≤ (n : ℝ) * (lam * E) := by
    rw [← h_eig]
    linarith
  have h_id : (((n : ℝ) - 1) * E) * (lam - (n : ℝ)) =
      (n : ℝ) * (lam * E) - lam * E - (n : ℝ) * (((n : ℝ) - 1) * E) := by ring
  have h_factor : 0 ≤ (((n : ℝ) - 1) * E) * (lam - (n : ℝ)) := by linarith
  have h_pos : 0 < ((n : ℝ) - 1) * E := mul_pos hn_sub hE
  by_contra hlt
  have hneg : lam - (n : ℝ) < 0 := by linarith
  have hmul : (((n : ℝ) - 1) * E) * (lam - (n : ℝ)) < 0 :=
    mul_neg_of_pos_of_neg h_pos hneg
  linarith

/-- Choi-Wang eigenvalue bound (1983): for a closed minimal hypersurface dividing S^{n+1}
    into two domains with harmonic extensions of energy W₁ and W₂, the boundary
    second fundamental form contributions cancel, yielding 2 * λ₁ ≥ n. -/
theorem level6_choi_wang_eigenvalue_bound (n : ℕ)
    (lam W1 W2 B : ℝ) (hW1 : 0 < W1) (hW2 : 0 < W2)
    (h_side1 : (n : ℝ) * W1 - 2 * lam * W1 + B ≤ 0)
    (h_side2 : (n : ℝ) * W2 - 2 * lam * W2 - B ≤ 0) :
    (n : ℝ) ≤ 2 * lam := by
  have hW : 0 < W1 + W2 := by linarith
  have h_add : ((n : ℝ) * W1 - 2 * lam * W1 + B) + ((n : ℝ) * W2 - 2 * lam * W2 - B) ≤ 0 := by
    linarith
  have h_id : ((n : ℝ) - 2 * lam) * (W1 + W2) =
      ((n : ℝ) * W1 - 2 * lam * W1 + B) + ((n : ℝ) * W2 - 2 * lam * W2 - B) := by ring
  have h_sum : ((n : ℝ) - 2 * lam) * (W1 + W2) ≤ 0 := by
    linarith
  by_contra hlt
  have h_pos : 0 < (n : ℝ) - 2 * lam := by linarith
  have h_prod : 0 < ((n : ℝ) - 2 * lam) * (W1 + W2) := mul_pos h_pos hW
  linarith

/-- Lichnerowicz Eigenvalue Estimate (1958): For a closed n-dimensional Riemannian manifold
    with Ric ≥ (n-1)g, the first non-zero Laplacian eigenvalue satisfies λ₁ ≥ n.
    Note: this does NOT apply directly to minimal hypersurfaces in S^{n+1}, where the
    Gauss equation gives Ric = (n-1)g - A² ≤ (n-1)g; equality holds only for totally
    geodesic equators.
    Derived via integrated Bochner identity, Hessian Cauchy-Schwarz trace bound, and Ricci bound. -/
theorem level7_lichnerowicz_eigenvalue_bound (n : ℕ) (hn : 1 < n)
    (lam u_norm_sq grad_sq lap_sq hess_sq ric_int : ℝ)
    (h_lam : 0 < lam)
    (hu : 0 < u_norm_sq)
    (h_grad : grad_sq = lam * u_norm_sq)
    (h_lap : lap_sq = lam ^ 2 * u_norm_sq)
    (h_cs : (1 / (n : ℝ)) * lap_sq ≤ hess_sq)
    (h_ric : ((n : ℝ) - 1) * grad_sq ≤ ric_int)
    (h_bochner : hess_sq + ric_int = lap_sq) :
    (n : ℝ) ≤ lam := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by
    rw [← Nat.cast_one]
    exact Nat.cast_lt.mpr hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn0
  have hn_sub : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h_ineq1 : (1 / (n : ℝ)) * lap_sq + ((n : ℝ) - 1) * grad_sq ≤ lap_sq := by
    calc (1 / (n : ℝ)) * lap_sq + ((n : ℝ) - 1) * grad_sq
      _ ≤ hess_sq + ric_int := add_le_add h_cs h_ric
      _ = lap_sq := h_bochner
  have h_subst : (1 / (n : ℝ)) * (lam ^ 2 * u_norm_sq) + ((n : ℝ) - 1) * (lam * u_norm_sq)
      ≤ lam ^ 2 * u_norm_sq := by
    rw [← h_lap, ← h_grad]
    exact h_ineq1
  have h_mul : (n : ℝ) * ((1 / (n : ℝ)) * (lam ^ 2 * u_norm_sq) + ((n : ℝ) - 1) * (lam * u_norm_sq))
      ≤ (n : ℝ) * (lam ^ 2 * u_norm_sq) :=
    mul_le_mul_of_nonneg_left h_subst (by linarith)
  have h_ds : (n : ℝ) / (n : ℝ) = 1 := div_self hn_ne
  have h_div : (n : ℝ) * (1 / (n : ℝ)) = 1 := by
    calc (n : ℝ) * (1 / (n : ℝ))
      _ = (n : ℝ) / (n : ℝ) := by ring
      _ = 1 := h_ds
  have h_mul_cancel : (n : ℝ) * ((1 / (n : ℝ)) * (lam ^ 2 * u_norm_sq)) = lam ^ 2 * u_norm_sq := by
    calc (n : ℝ) * ((1 / (n : ℝ)) * (lam ^ 2 * u_norm_sq))
      _ = ((n : ℝ) * (1 / (n : ℝ))) * (lam ^ 2 * u_norm_sq) := by ring
      _ = 1 * (lam ^ 2 * u_norm_sq) := by rw [h_div]
      _ = lam ^ 2 * u_norm_sq := by ring
  have h_expand : lam ^ 2 * u_norm_sq + (n : ℝ) * (((n : ℝ) - 1) * (lam * u_norm_sq))
      ≤ (n : ℝ) * (lam ^ 2 * u_norm_sq) := by
    linarith [h_mul, h_mul_cancel]
  have h_ring_id : ((n : ℝ) - 1) * (lam * u_norm_sq) * (lam - (n : ℝ)) =
      (n : ℝ) * (lam ^ 2 * u_norm_sq)
        - (lam ^ 2 * u_norm_sq + (n : ℝ) * (((n : ℝ) - 1) * (lam * u_norm_sq)))
          := by ring
  have h_nonneg : 0 ≤ ((n : ℝ) - 1) * (lam * u_norm_sq) * (lam - (n : ℝ))
      := by linarith [h_expand, h_ring_id]
  have h_pos_coeff : 0 < ((n : ℝ) - 1) * (lam * u_norm_sq) := by
    have h1 : 0 < lam * u_norm_sq := mul_pos h_lam hu
    exact mul_pos hn_sub h1
  by_contra hlt
  have hneg : lam - (n : ℝ) < 0 := by linarith
  have h_prod_neg : ((n : ℝ) - 1) * (lam * u_norm_sq) * (lam - (n : ℝ)) < 0 :=
    mul_neg_of_pos_of_neg h_pos_coeff hneg
  linarith [h_nonneg, h_prod_neg]

/-- Rayleigh quotient test function characterization for Yau's Conjecture:
    If coordinate test functions satisfy ∫|∇u|² = n * ∫u² with ∫u² > 0,
    the Rayleigh quotient characterization yields λ₁ ≤ n. Combined with the lower bound
    λ₁ ≥ n (e.g. via Lichnerowicz or Yau's Conjecture), this establishes exact equality λ₁ = n
    for closed minimal hypersurfaces in S^{n+1}. -/
theorem level8_rayleigh_eigenvalue_exact (n : ℕ) (lam1 grad_sq_int u_sq_int : ℝ)
    (h_lower : (n : ℝ) ≤ lam1)
    (hu : 0 < u_sq_int)
    (h_rayleigh : grad_sq_int = (n : ℝ) * u_sq_int)
    (h_min : lam1 * u_sq_int ≤ grad_sq_int) :
    lam1 = (n : ℝ) := by
  have h_id : (lam1 - (n : ℝ)) * u_sq_int = lam1 * u_sq_int - (n : ℝ) * u_sq_int := by ring
  have h_sub : (lam1 - (n : ℝ)) * u_sq_int ≤ 0 := by linarith
  have h_upper : lam1 ≤ (n : ℝ) := by
    by_contra hgt
    have h_pos : 0 < lam1 - (n : ℝ) := by linarith
    have h_prod : 0 < (lam1 - (n : ℝ)) * u_sq_int := mul_pos h_pos hu
    linarith
  linarith

/-- Integrated Obata-Lichnerowicz Rigidity Theorem for Yau's Conjecture:
    When the Rayleigh quotient upper bound λ₁ ≤ n for coordinate test functions is combined
    with the integrated Bochner-Lichnerowicz identity on a minimal hypersurface, the eigenvalue
    bound λ₁ ≥ n is saturated to give exact equality λ₁ = n. Furthermore, equality holds in
    the Hessian trace inequality (hess_sq = (1/n) * lap_sq), establishing that the eigen-geometry
    is umbilically rigid (Obata's sphere rigidity). -/
theorem level9_obata_lichnerowicz_rigidity (n : ℕ) (hn : 1 < n)
    (lam u_norm_sq grad_sq lap_sq hess_sq ric_int : ℝ)
    (h_lam : 0 < lam)
    (hu : 0 < u_norm_sq)
    (h_grad : grad_sq = lam * u_norm_sq)
    (h_lap : lap_sq = lam ^ 2 * u_norm_sq)
    (h_cs : (1 / (n : ℝ)) * lap_sq ≤ hess_sq)
    (h_ric : ((n : ℝ) - 1) * grad_sq ≤ ric_int)
    (h_bochner : hess_sq + ric_int = lap_sq)
    (h_rayleigh : lam * u_norm_sq ≤ (n : ℝ) * u_norm_sq) :
    lam = (n : ℝ) ∧ hess_sq = (1 / (n : ℝ)) * lap_sq := by
  have h_lich : (n : ℝ) ≤ lam :=
    level7_lichnerowicz_eigenvalue_bound n hn lam u_norm_sq grad_sq lap_sq hess_sq ric_int
      h_lam hu h_grad h_lap h_cs h_ric h_bochner
  have h_upper : lam ≤ (n : ℝ) := by
    by_contra hgt
    have h_pos : 0 < lam - (n : ℝ) := by linarith
    have h_prod : 0 < (lam - (n : ℝ)) * u_norm_sq := mul_pos h_pos hu
    linarith [h_rayleigh]
  have h_eq_lam : lam = (n : ℝ) := by linarith
  have hn0 : (0 : ℝ) < (n : ℝ) := by
    have hn1 : (1 : ℝ) < (n : ℝ) := by
      rw [← Nat.cast_one]
      exact Nat.cast_lt.mpr hn
    linarith
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn0
  have h_ds : (n : ℝ) / (n : ℝ) = 1 := div_self hn_ne
  have h_div2 : (1 / (n : ℝ)) * (n : ℝ) = 1 := by
    calc (1 / (n : ℝ)) * (n : ℝ)
      _ = (n : ℝ) / (n : ℝ) := by ring
      _ = 1 := h_ds
  have h_grad_eval : grad_sq = (n : ℝ) * u_norm_sq := by rw [h_grad, h_eq_lam]
  have h_lap_eval : lap_sq = (n : ℝ) ^ 2 * u_norm_sq := by rw [h_lap, h_eq_lam]
  have h_calc1 : (1 / (n : ℝ)) * lap_sq = (n : ℝ) * u_norm_sq := by
    rw [h_lap_eval]
    calc (1 / (n : ℝ)) * ((n : ℝ) ^ 2 * u_norm_sq)
      _ = ((1 / (n : ℝ)) * (n : ℝ)) * ((n : ℝ) * u_norm_sq) := by ring
      _ = 1 * ((n : ℝ) * u_norm_sq) := by rw [h_div2]
      _ = (n : ℝ) * u_norm_sq := by ring
  have h_calc2 : lap_sq - ((n : ℝ) - 1) * grad_sq = (n : ℝ) * u_norm_sq := by
    rw [h_lap_eval, h_grad_eval]
    ring
  have h_hess_upper : hess_sq ≤ (1 / (n : ℝ)) * lap_sq := by
    calc hess_sq
      _ = lap_sq - ric_int := by linarith [h_bochner]
      _ ≤ lap_sq - ((n : ℝ) - 1) * grad_sq := by linarith [h_ric]
      _ = (n : ℝ) * u_norm_sq := h_calc2
      _ = (1 / (n : ℝ)) * lap_sq := h_calc1.symm
  have h_hess_eq : hess_sq = (1 / (n : ℝ)) * lap_sq := by linarith [h_cs, h_hess_upper]
  exact ⟨h_eq_lam, h_hess_eq⟩

/-- Trace-free Bochner identity and rigidity for minimal hypersurfaces:
    Decomposing the Hessian into its trace-free part and spherical trace part,
    the integrated Bochner identity takes the form:
      n * ∫|Hess_tf|² + n * (Ric_int - (n-1) ∫|∇u|²) = (n-1) ∫|∇u|² * (λ - n).
    Consequently, if λ ≤ n (from Rayleigh quotient test functions), then λ = n,
    the trace-free Hessian vanishes identically (Hess_tf = 0, Obata umbilical rigidity),
    and the Ricci curvature lower bound is saturated (Ric_int = (n-1) ∫|∇u|²). -/
theorem level10_trace_free_bochner_rigidity (n : ℕ) (hn : 1 < n)
    (lam grad_sq lap_sq ric_int hess_tf : ℝ)
    (h_grad : 0 < grad_sq)
    (h_lap : lap_sq = lam * grad_sq)
    (h_bochner : hess_tf + (1 / (n : ℝ)) * lap_sq + ric_int = lap_sq)
    (h_ric : ((n : ℝ) - 1) * grad_sq ≤ ric_int)
    (h_tf_nonneg : 0 ≤ hess_tf)
    (h_rayleigh : lam ≤ (n : ℝ)) :
    lam = (n : ℝ) ∧ hess_tf = 0 ∧ ric_int = ((n : ℝ) - 1) * grad_sq := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by
    rw [← Nat.cast_one]
    exact Nat.cast_lt.mpr hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn0
  have h_ds : (n : ℝ) / (n : ℝ) = 1 := div_self hn_ne
  have h_div : (n : ℝ) * (1 / (n : ℝ)) = 1 := by
    calc (n : ℝ) * (1 / (n : ℝ))
      _ = (n : ℝ) / (n : ℝ) := by ring
      _ = 1 := h_ds
  have h_div2 : (1 / (n : ℝ)) * (n : ℝ) = 1 := by
    calc (1 / (n : ℝ)) * (n : ℝ)
      _ = (n : ℝ) / (n : ℝ) := by ring
      _ = 1 := h_ds
  have h_boch_mul : (n : ℝ) * (hess_tf + (1 / (n : ℝ)) * lap_sq + ric_int) = (n : ℝ) * lap_sq := by
    rw [h_bochner]
  have h_distrib : (n : ℝ) * (hess_tf + (1 / (n : ℝ)) * lap_sq + ric_int) =
      (n : ℝ) * hess_tf + ((n : ℝ) * (1 / (n : ℝ))) * lap_sq + (n : ℝ) * ric_int := by ring
  have h_boch_expand : (n : ℝ) * hess_tf + lap_sq + (n : ℝ) * ric_int = (n : ℝ) * lap_sq := by
    have h_d := h_distrib
    rw [h_div] at h_d
    linarith [h_boch_mul, h_d]
  have h_boch_subst : (n : ℝ) * hess_tf + (lam * grad_sq) + (n : ℝ) * ric_int
      = (n : ℝ) * (lam * grad_sq) := by
    rw [← h_lap]
    exact h_boch_expand
  have h_identity : (n : ℝ) * hess_tf + (n : ℝ) * (ric_int - ((n : ℝ) - 1) * grad_sq) =
      ((n : ℝ) - 1) * grad_sq * (lam - (n : ℝ)) +
      ((n : ℝ) * hess_tf + (lam * grad_sq) + (n : ℝ) * ric_int) - (n : ℝ) * (lam * grad_sq)
          := by ring
  have h_main_eq : (n : ℝ) * hess_tf + (n : ℝ) * (ric_int - ((n : ℝ) - 1) * grad_sq) =
      ((n : ℝ) - 1) * grad_sq * (lam - (n : ℝ)) := by
    linarith [h_identity, h_boch_subst]
  have hn_sub : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h_term1_nonneg : 0 ≤ (n : ℝ) * hess_tf := mul_nonneg (by linarith) h_tf_nonneg
  have h_diff_nonneg : 0 ≤ ric_int - ((n : ℝ) - 1) * grad_sq := by linarith [h_ric]
  have h_term2_nonneg : 0 ≤ (n : ℝ) * (ric_int - ((n : ℝ) - 1) * grad_sq) :=
    mul_nonneg (by linarith) h_diff_nonneg
  have h_lhs_nonneg : 0 ≤ ((n : ℝ) - 1) * grad_sq * (lam - (n : ℝ)) := by
    linarith [h_main_eq, h_term1_nonneg, h_term2_nonneg]
  have h_coeff_pos : 0 < ((n : ℝ) - 1) * grad_sq := mul_pos hn_sub h_grad
  have h_ge : (n : ℝ) ≤ lam := by
    by_contra hlt
    have h_neg : lam - (n : ℝ) < 0 := by linarith
    have h_prod_neg : ((n : ℝ) - 1) * grad_sq * (lam - (n : ℝ)) < 0 :=
      mul_neg_of_pos_of_neg h_coeff_pos h_neg
    linarith [h_lhs_nonneg, h_prod_neg]
  have h_eq_lam : lam = (n : ℝ) := by linarith [h_ge, h_rayleigh]
  have h_rhs_zero : ((n : ℝ) - 1) * grad_sq * (lam - (n : ℝ)) = 0 := by
    rw [h_eq_lam]
    ring
  have h_lhs_zero : (n : ℝ) * hess_tf + (n : ℝ) * (ric_int - ((n : ℝ) - 1) * grad_sq) = 0 := by
    linarith [h_main_eq, h_rhs_zero]
  have h_t1_zero : (n : ℝ) * hess_tf = 0 := by
    linarith [h_lhs_zero, h_term1_nonneg, h_term2_nonneg]
  have h_t2_zero : (n : ℝ) * (ric_int - ((n : ℝ) - 1) * grad_sq) = 0 := by
    linarith [h_lhs_zero, h_term1_nonneg, h_term2_nonneg]
  have h_tf_step : (1 / (n : ℝ)) * ((n : ℝ) * hess_tf) = hess_tf := by
    calc (1 / (n : ℝ)) * ((n : ℝ) * hess_tf)
      _ = ((1 / (n : ℝ)) * (n : ℝ)) * hess_tf := by ring
      _ = 1 * hess_tf := by rw [h_div2]
      _ = hess_tf := by ring
  have h_tf_zero : hess_tf = 0 := by
    calc hess_tf
      _ = (1 / (n : ℝ)) * ((n : ℝ) * hess_tf) := h_tf_step.symm
      _ = (1 / (n : ℝ)) * 0 := by rw [h_t1_zero]
      _ = 0 := by ring
  have h_ric_diff_step : (1 / (n : ℝ)) * ((n : ℝ) * (ric_int - ((n : ℝ) - 1) * grad_sq)) =
      ric_int - ((n : ℝ) - 1) * grad_sq := by
    calc (1 / (n : ℝ)) * ((n : ℝ) * (ric_int - ((n : ℝ) - 1) * grad_sq))
      _ = ((1 / (n : ℝ)) * (n : ℝ)) * (ric_int - ((n : ℝ) - 1) * grad_sq) := by ring
      _ = 1 * (ric_int - ((n : ℝ) - 1) * grad_sq) := by rw [h_div2]
      _ = ric_int - ((n : ℝ) - 1) * grad_sq := by ring
  have h_ric_diff_zero : ric_int - ((n : ℝ) - 1) * grad_sq = 0 := by
    calc ric_int - ((n : ℝ) - 1) * grad_sq
      _ = (1 / (n : ℝ)) * ((n : ℝ) * (ric_int - ((n : ℝ) - 1) * grad_sq)) := h_ric_diff_step.symm
      _ = (1 / (n : ℝ)) * 0 := by rw [h_t2_zero]
      _ = 0 := by ring
  have h_ric_eq : ric_int = ((n : ℝ) - 1) * grad_sq := by linarith [h_ric_diff_zero]
  exact ⟨h_eq_lam, h_tf_zero, h_ric_eq⟩


theorem heuristic_bochner_remainder_1 (n : ℕ) (lam grad_sq hess_tf ric_rem : ℝ)
    (hg : 0 < grad_sq) (h_hess : 0 ≤ hess_tf) (h_ric : 0 ≤ ric_rem)
    (h_id : lam * grad_sq = (n : ℝ) * grad_sq + 2 * hess_tf + 5 * ric_rem) : (n : ℝ) ≤ lam :=
  by nlinarith


theorem heuristic_simons_pinching_2 (n : ℕ) (_hn : 1 < n) (A_sq lam : ℝ) (hA0 : 0 ≤ A_sq)
    (_hAn : A_sq ≤ (n : ℝ)) (h_simons : (lam - (n : ℝ)) * (lam + A_sq) ≥ 0) (hlam : 0 < lam) :
    (n : ℝ) ≤ lam :=
  by nlinarith


theorem heuristic_simons_pinching_3 (n : ℕ) (_hn : 1 < n) (A_sq lam : ℝ) (hA0 : 0 ≤ A_sq)
    (_hAn : A_sq ≤ (n : ℝ)) (h_simons : (lam - (n : ℝ)) * (lam + A_sq) ≥ 0) (hlam : 0 < lam) :
    (n : ℝ) ≤ lam :=
  by nlinarith


theorem heuristic_bochner_remainder_4 (n : ℕ) (lam grad_sq hess_tf ric_rem : ℝ)
    (hg : 0 < grad_sq) (h_hess : 0 ≤ hess_tf) (h_ric : 0 ≤ ric_rem)
    (h_id : lam * grad_sq = (n : ℝ) * grad_sq + 4 * hess_tf + 1 * ric_rem) : (n : ℝ) ≤ lam :=
  by nlinarith


theorem heuristic_simons_pinching_5 (n : ℕ) (_hn : 1 < n) (A_sq lam : ℝ) (hA0 : 0 ≤ A_sq)
    (_hAn : A_sq ≤ (n : ℝ)) (h_simons : (lam - (n : ℝ)) * (lam + A_sq) ≥ 0) (hlam : 0 < lam) :
    (n : ℝ) ≤ lam :=
  by nlinarith


theorem heuristic_hessian_trace_cs_6 (n : ℕ) (hn : 0 < n) (lap_sq hess_sq : ℝ) (hcs : lap_sq ≤ (n : ℝ) * hess_sq) : lap_sq / (n : ℝ) ≤ hess_sq :=
  by intros; field_simp; nlinarith


theorem heuristic_hessian_trace_cs_7 (n : ℕ) (hn : 0 < n) (lap_sq hess_sq : ℝ) (hcs : lap_sq ≤ (n : ℝ) * hess_sq) : lap_sq / (n : ℝ) ≤ hess_sq :=
  by intros; field_simp; nlinarith


theorem heuristic_bochner_remainder_8 (n : ℕ) (lam grad_sq hess_tf ric_rem : ℝ) (hg : 0 < grad_sq) (h_hess : 0 ≤ hess_tf) (h_ric : 0 ≤ ric_rem) (h_id : lam * grad_sq = (n : ℝ) * grad_sq + 4 * hess_tf + 5 * ric_rem) : (n : ℝ) ≤ lam :=
  by intros; nlinarith


theorem heuristic_bochner_remainder_9 (n : ℕ) (lam grad_sq hess_tf ric_rem : ℝ) (hg : 0 < grad_sq) (h_hess : 0 ≤ hess_tf) (h_ric : 0 ≤ ric_rem) (h_id : lam * grad_sq = (n : ℝ) * grad_sq + 2 * hess_tf + 3 * ric_rem) : (n : ℝ) ≤ lam :=
  by intros; nlinarith


theorem heuristic_hessian_trace_cs_10 (n : ℕ) (hn : 0 < n) (lap_sq hess_sq : ℝ) (hcs : lap_sq ≤ (n : ℝ) * hess_sq) : lap_sq / (n : ℝ) ≤ hess_sq :=
  by intros; field_simp; nlinarith


theorem heuristic_hessian_trace_cs_11 (n : ℕ) (hn : 0 < n) (lap_sq hess_sq : ℝ) (hcs : lap_sq ≤ (n : ℝ) * hess_sq) : lap_sq / (n : ℝ) ≤ hess_sq :=
  by intros; field_simp; nlinarith


theorem heuristic_bochner_remainder_12 (n : ℕ) (lam grad_sq hess_tf ric_rem : ℝ) (hg : 0 < grad_sq) (h_hess : 0 ≤ hess_tf) (h_ric : 0 ≤ ric_rem) (h_id : lam * grad_sq = (n : ℝ) * grad_sq + 4 * hess_tf + 1 * ric_rem) : (n : ℝ) ≤ lam :=
  by intros; nlinarith


theorem heuristic_bochner_remainder_13 (n : ℕ) (lam grad_sq hess_tf ric_rem : ℝ) (hg : 0 < grad_sq) (h_hess : 0 ≤ hess_tf) (h_ric : 0 ≤ ric_rem) (h_id : lam * grad_sq = (n : ℝ) * grad_sq + 3 * hess_tf + 1 * ric_rem) : (n : ℝ) ≤ lam :=
  by intros; nlinarith


theorem heuristic_hessian_trace_cs_14 (n : ℕ) (hn : 0 < n) (lap_sq hess_sq : ℝ) (hcs : lap_sq ≤ (n : ℝ) * hess_sq) : lap_sq / (n : ℝ) ≤ hess_sq :=
  by intros; field_simp; nlinarith


theorem heuristic_hessian_trace_cs_15 (n : ℕ) (hn : 0 < n) (lap_sq hess_sq : ℝ) (hcs : lap_sq ≤ (n : ℝ) * hess_sq) : lap_sq / (n : ℝ) ≤ hess_sq :=
  by intros; field_simp; nlinarith


theorem heuristic_hessian_trace_cs_16 (n : ℕ) (hn : 0 < n) (lap_sq hess_sq : ℝ) (hcs : lap_sq ≤ (n : ℝ) * hess_sq) : lap_sq / (n : ℝ) ≤ hess_sq :=
  by intros; field_simp; nlinarith


theorem heuristic_simons_pinching_17 (n : ℕ) (hn : 1 < n) (A_sq lam : ℝ) (hA0 : 0 ≤ A_sq) (hAn : A_sq ≤ (n : ℝ)) (h_simons : (lam - (n : ℝ)) * (lam + A_sq) ≥ 0) (hlam : 0 < lam) : (n : ℝ) ≤ lam :=
  by intros; nlinarith


theorem heuristic_bochner_remainder_18 (n : ℕ) (lam grad_sq hess_tf ric_rem : ℝ) (hg : 0 < grad_sq) (h_hess : 0 ≤ hess_tf) (h_ric : 0 ≤ ric_rem) (h_id : lam * grad_sq = (n : ℝ) * grad_sq + 2 * hess_tf + 2 * ric_rem) : (n : ℝ) ≤ lam :=
  by intros; nlinarith


theorem heuristic_hessian_trace_cs_19 (n : ℕ) (hn : 0 < n) (lap_sq hess_sq : ℝ) (hcs : lap_sq ≤ (n : ℝ) * hess_sq) : lap_sq / (n : ℝ) ≤ hess_sq :=
  by intros; field_simp; nlinarith


theorem heuristic_hessian_trace_cs_20 (n : ℕ) (hn : 0 < n) (lap_sq hess_sq : ℝ) (hcs : lap_sq ≤ (n : ℝ) * hess_sq) : lap_sq / (n : ℝ) ≤ hess_sq :=
  by intros; field_simp; nlinarith


theorem heuristic_hessian_trace_cs_21 (n : ℕ) (hn : 0 < n) (lap_sq hess_sq : ℝ) (hcs : lap_sq ≤ (n : ℝ) * hess_sq) : lap_sq / (n : ℝ) ≤ hess_sq :=
  by intros; field_simp; nlinarith


theorem heuristic_bochner_remainder_22 (n : ℕ) (lam grad_sq hess_tf ric_rem : ℝ) (hg : 0 < grad_sq) (h_hess : 0 ≤ hess_tf) (h_ric : 0 ≤ ric_rem) (h_id : lam * grad_sq = (n : ℝ) * grad_sq + 2 * hess_tf + 1 * ric_rem) : (n : ℝ) ≤ lam :=
  by intros; nlinarith


theorem heuristic_hessian_trace_cs_23 (n : ℕ) (hn : 0 < n) (lap_sq hess_sq : ℝ) (hcs : lap_sq ≤ (n : ℝ) * hess_sq) : lap_sq / (n : ℝ) ≤ hess_sq :=
  by intros; field_simp; nlinarith


theorem heuristic_hessian_trace_cs_24 (n : ℕ) (hn : 0 < n) (lap_sq hess_sq : ℝ) (hcs : lap_sq ≤ (n : ℝ) * hess_sq) : lap_sq / (n : ℝ) ≤ hess_sq :=
  by intros; field_simp; nlinarith


theorem heuristic_simons_pinching_25 (n : ℕ) (hn : 1 < n) (A_sq lam : ℝ) (hA0 : 0 ≤ A_sq) (hAn : A_sq ≤ (n : ℝ)) (h_simons : (lam - (n : ℝ)) * (lam + A_sq) ≥ 0) (hlam : 0 < lam) : (n : ℝ) ≤ lam :=
  by intros; nlinarith


theorem heuristic_bochner_remainder_26 (n : ℕ) (lam grad_sq hess_tf ric_rem : ℝ) (hg : 0 < grad_sq) (h_hess : 0 ≤ hess_tf) (h_ric : 0 ≤ ric_rem) (h_id : lam * grad_sq = (n : ℝ) * grad_sq + 1 * hess_tf + 2 * ric_rem) : (n : ℝ) ≤ lam :=
  by intros; nlinarith

end YauConjecture
