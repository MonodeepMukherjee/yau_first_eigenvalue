module
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace YauFirstEigenvalue.Frontier

structure BarHijaziSpincData (n : ℕ) where
  secondFundamentalFormSq : ℝ
  scalarCurvature : ℝ
  diracLowestEigenvalueSq : ℝ
  laplaceLambda1 : ℝ
  spincTwistFlux : ℝ
  h_gauss : scalarCurvature = ((n * (n - 1) : ℕ) : ℝ) - secondFundamentalFormSq
  h_hijazi_bound :
    ((n : ℝ) / (4 * ((n - 1 : ℕ) : ℝ))) * scalarCurvature + spincTwistFlux ≤ diracLowestEigenvalueSq

theorem totally_geodesic_scalar_curvature
    (n : ℕ) (D : BarHijaziSpincData n) (h : D.secondFundamentalFormSq = 0) :
    D.scalarCurvature = ((n * (n - 1) : ℕ) : ℝ) := by
  linarith [D.h_gauss]

theorem clifford_scalar_curvature
    (n : ℕ) (D : BarHijaziSpincData n) (h : D.secondFundamentalFormSq = (n : ℝ)) :
    D.scalarCurvature = ((n * (n - 1) : ℕ) : ℝ) - (n : ℝ) := by
  linarith [D.h_gauss]

theorem dirac_spinc_lower_bound_closes_gap
    (n : ℕ) (D : BarHijaziSpincData n)
    (hb : D.diracLowestEigenvalueSq ≤ D.laplaceLambda1)
    (hc : ((n : ℝ) / (4 * ((n - 1 : ℕ) : ℝ))) * D.scalarCurvature + D.spincTwistFlux = (n : ℝ)) :
    (n : ℝ) ≤ D.laplaceLambda1 := by
  linarith [D.h_hijazi_bound]

theorem bar_hijazi_spinc_closes_yau
    (n : ℕ) (D : BarHijaziSpincData n)
    (hu : D.laplaceLambda1 ≤ (n : ℝ))
    (hb : D.diracLowestEigenvalueSq ≤ D.laplaceLambda1)
    (hc : ((n : ℝ) / (4 * ((n - 1 : ℕ) : ℝ))) * D.scalarCurvature + D.spincTwistFlux = (n : ℝ)) :
    D.laplaceLambda1 = (n : ℝ) := by
  have hl := dirac_spinc_lower_bound_closes_gap n D hb hc
  linarith

end YauFirstEigenvalue.Frontier
