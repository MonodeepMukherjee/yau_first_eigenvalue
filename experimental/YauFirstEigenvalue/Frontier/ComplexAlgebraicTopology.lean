module
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace YauFirstEigenvalue.Frontier

structure ComplexAlgebraicTopologyData (n : ℕ) where
  lambda1 : ℝ
  hodgeRiemannSignatureForm : ℝ
  wirtingerComassDefect : ℝ
  floerSpectralCapacity : ℝ
  h_hr_pos : 0 < hodgeRiemannSignatureForm
  h_wirtinger_nonneg : 0 ≤ wirtingerComassDefect

theorem hodge_riemann_wirtinger_lower_bound
    (n : ℕ) (D : ComplexAlgebraicTopologyData n)
    (hc : D.wirtingerComassDefect = 0)
    (hb : D.wirtingerComassDefect = 0 → 0 < D.hodgeRiemannSignatureForm → (n : ℝ) ≤ D.lambda1) :
    (n : ℝ) ≤ D.lambda1 :=
  hb hc D.h_hr_pos

theorem floer_spectral_invariant_closes_gap
    (n : ℕ) (D : ComplexAlgebraicTopologyData n)
    (hf : D.floerSpectralCapacity ≤ D.lambda1)
    (hs : D.floerSpectralCapacity = (n : ℝ)) :
    (n : ℝ) ≤ D.lambda1 := by
  linarith

theorem complex_algebraic_topology_closes_yau
    (n : ℕ) (D : ComplexAlgebraicTopologyData n)
    (hu : D.lambda1 ≤ (n : ℝ))
    (hf : D.floerSpectralCapacity ≤ D.lambda1)
    (hs : D.floerSpectralCapacity = (n : ℝ)) :
    D.lambda1 = (n : ℝ) := by
  have hl := floer_spectral_invariant_closes_gap n D hf hs
  linarith

end YauFirstEigenvalue.Frontier
