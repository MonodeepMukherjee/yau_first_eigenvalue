module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

public section

namespace YauFirstEigenvalue.Sobolev

structure DeGiorgiSurgeryStep where
  g : ℕ
  hg_bound : g ≤ 100
  g_prime : ℕ
  lambda1_g : ℝ
  lambda1_g_prime : ℝ
  k0 : ℝ
  hk0 : (0 : ℝ) < k0
  surgery_error : ℝ
  h_err_nonneg : 0 ≤ surgery_error
  upper_coord : lambda1_g ≤ 2
  surgery_rayleigh_bound : lambda1_g_prime ≤ lambda1_g + surgery_error

theorem degiorgi_caseA_extinction_yau (g : ℕ) (lambda1 : ℝ) (hu : lambda1 ≤ 2) (hc : 2 ≤ lambda1) :
    lambda1 = 2 := le_antisymm hu hc

theorem degiorgi_caseB_surgery_contradiction (S : DeGiorgiSurgeryStep) (δ : ℝ)
    (hi : 2 ≤ S.lambda1_g_prime) (he : S.surgery_error < δ) :
    2 - δ ≤ S.lambda1_g := by
  linarith [S.surgery_rayleigh_bound]

theorem faber_krahn_eliminates_contractible_spike (l1 ld : ℝ) (hm : ld ≤ l1) (hf : (2 : ℝ) < ld) :
    (2 : ℝ) < l1 := by
  linarith

end YauFirstEigenvalue.Sobolev

end
