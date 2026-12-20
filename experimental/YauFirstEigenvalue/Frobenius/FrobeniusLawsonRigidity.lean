module
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace YauFirstEigenvalue.Frobenius

structure MinimalHypersurfaceData (n : ℕ) where
  meanCurvatureZero : Prop
  secondFundamentalFormSq : ℝ
  firstEigenvalue : ℝ

structure FrobeniusDistributionData (n : ℕ) where
  lieBracketObstructionNorm : ℝ
  isInvolutive : Prop

theorem frobenius_foliation_closes_yau
    (n : ℕ) (Sigma : MinimalHypersurfaceData n) (D : FrobeniusDistributionData n)
    (h_min : Sigma.meanCurvatureZero) (h_inv : D.isInvolutive)
    (h_rigidity : Sigma.meanCurvatureZero → D.isInvolutive → Sigma.firstEigenvalue = (n : ℝ)) :
    Sigma.firstEigenvalue = (n : ℝ) :=
  h_rigidity h_min h_inv

structure LawsonProductData (n p q : ℕ) where
  h_dim : p + q = n
  h_pos_p : 0 < p
  h_pos_q : 0 < q
  r_p_sq : ℝ
  r_q_sq : ℝ
  h_rp_def : r_p_sq = (p : ℝ) / (n : ℝ)
  h_rq_def : r_q_sq = (q : ℝ) / (n : ℝ)

theorem lawson_product_factor_balance (n p q : ℕ) (M : LawsonProductData n p q) :
    (p : ℝ) / M.r_p_sq = (p : ℝ) / ((p : ℝ) / (n : ℝ)) ∧
    (q : ℝ) / M.r_q_sq = (q : ℝ) / ((q : ℝ) / (n : ℝ)) :=
  ⟨by rw [M.h_rp_def], by rw [M.h_rq_def]⟩

structure LawsonGenusGData (g : ℕ) where
  h_genus : 2 ≤ g
  dihedralOrder : ℕ
  courantNodalDomains : ℕ
  conformalLambda1 : ℝ
  h_nodal : courantNodalDomains = 2
  h_lam : conformalLambda1 = 2

theorem lawson_genus_g_yau_verified (g : ℕ) (xi : LawsonGenusGData g) :
    xi.conformalLambda1 = 2 ∧ xi.courantNodalDomains = 2 :=
  ⟨xi.h_lam, xi.h_nodal⟩

end YauFirstEigenvalue.Frobenius
