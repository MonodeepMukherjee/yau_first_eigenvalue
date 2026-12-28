# 03 Weighted Reilly: where the factor 2 goes, and a barrier

**Setup.** Σⁿ ⊂ Sⁿ⁺¹ closed embedded minimal, not assumed homogeneous; Ω one side, m=n+1, ν outer, Δ_Σu=−λu,
f an extension of u with Δf=−cf (c constant), T0=∇²f−(Δf/m)g. For V, W on Ω̄ with W=0 on Σ and a field X with X_ν=0 on Σ,
Reilly (Qiu–Xia form, K=1) + Green + div(f²X) give, when V=0 on Σ, for **every** trace u and every number λ
(eigenfunction or not):

(*) ∫V|T0|² + ∫_Σ V_ν(|∇u|²−λu²) − ½∫_Σ W_ν u² = ∫_Ω [ S(∇f,∇f) + 2f⟨X,∇f⟩ + Q f² ],
S=((2λ−n)V+W+ΔV)g−∇²V,  Q=(nc²/m−2λc)V−cW−λΔV−½ΔW+div X.

A *pointwise certificate* excluding λ: V≥0, V≢0, the form [[S,X],[X,Q]] ≤ 0 everywhere, and W_ν≤0 on Σ.
The form [[S,X],[X,Q]] is also the bulk form when V≠0 on Σ (then boundary terms with h, V_ν enter as well).

## 1. Exact loss budget. PROVED (one line; probably known)
For harmonic f± on both sides the h(∇u,∇u) terms cancel, so 2λ = n + Σ∫|∇²f±|² / Σ∫|∇f±|².
Choi–Wang drops exactly the Hessian term; Yau is the statement that this ratio is ≥ n. Per-mode numbers: results.json `budget`.

## 2. Barrier theorem. PROVED (by hand below; not formalised, not refereed)
**If Σ is not a great sphere, no pointwise certificate (V,W,X,c) excludes any λ > n/2.**
1. *V must vanish on Σ.* On Σ, W=0 and H=0 give S(ν,ν)=(2λ−n)V+Δ_ΣV ≤ 0. Integrate over Σ: (2λ−n)∫_ΣV ≤ 0, so V|_Σ≡0.
   This covers the two-sided argument too, and any X and c (c may be a function here).
2. *V_ν is constant.* Now S(ν,ν)=0 on Σ, so the row S(ν,e_j)=−∇²V(ν,e_j)=−∂_jV_ν vanishes, and X_ν=0. Σ is connected,
   so V_ν=−κ, κ≥0.
3. *κ>0.* If κ=0, (*) gives ∫V|T0|² ≤ 0 for every solution of Δf=−cf on Ω, so all of them are affine
   functions of x near a point where V>0, hence on Ω. That solution space is infinite dimensional: contradiction.
4. *c not a Dirichlet eigenvalue of Ω.* Solve Δf=−cf, f=1 on Σ. The left of (*) is ≥ κλ|Σ| > 0, the right ≤ 0: contradiction.
5. *c a Dirichlet eigenvalue.* Take e≠0, Δe=−ce, e|_Σ=0: (*) gives ∫V|T0(e)|²≤0, so ∇²e=φg on Ω, e=⟨a,x⟩+b, and
   Δe=−ce with c>0 forces b=0. So Σ={⟨a,x⟩=0} is a great sphere. ∎

**Sharp:** on the hemisphere V=x, W=2(n−λ)x, X=0, c=n+1 gives S=Q=0 and W_ν<0: every λ<n is excluded. At n/2, V=1 works.
Reading: the lost factor 2 cannot be regained by re-weighting. The certificate must hold for all f, so it also sees u=1.
Two sides with V=0 on Σ: same proof, summing κ± and W_ν±.

## 3. What input does help. PROVED (conditional)
V=1, both sides, ρ=∫f²/∫|∇f|² (sum of both sides), 0≤c<m, cρ<1: **λ ≥ (n/2)(1−c²ρ/m)/(1−cρ)**.
From 2λ(D−cP)=nD−(n/m)c²P+ΣT0². If ρ were the same for all c, the best choice is c=(1−√(1−mρ))/ρ, value
n(1−√(1−mρ))/(mρ): n/2 as ρ→0 and n as ρ→1/m. In fact ρ depends on c. A lower bound on ρ is a non-pointwise input
(f is not concentrated in thin necks); I have no such bound for general Σ.

## 4. Checks (all in run.py)
- NUMERICAL: full weighted Reilly for generic non-separable f, V on the solid Clifford torus; separated modes; (*) for
  arbitrary λ and u incl. u=1. See `reilly_generic_check`, `budget[].one_side[].reilly_resid`, `barrier_identity`.
  Residuals: ≤1e-15 (generic, 20 nodes/axis), ≤3e-8 (modes), ≤3e-7 absolute ((*), from cutting t<1e-4 at the core).
- Budget, S¹×S¹ mode (1,0): one side Hess/D=5.188, h/D=−3.188; other side 0.812, +1.188; two-sided Hess/D=2=n, so λ=2.
- §3 for that mode: certified λ/n = 0.5, 0.718, 0.9993 at c/(n+1) = 0, 0.5, 0.999. For (1,1) (λ=2n) at most about 0.55.
- NUMERICAL falsification test: linear programme for the least violation s over polynomial V,W,X (Clifford symmetry; degree 4
  and 8; c/(n+1) in {.25,.5,.75,1}; s re-evaluated on a 7x finer grid). S¹×S¹: s=−0.202, 0, +0.157 at λ/n=.45,.5,.55;
  S¹×S², S²×S¹ also change sign at n/2; the hemisphere stays at s=0 up to .9n. Agrees with §2 (V left free on Σ).
- Failed first attempt: a finite-difference version of this programme did not converge (S¹×S¹, λ=.8n: s=.67,.54,0 for
  N=20,40,80, the last contradicting §2). I attribute it to grid-scale oscillating V, not diagnosed; it was replaced.
- run.py takes about 1 min CPU (longer when the machine is loaded).

## Not established
- Not a barrier for: weights depending on f (p-type |∇f|^{p−2}, V(f)), Pohozaev multipliers ⟨Y,∇f⟩Δf, drift extensions,
  non-constant c in steps 3–5, or proofs that keep part of ∫|T0|². Nothing here improves n/2 unconditionally.
- Smoothness V,W∈C²(Ω̄), X∈C¹(Ω̄) is assumed; kinks inside Ω are not treated.
## Prior art (from memory)
Choi–Wang 1983 (n/2); Reilly 1977; Qiu–Xia 2015 (weighted Reilly); Duncan–Sire–Spruck (n/2 + a(n)/(Λ⁶+b(n)), Λ=max|A|: gains by
using curvature input, consistent with §2). I did not search for an earlier version of the barrier.
