# YauFirstEigenvalue

[![Lean CI](https://github.com/MonodeepMukherjee/yau_first_eigenvalue/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/MonodeepMukherjee/yau_first_eigenvalue/actions/workflows/lean_action_ci.yml)
![Lean](https://img.shields.io/badge/Lean-v4.36.0-blue)
![Mathlib](https://img.shields.io/badge/Mathlib-v4.36.0-blueviolet)
![sorry-free](https://img.shields.io/badge/sorry%20%2F%20axiom-0-brightgreen)

**Machine-checked mathematics around an open problem, built with an AI proof-search loop.**
This repository formalizes, in Lean 4 / Mathlib, the known reductions around **Yau's first
eigenvalue conjecture**. It uses that formal scaffolding to **audit a recent claimed proof**, and
ships the AI proof-search harness (AIDE²) and the numerics used to cross-check the results.

> **Conjecture (Yau, 1982).** If $\Sigma^n \subset \mathbb{S}^{n+1}$ is a closed embedded minimal
> hypersurface, then the first nonzero eigenvalue of its Laplacian is $\lambda_1(\Sigma) = n$.

The conjecture is **open**, and this repository does not prove it. Every input that is not proved
(Reilly's formula, Bochner, Frankel separation, the divergence theorem, Brouwer in dimension $\ge 2$)
is stated as an **explicit Lean hypothesis**, never an `axiom`, so each result shows exactly what it
depends on.

## Headline: a formal audit of a claimed proof

[Zeng, arXiv:2508.06123](https://arxiv.org/abs/2508.06123) claims a proof of Yau's conjecture.
[`Inequalities/ZengAudit.lean`](YauFirstEigenvalue/Inequalities/ZengAudit.lean) isolates the
decisive step of §8.2 and checks it in Lean, with no `sorry` and no `axiom`.

| Lean theorem | What it shows |
|---|---|
| `not_zengInference` | The inference "Rayleigh quotients $R[u_\beta]\to n$ and $u_\beta\to x_i$, hence $\lambda_1 = n$" is **false** as stated: there is an explicit counterexample |
| `rayleigh_limit_upper` | What the step does yield is only $\lambda_1 \le n$, which was already known |
| `zeng_argument_overclaims_on_equator` | On the totally geodesic $S^n\subset S^{n+1}$, the same steps applied to a degree-2 harmonic would give $\lambda_1 = 2(n+1)$, while the true value is $n$ |

The argument proves too much, so the conjecture stays open. This is a small, concrete case of
formal verification catching a gap in an informal proof of a famous open problem, and anyone can
recheck it with `lake build`.

## At a glance

| | |
|---|---|
| **Zero `sorry` / `axiom`** | 39 Lean modules, ~413 theorems, ~7,200 lines, built in CI against a pinned Mathlib |
| **Yau's conjecture proved for Clifford hypersurfaces** | $\lambda_1 = n$ on every $S^k\times S^{n-k}$, by exact minimization over the full spectrum |
| **Both ends of the window** | $\lambda_1 \le n$ (coordinate functions) and $\lambda_1 \ge n/2$ (Choi–Wang) |
| **Structural results** | Jacobi-index count: any counterexample has Morse index $\ge 6$. Pointwise Simons identity proved from the Codazzi and Gauss equations |
| **Explicit hypotheses** | Every unproved input is a named hypothesis, never an axiom; see [Status](#status) |
| **Numerical cross-checks** | 52 meshes of Lawson and Karcher–Pinkall–Sterling surfaces in $\mathbb{S}^3$: discrete $\lambda_1$ within ~0.15% of $n=2$ |
| **AIDE² proof search** | Two-loop LLM agent: the outer loop rewrites the strategy, the inner loop is a Lean tactic bandit. Search trees and verified proofs are logged; see [below](#aide-proof-search) |

<p align="center">
  <img src="docs/figures/roadmap.png" alt="The window n/2 ≤ λ₁ ≤ n and what is formalized" width="900">
</p>

## Status

| Result | Module | What is formal |
|---|---|---|
| **Yau's conjecture for Clifford hypersurfaces** $S^k\times S^{n-k}$: $\lambda_1 = n$ | `CliffordSpectrum` | Exact minimization over the full product spectrum (`IsLeast`); only the classical sphere-spectrum formula is taken as the model |
| Isoparametric hypersurfaces ($g\in\{1,2,3,4,6\}$): $2n=g(m_1+m_2)$, $\lvert A\rvert^2=(g-1)n$, Cartan–Münzner algebra, minimal level $t^*=(m_2-m_1)/(m_1+m_2)$ | `Inequalities/Isoparametric` | Proved from the cotangent power-sum model (checked by addition-formula identities for $g=2,3,4,6$; for $g=6$ the shift $\cot 3(\theta+\pi/6)=-1/\cot 3\theta$ is proved as a rational identity, `triple_shift`); polar-coordinate identities are named hypotheses. **$\lambda_1=n$ is a conditional reduction**: the Tang–Yan gradient-alignment bound is assumed, and a witness shows it is not redundant |
| $\lambda_1 \le n$ via coordinate functions | `Inequalities/CoordinateIntegral` | Measure-theoretic: Mathlib integrals over a finite measure space. **Pointwise identities proved** (`coordinate_upper_bound_frame`): $\sum x_i^2 = 1$ from $x\in S^{N-1}$, and $\sum\lvert\nabla x_i\rvert^2 = n$ by Parseval on an orthonormal tangent frame (also from $\Delta x=-nx$ and the product rule, `coordinate_gradient_sum_bochner`). Discharged: ambient-frame Parseval sum `∑|∇x_i|^2 = n`, Bochner-Laplacian gradient sum, summed Rayleigh bound `λ_1·Area ≤ n·Area`, and divergence-free zero mean `∫x_i = 0`. Still assumed: per-coordinate integrability and Stokes divergence theorem |
| Choi–Wang $\lambda_1 \ge n/2$ | `ChoiWang`, `ChoiWang/ReillyIdentity` | Reilly's identity proved from the pointwise Bochner, Gauss and Weingarten formulas; Stokes' theorem and the harmonic extension assumed |
| Pointwise Reilly–Bochner estimate | `ChoiWang/ReillyBochner` | Real-number algebra from Bochner identity + Cauchy–Schwarz |
| Simons gap $\lvert A\rvert^2 \in \{0, n\}$ | `Inequalities/SimonsIdentity` | Integrated identity $\int\lvert\nabla A\rvert^2+\int(n-\lvert A\rvert^2)\lvert A\rvert^2=0$ **derived** from the pointwise Simons identity (`integrated_simons`); only the divergence theorem $\int\Delta\lvert A\rvert^2=0$ is assumed. `simons_gap_ae`: under $0\le\lvert A\rvert^2\le n$, $\nabla A=0$ and $(n-\lvert A\rvert^2)\lvert A\rvert^2=0$ a.e. The constant-$\lvert A\rvert^2$ dichotomy `simons_gap_dichotomy` is also kept |
| Cheeger, Courant, Hersch–Yang–Yau | `Inequalities/CheegerNodal`, `UpperBounds` | Scalar consequences of the stated inequalities; `hersch_yang_yau_from_balanced` derives $\lambda_1\,\mathrm{Area}\le 8\pi\lfloor(\gamma+3)/2\rfloor$ from balanced coordinates via the integral Rayleigh sum (conformal energy bound assumed) |
| Hersch / Yang–Yau Möbius balancing | `Inequalities/HerschBalancing` | Proved: Möbius dilations preserve the sphere; a center-of-mass map that is continuous on the closed ball and the identity on its boundary has a zero, given Brouwer; Brouwer proved in dimension 1 (IVT). Assumed: Brouwer in dimension $\ge 2$ (not in Mathlib), and continuity and boundary behavior of the center-of-mass map for atomless $\mu$ |
| Yang–Yau (1980), Theorem 2: gap $\lambda_{k+1}-\lambda_k \le m + \frac{\sqrt{\Lambda_k^2+2m^2\Lambda_k(k+1)}+\Lambda_k}{m(k+1)}$; area corollary $\lvert\Sigma\rvert \le 4\pi(g+1)$ under Yau | `Inequalities/YangYauGap` | Final optimization step of the proof fully proved; the PPW trial-function estimates (3.6)–(3.10) and Theorem 1 are hypotheses. In $S^3$: $\lambda_5 \le 4+(8+8\sqrt6)/10 \approx 6.76$ |
| Heat trace / M–P / Cheng–Yang | `Inequalities/SpectralHeatTrace` | **Proved:** an $(n+2)$-frame at $\lambda=n$ plus a distinct mode $\lambda_1$ give $Z_M(t)\ge 1+e^{-\lambda_1 t}+(n+2)e^{-nt}$, strictly above $1+(n+3)e^{-nt}$ when $\lambda_1<n$ (so $Z_M(t)\le 1+(n+3)e^{-nt}\Rightarrow\lambda_1\ge n$); $a_1=\tfrac16(n(n-1)|\Sigma|-\int|A|^2)\le\tfrac16 n(n-1)|\Sigma|$ with equality iff $|A|^2\equiv0$, and $a_1=\tfrac16 n(n-2)|\Sigma|$ when $|A|^2\equiv n$; Cheng–Yang step $\lambda_{m+1}\le(1+4/n)\frac1m\sum_{k\le m}\lambda_k$. The heat-trace bound and Cheng–Yang inequality are hypotheses in `heat_trace_cheng_yang_sandwich` |
| Spectral sandwich | `Inequalities/SpectralSandwich` | Combines the above; the step "gap closure ⇒ $\lambda_1 \ge n$" is a hypothesis. `lambda1_eq_n_of_steklov` / `unified_sandwich_of_steklov` discharge it from the Steklov bridge below (still conditional on the comparison hypothesis) |
| Steklov eigenspaces and DtN bridge (29 theorems) | `Inequalities/SteklovEigenspace` | **Proved:** abstract DtN framework (`SteklovDomainData`): $\sigma_1=\inf R$, Dirichlet principle, $R=\sigma$ on $E_\sigma(\mathcal D)$, and eigenspace alignment (a mean-zero minimizer lies in $E_{\sigma_1}$, by first variation); $\Delta_{S^{n+1}}x_a=-(n+1)x_a$, $\operatorname{Hess}x_a=-x_a g$, $\partial_\nu x_a=\nu_a$; the Reilly–Steklov identity $\int_\Omega(\lvert\operatorname{Hess}\hat u\rvert^2+n\lvert\nabla\hat u\rvert^2)=\int_\Sigma(2\lambda_1u\partial_\nu\hat u-\mathrm{II})$ from Reilly/Green/eigen fields, and the exact criterion $\lambda_1\ge n\iff n\int\lvert\nabla\hat u\rvert^2\le\int\lvert\operatorname{Hess}\hat u\rvert^2+\int\mathrm{II}$. **Assumed:** the Steklov–Hessian comparison $\sigma_1 n\int\lvert\nabla\hat u\rvert^2\le\int\lvert\operatorname{Hess}\hat u\rvert^2+\int\mathrm{II}$; with it, $\sigma_1(\Omega_\pm)\ge1\Rightarrow\lambda_1\ge n$. **Corrections:** the coordinates are not harmonic, so they are not Steklov eigenfunctions (`last_coord_not_steklov`); $\operatorname{Hess}\hat u=-\hat u g$ with $\Delta\hat u=0$ forces $\hat u=0$. Numerically, $\sigma_1(\Omega_\pm)\approx0.627<1$ for the Clifford torus, so the hypothesis $\sigma_1\ge1$ is not necessary for $\lambda_1=n$ |
| Tang–Yan integral form; unified classification | `Inequalities/TangYanIntegral` | Tang–Yan alignment needed only for $u\perp x$ and $u\perp F$ (formally weaker); $\int F u=0$ is **proved** from $F\vert_\Sigma\equiv t$ and $\int u=0$. `spectral_classification`: $n/2\le\lambda_1\le n$, $\lvert A\rvert^2=(g-1)n$, and $\lvert A\rvert^2\in\{0,n\}\iff g\le 2$; $\lambda_1=n$ is still conditional on the Tang–Yan inequality |
| Hyperkähler reduction in $S^{4m-1}$ (24 theorems) | `Inequalities/HyperkahlerReduction` | **Proved:** for $I,J,K$ skew with the quaternion relations, $\{x,Ix,Jx,Kx\}$ is orthonormal at $\lvert x\rvert=1$ (`frame_orthonormal`); structure angles $\theta_i=\langle\nu,I_ix\rangle$ satisfy $\langle\nu,x\rangle^2+\sum\theta_i^2\le\lvert\nu\rvert^2$, so $\sum\theta_i^2\le1$; if $\Sigma=\{F=c\}$ with $\nu\parallel\nabla F$ and $F$ is invariant along $t\mapsto\cos t\,x+\sin t\,Tx$, then $\langle\nabla F,Tx\rangle=0$ by the chain rule, so $\theta_1=\theta_2=\theta_3=0$ (`sp1_invariant_angles_zero`); the $g=4$, $(2,2m-3)$ family has $n=4m-2$ and $\lvert A\rvert^2=3n$. Abstract $Sp(1)$-isotypic spectrum: sectorwise gaps give $\lambda_1=n$, and with gapped spin $\ge\frac12$ sectors a counterexample lies in the invariant sector. **Assumed:** the isotypic decomposition and the per-sector gaps. **Correction:** $\langle Ta,\nu\rangle$ is not a Jacobi field; it satisfies $L\psi=n\psi$ (`killing_normal_eigen`); the rotation field $\langle Tx,\nu\rangle$ vanishes when $T$ preserves $\Sigma$ |
| Jacobi index counts small eigenvalues | `Inequalities/JacobiIndexCount` | Morse index as a supremum in $\mathbb{N}_\infty$ over negative-definite subspaces; proved `index ≥ 5 + #{eigenvalues < 2}`, so with Urbano's theorem a counterexample to Yau has index $\ge 6$ (`six_le_index_of_counterexample`). Rayleigh bound and $\int\lvert A\rvert^2u^2>0$ are hypotheses |
| Fraser–Schoen cone, $\lambda_1=n\iff\sigma_1(C(\Sigma))=1$ | `Inequalities/FraserSchoenCone` | Polar separation $\Delta_C(r^\alpha u)=r^{\alpha-2}(\alpha(\alpha+n-1)u+\Delta_\Sigma u)$ with genuine derivatives of $r^\alpha$; Steklov condition $\partial_r r^\alpha\vert_{r=1}=\alpha$; bijection $\lambda=\sigma(\sigma+n-1)$; `fraser_schoen_yau_iff_steklov_one` and the $\ge$ version; Choi–Wang translated; coordinate cone functions give $\sigma_1\le1$. Fraser–Schoen energy identity $\sum_a\int\lvert\nabla u_a\rvert^2=\sigma_1\lvert\partial M\rvert$ with genuine integrals, lower bound and equality case; critical-catenoid parameter $\coth t_0=t_0$ by the IVT. Free-boundary Jacobi form: $Q_{FB}(1,1)<0$, so index $\ge1$ (`one_le_fbIndex`); null directions lie in $\ker Q_{FB}$. Assumed: the polar form of $\Delta_C$, $\sigma_1=\sigma(\lambda_1)$ (separation of variables), Green's formula, the integrations by parts. Conformality of the extremal map is **not** formalized. Translations $\langle v,\nu\rangle$ are not free-boundary Jacobi fields (rotations are) |
| Simons identity, curvature term | `Submanifold/SimonsTensor` | Fully proved tensor algebra: Ricci contraction of the Gauss equation and the curvature term of Simons' formula for any symmetric $h$, which reduces to $n\lvert A\rvert^2 - \lvert A\rvert^4$ when $h$ is traceless (minimal), in index notation over `Fin n`. **Pointwise Simons identity** $\Delta\lvert A\rvert^2 = 2\lvert\nabla A\rvert^2 + 2(n-\lvert A\rvert^2)\lvert A\rvert^2$ (`SimonsJet.simons_identity`) from Codazzi and the Ricci commutation identity, stated on the 2-jet of $A$ at a point (that a smooth hypersurface yields such jets is not formalized) |
| Twistor lifts, Ruh–Vilms, Bryant area (18 theorems) | `Submanifold/TwistorHarmonicMaps` | **Proved:** $pI+qJ+rK$ is an orthogonal complex structure for $(p,q,r)\in S^2$ (twistor fibre $\mathbb{CP}^1$ of $\mathbb{CP}^3\to S^4$); Eells–Salamon: the Hopf differential factors as $Q=V_+V_-$, so $\Sigma^2\subset S^4$ is superminimal iff $J_+$ or $J_-$ is horizontal; Ruh–Vilms $\tau(\gamma)=\nabla^\perp H$ from Codazzi; $K=1-\lvert A\rvert^2/2$, $\lvert K^\perp\rvert\le\lvert A\rvert^2/2$, $K+\lvert K^\perp\rvert=1$ when superminimal; Bryant $\lvert\Sigma\rvert=4\pi d\ge4\pi$; Veronese $K=1/3$, $\lvert A\rvert^2=4/3$, $\lvert\Sigma\rvert=12\pi$, $d=3$. `twistor_superminimal_sandwich` adds the energy bound and gives $\chi\le0$. **Assumed:** Gauss–Bonnet, normal Euler number, $2d=\chi+\chi^\perp$. **Corrections:** $K+K^\perp=1-\lvert A\rvert^2/2$ is false; the area formula is $4\pi d$, not $4\pi(d+g-1)$; the Veronese sphere has area $12\pi$ (its $\mathbb{RP}^2$ image $6\pi$) |
| Takahashi, spectral half; coordinate averaging | `Submanifold/Takahashi` | **Proved** for any linear $\Delta$ killing constants with carré du champ $\Gamma$: $\sum x_i^2=c$, $\Delta x_i=-\lambda x_i$, $\sum\Gamma(x_i,x_i)=n$ give $\lambda c=n$ (so $\lambda=n$ on the unit sphere, $c=n/\lambda$); `lambda1_le_of_rayleigh`: per-coordinate min-max bounds $\lambda_1\int x_i^2\le\int\lvert\nabla x_i\rvert^2$ (hypothesis) and $\sum E_i=n\sum N_i$ give $\lambda_1\le n$. Both in `verify/Headline.lean`. Upper bound only |
| Jacobi operator $L=\Delta+\lvert A\rvert^2+n$ | `Submanifold/JacobiOperator` | From the Gauss–Weingarten formulas on the 2-jet at a point: $\Delta x_a = H\nu_a - n x_a$, $\Delta\nu_a = -\langle\nabla H,a^T\rangle-\lvert A\rvert^2\nu_a+Hx_a$ (Codazzi), hence $Lx_a=\lvert A\rvert^2x_a$ and $L\nu_a=n\nu_a$ on minimal $\Sigma$. $Lx_a=2n\,x_a$ holds iff $\lvert A\rvert^2=2n$ (`jacobi_coord_eq_two_n_iff`). Parseval: $\sum_a x_a^2=1$, $\sum_a\lvert\nabla x_a\rvert^2=n$ |
| Frölicher–Nijenhuis bracket on $\Omega^1(\Sigma,T\Sigma)$ | `Submanifold/FrolicherNijenhuis` | **Proved** on 1-jets in an orthonormal frame: graded symmetry and skew-symmetry, $[\mathrm{Id},K]=0$, $[K,K]=2N_K$ and $N_J=0$ for parallel $J$, the Leibniz rule $[K,\varphi M]=\varphi[K,M]+d\varphi\wedge_K M$. For the shape operator: Codazzi cancellation $\tfrac12[A,A](X,Y)=(\nabla_{AX}A)Y-(\nabla_{AY}A)X$, $[A,A]=0$ when $A=0$ or $\nabla A=0$, the bound $\lvert\tfrac12[A,A]\rvert^2\le4\lvert A\rvert^2\lvert\nabla A\rvert^2=2\lvert A\rvert^2(\Delta\lvert A\rvert^2-2(n-\lvert A\rvert^2)\lvert A\rvert^2)$ via Simons (`fn_simons_coupling`); $[A,H_f]=(\nabla_{AX}H_f)Y-(\nabla_{AY}H_f)X+(\nabla_{H_fX}A)Y-(\nabla_{H_fY}A)X-A(R(X,Y)\nabla f)$ (`fn_bracket_shape_hessian`) and its coordinate case $H_{x_a}=-x_a\mathrm{Id}+\nu_aA$. **Conditional only:** `fn_gap_closure_conditional` gives $\lambda_1\ge\max(n/2,n-cT)$ *assuming* an improved Reilly inequality and a defect–torsion comparison; neither is proved. **Correction:** no trace of $[A,A]$ equals the Simons term (the bracket is linear in $\nabla A$) |
| Area monotonicity, $\lvert\Sigma\rvert\ge\lvert S^n\rvert$ | `GMT/VarifoldMonotonicity` | Proved: the ODE step $kM\le rM'\Rightarrow M(r)/r^k$ nondecreasing (mean value theorem), density comparison $\Theta(0^+)\le\Theta(\infty)$, the cone density at infinity by squeezing, and $\lvert S^n\rvert\le\lvert\Sigma\rvert$ ($\ge 4\pi$ in $S^3$). Assumed (`StationaryConeData`): the first-variation inequality, density one at $p\in\Sigma$, and the cone-mass sandwich. Varifolds, Michael–Simon, Allard regularity and Almgren–Pitts are **not** formalized |
| Calibrated cones, Lawlor–Simons radial stability | `GMT/CalibratedCones` | **Proved:** for a cross product, the associative form $\varphi_3(u,v,w)=\langle u\times v,w\rangle$ has comass $\le1$ with equality iff $w=\pm u\times v$ (Harvey–Lawson); truncated Hardy $\int_a^1r^nf'^2\ge\frac{(n-1)^2}{4}\int_a^1r^{n-2}f^2$, so $\mu\ge-(n-1)^2/4$ gives radial stability; Simons' bound $\mu\le-n$ contradicts stability iff $n\le5$ (cones in $\mathbb R^{n+2}$, $n+2\le7$); $Q\ge0\Rightarrow$ Morse index $0$. `calibrated_cone_sandwich` (`SpectralSandwich`): $H=0$, $Q_{C(\Sigma)}\ge0$ and $\sigma_1(C(\Sigma))=1$ via `FraserSchoenCone` give $\lambda_1=n$. **Assumed:** sharpness of the Hardy constant, Simons' bound, $\sigma_1=1$. Currents and the calibration argument are **not** formalized |
| Special Lagrangian cones, McLean, SYZ fibers | `GMT/SpecialLagrangianSYZ` | **Proved:** $\mathrm{Re}(e^{-i\theta}\Omega)\le1$ on planes, $=1$ on SL planes ($\omega\vert_P=0$, $\mathrm{Im}=0$), so mass-minimal via Stokes and Morse index $0$; $\dim\ker L\ge b_1+d$ from McLean deformations $\oplus$ Killing fields ($b_1(T^m)=m$); in the product Fourier model of the fiber $T^m$, invariant modes reduce to the base and nonzero modes have eigenvalue $\ge m$, $=m$ at unit modes. `special_lagrangian_syz_sandwich` gives $\lambda_1=m$. **Assumed:** $\lvert\Omega(P)\rvert=1$ on Lagrangian planes, McLean's isomorphism, the fiber splitting, the base gap |
| Audit of Zeng, arXiv:2508.06123 (claimed proof of Yau) | `Inequalities/ZengAudit` | Fully proved: the paper's §8.2 step ("$R[u_\beta]\to n$ and $u_\beta\to x_i$, hence $\lambda_1=n$") is false as an inference (`not_zengInference`); what it yields is only $\lambda_1\le n$ (`rayleigh_limit_upper`). Applied to the totally geodesic equator $S^n\subset S^{n+1}$ with a degree-2 harmonic, the same steps would give $\lambda_1=2(n+1)$, but $\lambda_1=n$ (`zeng_argument_overclaims_on_equator`). The conjecture stays open |
| Sheaf pillar 1: microlocal derived eigensheaf | `Inequalities/MicrolocalSheafSpectrum` | Linear-algebra model: two-term complex $[\mathcal I^0\xrightarrow{\Delta+\lambda}\mathcal I^1]$ with $H^0=E_\lambda$ by definition; an isomorphism of complexes preserves $H^0$ and its dimension (`finrank_h0_of_iso`). **Proved:** the principal symbol $\sigma_2(\Delta+\lambda)(\xi)=-\lvert\xi\rvert^2$ vanishes only on the zero section for every $\lambda$ (`char_eq_zero_section`); a Sato-type exact pair $E_\lambda\hookrightarrow\mathcal B_+\oplus\mathcal B_-\to\mathcal C_\Sigma$ gives $\dim(\mathcal B_+\oplus\mathcal B_-)=\dim E_\lambda+\operatorname{rank}(\text{jump})$; $Lf=\lvert A\rvert^2f$ when $\Delta f=-nf$. Sheaves, injective resolutions and hyperfunctions are **not** formalized |
| Sheaf pillar 2: perverse nodal stratification | `Inequalities/PerverseNodalSheaf` | **Proved:** $U_+,U_-,\Gamma_{\rm reg},\Gamma_{\rm sing}$ partition $\Sigma$ (`strata_cover`, `strata_disjoint`). $\dim IH^0=2$ for a first eigenfunction from Courant ($\le2$, assumed) and a sign change. `lambda1_ge_n_of_two_piece_equators` is **conditional**: the oscillation principle "$\lambda_1<n$ forces an equatorial cut into $\ge3$ pieces" is a hypothesis, not a known theorem. Perverse sheaves and $j_{!*}$ are modelled only by $\dim IH^0$ |
| Sheaf pillar 3: Čech hemisphere cover | `Inequalities/CechHemisphereSheaf` | **Proved:** the $2(n+2)$ open hemispheres cover $S^{n+1}$; every intersection of them is convex (geometric input to Leray acyclicity); antipodal pairs are disjoint; for an exact $0\to A\to B\to C\xrightarrow{d_2}D$, $\dim B=\dim A+\dim\ker d_2$; if $\Sigma$ lies in no hyperplane, $\iota^*:\mathbb R^{n+2}\to C(\Sigma)$ is injective ($\check H^0(\mathfrak U,\mathcal J_\Sigma)=0$) with rank $n+2$, and $\dim E_n=n+2$ once acyclicity bounds $\dim E_n\le n+2$ (hypothesis). The step "$d_2=0\Rightarrow\lambda_1\ge n$" is a hypothesis |
| Sheaf pillar 4: Verdier boundary duality | `ChoiWang/VerdierBoundaryDuality` | **Proved:** for an exact $0\to H^0_c(\Omega)\to H^0(\bar\Omega)\to H^0(\Sigma)\xrightarrow{\delta}H^1_c(\Omega)$, the dimension identity; the flux pairing $\int_\Sigma u\,\partial_\nu v$ with left kernel the constants induces an injective map $V/\mathrm{const}\to W^*$; Reilly in the form $(\lambda-n)W=\text{defect}+\text{flux}$ with zero Hessian defect and nonnegative flux gives $\lambda\ge n$. The kernel-equals-constants property and the Reilly form are hypotheses |
| Cheeger–Buser / Faber–Krahn | `Inequalities/CheegerBuserFaberKrahn` | `cheeger_buser_window`: Cheeger + Buser (hypotheses) and $\lambda_1=n$ give $n/(C_1\sqrt\kappa+2C_2\sqrt n)\le h\le 2\sqrt n$; `faber_krahn_nodal_half_sphere`: spherical Faber–Krahn (hypothesis) and $\lambda_1\le n$ give $\min(\lvert U_+\rvert,\lvert U_-\rvert)\ge\lvert S^n\rvert/2$; equality case gives exactly $\lvert S^n\rvert/2$ (`cheeger_buser_faber_krahn_sandwich`) |
| Diameter and Betti bounds | `Inequalities/DiameterBettiSpectral` | `cheng_diameter_rigidity`: Cheng $\lambda_1\le n(\pi/D)^2$, Lichnerowicz $\lambda_1\ge n$ and Cheng's $D\ge\pi$ (hypotheses) give $D_{\rm int}=\pi$, $\lambda_1=n$, with Frankel/Topping diameter bounds. `bochner_betti_threshold`: Bochner identity and Gauss bound $\mathrm{Ric}\ge(n-1-s)g$ give $b_1\ge1\Rightarrow\sup\lvert A\rvert^2\ge n-1$. Note $\lambda_1\le n$ alone does not force $D\ge\pi$ |
| Bakry–Émery $\Gamma_2$, Lichnerowicz–Obata (37 theorems) | `Inequalities/BakryEmeryGamma2` | **Proved:** operator-level carré du champ $\Gamma$ and $\Gamma_2$ for any $L$ (symmetry); the drift $L_f=L-\Gamma(f,\cdot)$ leaves $\Gamma$ unchanged and $\Gamma_2^{L_f}(u)=\Gamma_2(u)-\tfrac12\Gamma(f,\Gamma(u))+\Gamma(u,\Gamma(f,u))$; Bochner–Bakry–Émery $\Gamma_{2,f}(u)=\lvert\operatorname{Hess}u\rvert^2+(\operatorname{Ric}+\operatorname{Hess}f)(\nabla u,\nabla u)$; Gauss–Ricci $\operatorname{Ric}(X,X)=(n-1)\lvert X\rvert^2-\lvert AX\rvert^2\ge(n-1-\lvert A\rvert^2)\lvert X\rvert^2$, hence $CD(n-1-\kappa,n)$, and weighted $CD(\rho,N)$ for $N>n$; integrated Lichnerowicz $\lambda\ge N\rho/(N-1)$, so $\lambda_1\ge n(n-1-\kappa)/(n-1)$ when $\lvert A\rvert^2\le\kappa$ (beats $n/2$ iff $\kappa<(n-1)/2$); Obata identity $\int\lvert\operatorname{Hess}u+\tfrac{\lambda}{n}ug\rvert^2-\int\lvert A\nabla u\rvert^2=\tfrac{n-1}{n}\lambda(\lambda-n)\int u^2$, so $\lambda=n$ iff the two defects balance, and saturation iff $\operatorname{Hess}u+ug=0$ and $A\nabla u=0$; $\operatorname{Hess}x_a+x_ag=\nu_aA$; for $f=-\log(1+\epsilon x_a)$, $\operatorname{Hess}f=\tfrac{\epsilon}{w}(x_ag-\nu_aA)+\tfrac{\epsilon^2}{w^2}dx_a\otimes dx_a$. **Assumed:** pointwise Bochner and product rules, integration by parts, the chain rule for $-\log w$. This does **not** prove $\lambda_1\ge n$: $\lambda_1=n$ does not force saturation (Clifford torus) |
| Gauss map energy, Willmore, Li–Yau conformal volume (22 theorems) | `Inequalities/GaussMapWillmore` | **Proved:** $\sum_a\nu_a^2=1$ and $\sum_a\lvert\nabla\nu_a\rvert^2=\lvert A\rvert^2$ pointwise from Weingarten (`gauss_map_energy_jet`); with balanced normal coordinates ($\int\nu_a=0$) the summed Rayleigh inequalities give $\lambda_1\lvert\Sigma\rvert\le\int\lvert A\rvert^2$ (`lambda1_le_total_curvature`), hence $\lambda_1\le n$ under $\lvert A\rvert^2\le n$; Clifford $S^k\times S^{n-k}$ is minimal with $\lvert A\rvert^2=n=(g-1)n$, $g=2$ (`clifford_curvature`); totally geodesic $\Sigma$ has unbalanced $\nu$. Willmore $W=\int(1+H^2)=\lvert\Sigma\rvert$ for $H=0$, $W\ge\lvert\Sigma\rvert$ in general. In $S^3$: $K=1-\lvert A\rvert^2/2$ from the Gauss equation, and with Gauss–Bonnet $\int\lvert A\rvert^2=2\lvert\Sigma\rvert+8\pi(g-1)$; with Choi–Wang and Yang–Yau the defect $\delta=2-\lambda_1\in[0,1]$ satisfies $\lvert\Sigma\rvert\le8\pi(g+1)/(2-\delta)$, and an Urbano-type constraint gives index $\ge6$ when $\delta>0$. **Assumed:** the Rayleigh inequalities, Gauss–Bonnet, Li–Yau $\lambda_1\lvert\Sigma\rvert^{2/n}\le nV_c^{2/n}$, El Soufi–Ilias $V_c=\lvert\Sigma\rvert$, area rigidity, Urbano. **Correction:** Li–Yau is an upper bound (it gives $\lambda_1\le n$); it cannot give $\lambda_1\ge n$ from $\lvert\Sigma\rvert/V_c\le1$ (`not_liYau_lower_bound`). `gauss_map_sandwich` and `liYau_sandwich` in `SpectralSandwich` still need a lower-bound hypothesis |
| Twistor lifts, Ruh–Vilms, Bryant area in $S^4$ (19 theorems) | `Submanifold/TwistorHarmonicMaps` | **Proved:** $pI+qJ+rK$ with $p^2+q^2+r^2=1$ is an orthogonal complex structure (twistor fibre $\mathbb{CP}^1$); Eells–Salamon: the Hopf differential is $Q=\varphi_3^2+\varphi_4^2=V_+V_-$, so $\Sigma\subset S^4$ is superminimal iff $J_+$ or $J_-$ is horizontal; Ruh–Vilms $\tau(\gamma)=\nabla^\perp H$ by Codazzi; $K=1-\lvert A\rvert^2/2$, $\lvert K^\perp\rvert\le\lvert A\rvert^2/2$, $K\pm K^\perp=1$ when $V_\mp=0$; Bryant $\lvert\Sigma\rvert=4\pi d\ge4\pi$; Veronese $K=\tfrac13$, $\lvert A\rvert^2=\tfrac43$, $\lvert\Sigma\rvert=12\pi$, $d=3$. `twistor_superminimal_sandwich`: with a Gauss map energy bound, $\lambda_1=2$ forces $\chi\le0$. **Assumed:** Gauss–Bonnet, normal Euler number, $2d=\chi+\chi^\perp$. **Corrections:** $K+K^\perp\ne1-\lvert A\rvert^2/2$ in general; area is $4\pi d$, not $4\pi(d+g-1)$; $\lvert\Sigma\rvert=4\pi$ is the totally geodesic $S^2$, not Veronese |
| Four-pillar sandwich | `Inequalities/SpectralSandwich` | `four_pillar_sheaf_sandwich`: Choi–Wang and $\lambda_1\le n$ plus **any one** of the pillar lower bounds (2), (3), (4) give $\lambda_1=n$, together with ellipticity from (1). Each lower-bound input is a hypothesis, so this does **not** prove Yau's conjecture |
| Levels 1–10, heuristic lemmas | `YauFirstEigenvalue.lean` | Scalar lemmas from the AIDE² and heuristic-prover runs |

Everything builds with no `sorry`, `admit` or `axiom`.

**Numerical cross-checks** (`numerics/test_functions.py`, 40k Monte Carlo samples, results in
`benchmarks/yau_test_functions.jsonl`). On Clifford $S^k\times S^{n-k}$ ($n\le5$) and Cartan's $g=3$
hypersurfaces ($n=3,6$): $\lvert A\rvert^2=(g-1)n$, $H\approx10^{-10}$. Rayleigh quotients are $n$ for the coordinates and
$(g-1)n$ for the normal components. $L\nu_a=n\nu_a$ holds to a relative residual $\le 2\cdot10^{-4}$. The Ritz
Morse-index lower bound on $\mathrm{span}\{1,x_a,\nu_a,x_ax_b\}$ is exactly $n+3$ on every Clifford case,
with $(k+1)(n-k+1)$ Killing nullity, and exactly $20$ on Cartan $m=1$. Both match the exact index from the spectrum.

**Steklov spectra** (`numerics/steklov_spectrum.py`, results in `benchmarks/steklov_checks.jsonl`).
Each mode of the DtN map is computed in two ways, by ODE shooting and by finite differences, which
agree to $<3\cdot10^{-5}$. Control: the hemisphere of $S^2$ has $\sigma_k=k$. The equatorial
hemisphere of $S^{n+1}$ has $\sigma_1 = 4/\pi\approx1.273$ ($n=2$), $3/2$ ($n=3$) and $1.698$ ($n=4$),
so $\sigma_1 = 1$ holds only for $n=1$. Both Clifford solid tori in $S^3$ have $\sigma_1\approx0.627$,
even though $\lambda_1(\Sigma)=2=n$.

**Fraser–Schoen cone and critical catenoid** (`numerics/fraser_schoen_cone.py`, results in
`benchmarks/fraser_schoen_checks.jsonl`). The cone spectrum $\sigma=(-(n-1)+\sqrt{(n-1)^2+4\lambda})/2$
of the Lawson meshes has $\sigma_1\in[1.0004,1.0061]$, and Clifford cones have $\sigma_1=1$ exactly.
Critical catenoid: $t_0=1.19968$ solves $\coth t_0=t_0$, $\sigma_1=1$ with multiplicity 3, and a
per-Fourier-mode P1 discretization of $Q_{FB}$ gives free-boundary index $4$ and nullity $2$
(rotations about horizontal axes). Translation support functions fail the Robin condition
$\partial_\eta\varphi=\varphi$ (residual $0.47$ for $e_3$), so they are not in the kernel.
Sub-goal tasks for AIDE² are in `benchmarks/fraser_schoen.json`.

**Hyperkähler reduction in $S^7$** (`numerics/hyperkahler_spectrum.py`, results in
`benchmarks/hyperkahler_checks.jsonl`). Galerkin on polynomials of degree $\le3$ restricted to two
$Sp(1)$-invariant minimal hypersurfaces ($n=6$), with the $Sp(1)$ Casimir diagonalized in each
eigenspace. $S^3(1/\sqrt2)\times S^3(1/\sqrt2)$ (exact quadrature): $\lambda_1=6.000000$, multiplicity 8,
all spin $\frac12$; the first invariant (spin 0) mode is at $\lambda=12$. FKM $g=4$, $(m_1,m_2)=(2,1)$ at
the minimal level $F=-1/3$ (coarea Monte Carlo): $\lambda_1\approx5.985$, multiplicity 8, spin $\frac12$;
first invariant mode $\approx11.9$. The non-minimal level $F=+1/3$ gives $\lambda_1\approx5.04$. Structure
angles vanish to $10^{-31}$ on both invariant surfaces; a congruent but non-invariant copy has mean
$\sum\theta_i^2\approx0.33$ and maximum $\le1$, as the Bessel bound requires. Sub-goal tasks for AIDE²
are in `benchmarks/yau_hyperkahler.json`.

| Kähler–Einstein & Futaki spectral bounds | `Inequalities/KahlerEinsteinFutaki` | Fano Matsushima bound $4(m+1)$, Futaki obstruction vanishing, and Sasaki–Einstein Reeb splitting (zero `sorry`/`axiom`) |

### Brakke flow (weak MCF) and $\lambda_1$

[`GMT/BrakkeFlow.lean`](YauFirstEigenvalue/GMT/BrakkeFlow.lean) gives a scalar skeleton of the Brakke-flow route, with zero `sorry` and no global `axiom`. It covers the time-integrated Brakke inequality and mass monotonicity, and shows that stationary varifolds are static Brakke flows. It also includes Huisken Gaussian-density bounds, a White-regularity interface (low entropy ⇒ curvature bounds) and spectral-gap stability lemmas. The deep GMT inputs are structure fields. The step $\lambda_1(M_\infty)\ge n$ is still an **open hypothesis** (`SpectralTracking.lower_semicontinuous_at_limit`). Nothing here proves Yau's conjecture.

[`numerics/brakke_flow_spectrum.py`](numerics/brakke_flow_spectrum.py) is a sparse semi-implicit cotan MCF solver on $S^3$. It runs a perturbed Clifford torus and a bumpy great sphere back to the minimal surface, and $\lambda_1$ goes from 1.74→1.998 (torus) and from 1.82→2.000 (sphere). Mass decreases monotonically to $2\pi^2$ and $4\pi$. The run takes about 2 minutes on an M1. Figures: [λ₁ trajectory](visualizations/brakke_lambda1_trajectory.png) and [Huisken density vs spectrum](visualizations/huisken_monotonicity_vs_spectrum.png).

![Brakke λ1 trajectory](visualizations/brakke_lambda1_trajectory.png)

#### General $S^{n+1}$ vs. $S^3$ stratification

[`GMT/BrakkeFlowGeneral.lean`](YauFirstEigenvalue/GMT/BrakkeFlowGeneral.lean) has zero `sorry` and no global `axiom`, and it is imported by `YauFirstEigenvalue.lean`.

| Regime | Lean content | Status |
|---|---|---|
| all $n\ge 2$ | `BrakkeFlowN n`: Brakke inequality on every window $[s,t]$. Mass is antitone, and the space-time $\int\lvert H\rvert^2$ is bounded by the mass drop. | proved from the interface |
| $2\le n\le 6$ | `regime n = .smooth`. `singular_empty_low_dim` shows $\dim_H\Sigma\le n-7<0$, so $\Sigma=\emptyset$, and the White curvature bounds are re-exported. | proved; the dimension bound is a structure field |
| $n\ge 7$ | `SingularSet`: $\dim_H\Sigma\le n-7\le n-2$, so $\Sigma$ has zero capacity. `rayleigh_invariant`: $R_V(u)=\int\lvert\nabla^V u\rvert^2/\int u^2$ does not change when $\Sigma$ is excised. | proved; capacity is a structure field |
| $n=2$ ($S^3$) | `MultOneS3Limit` (Ilmanen / Bamler–Kleiner multiplicity one, plus the `no_concentration` interface). `liminf_ge_choiWang` gives $\liminf\lambda_1\ge1$. `liminf_ge_two` gives $\liminf\lambda_1\ge2$ **only under the hypothesis $\lambda_1(M_\infty)\ge2$**, which is Yau's conjecture for the limit and is **open** in general. | conditional |

The solver [`numerics/brakke_s3_flow.py`](numerics/brakke_s3_flow.py) runs an Allen–Cahn phase-field Brakke flow on stereographic $\mathbb R^3$ with the conformal weight $\lambda=2/(1+|y|^2)$. It uses sparse semi-implicit CG and runs on the CPU, taking about 22 min at $96^3$ on an M1. The $\{u=0\}$ level set is extracted by marching tetrahedra and pulled back to $S^3$, and $\lambda_1$ is computed on it with a cotan Laplacian.

Results at $96^3$, $\varepsilon=0.12$, $t\in[0,0.6]$:

| Case | Start $\lambda_1$ | End $\lambda_1$ |
|---|---|---|
| Symmetric Clifford perturbation (symmetry class enforced) | 1.918 | 1.961 |
| Asymmetric Clifford perturbation | 1.944 | 1.948 |
| Genus-2 Lawson-type level set ($\xi_{2,1}$ proxy) | 1.776 | 1.973 |

The asymmetric case peaks at 1.958 around $t=0.3$ and then turns down. That is consistent with the Clifford torus having Morse index 5.

For the symmetric Clifford case, the mesh area relaxes toward $2\pi^2\approx 19.74$ (19.815 → 19.766). Its diffuse energy goes up at first (18.91 → 19.25 by $t\approx0.1$) and then falls only slightly. That rise is an artifact of the symmetry projection and the initial phase profile. In the other two cases the diffuse energy decreases monotonically.

The genus-2 level set is a proxy, not Lawson's $\xi_{2,1}$ itself, and the flow is not constrained to stay near it.

A dumbbell neckpinch shows the failure mode that `no_concentration` excludes. Before the pinch, the global $\lambda_1$ sits at about 0.5–0.57, near the dumbbell's Cheeger value, and it drops to 0 when the surface splits into two components.

![S³ spectral convergence](visualizations/brakke_s3_spectral_convergence.png)
![Neckpinch and capacity](visualizations/brakke_singularity_rayleigh.png)

## Visual tour

All figures are generated from the data checked into `benchmarks/` by
[`numerics/make_figures.py`](numerics/make_figures.py) (`python3 numerics/make_figures.py`).

**What λ₁ = n looks like.** On the Clifford torus (the Lawson surface $\xi_{1,1}$), each ambient
coordinate of $\mathbb{R}^4$ restricts to an eigenfunction with eigenvalue exactly $n = 2$.

<p align="center"><img src="docs/figures/clifford_torus.png" alt="Clifford torus colored by first eigenfunctions" width="820"></p>

**Numerical evidence on minimal surfaces in $\mathbb{S}^3$.** Discrete Laplacians on meshes of the
Lawson surfaces $\xi_{m,k}$ (genus $mk$) and the Karcher–Pinkall–Sterling genus-6 surface. As the
mesh is refined, $\lambda_1$ settles within about 0.15% of $n = 2$.

<p align="center"><img src="docs/figures/lawson_lambda1.png" alt="Discrete λ₁ of Lawson surfaces vs genus" width="760"></p>

**Low spectrum.** No eigenvalue lands in the gap $(0, 2)$; the eigenvalue 2 has multiplicity 4,
carried by the coordinate functions of $\mathbb{R}^4$.

<p align="center"><img src="docs/figures/lawson_spectrum.png" alt="Low Laplace spectra of Lawson surfaces" width="760"></p>

**Clifford hypersurfaces (proved in Lean).** On $S^k(\sqrt{k/n})\times S^{n-k}(\sqrt{(n-k)/n})$ the
spectrum is $\mu_{j,\ell} = \tfrac{n}{k}\,j(j+k-1) + \tfrac{n}{n-k}\,\ell(\ell+n-k-1)$; the minimum
over $(j,\ell)\ne(0,0)$ is exactly $n$, attained at the degree-one modes (orange boxes).

<p align="center"><img src="docs/figures/clifford_spectrum.png" alt="Clifford spectrum and λ₁ = n" width="900"></p>

**Convergence under refinement.** All 52 meshes together: the error $\lvert\lambda_1 - 2\rvert$ shrinks roughly like
$1/V$ in the number of vertices $V$.

<p align="center"><img src="docs/figures/convergence.png" alt="Discrete λ₁ convergence under mesh refinement" width="900"></p>

**Independent checks.** Heat traces against the Weyl term, $\lambda_1$ read off from heat-flow decay,
and the focal geometry of $\xi_{m,1}$: each complementary side keeps half-width $\pi/4$ while the
focal radius shrinks.

<p align="center"><img src="docs/figures/heat_and_focal.png" alt="Heat trace, heat-flow λ₁, and focal width" width="960"></p>

**Quaternionic symmetry in $S^7$.** Splitting the low spectrum by $Sp(1)$ spin shows that the
$\lambda_1=6$ eigenspace consists only of the coordinates (spin $\frac12$). The invariant sector, where
`counterexample_in_invariant_sector` puts any counterexample, starts at $\lambda=12$.

<p align="center"><img src="docs/figures/hyperkahler_spectrum.png" alt="Sp(1)-isotypic spectrum in S^7" width="860"></p>

Through the quaternionic Hopf map $S^7\to S^4$, the invariant FKM hypersurface has zero structure
angles. A rotated copy does not.

<p align="center"><img src="docs/figures/hyperkahler_hopf_projection.png" alt="Hopf projection colored by structure angles" width="960"></p>

**Four-pillar sheaf framework.** [`numerics/sheaf_four_pillars.py`](numerics/sheaf_four_pillars.py)
(results in `numerics/output/sheaf_four_pillars.json`) on the Clifford torus and coarse Lawson meshes
$\xi_{2,1},\xi_{3,1}$: (1) the symbol energy $\int\lvert\nabla u_k\rvert^2/\int u_k^2$ of the low modes
sits at $2=n$ with multiplicity 4; (2) the first eigenfunction has exactly two nodal domains and no
near-singular nodal vertices; (3) the coordinate restriction has rank $4=n+2$ on $\Sigma$ and on every
one of the 8 hemispheres; (4) the flux pairing $\int_\Sigma x_i\nu_j$ is nondegenerate (rank 4) on the
Clifford torus but has rank 2 on the coarse Lawson meshes, and the trace-free Hessian defect of the
coordinates is far from zero there, so the Verdier coercivity hypothesis is **not** satisfied as stated.

<p align="center"><img src="docs/figures/sheaf_four_pillars.png" alt="Four-pillar sheaf cross-checks" width="960"></p>

> The meshes are numerical evidence, not proof: discrete eigenvalues carry discretization error
> and most Plateau solves are not run to full convergence (`plateau_converged` in the JSONL files).

**Frölicher–Nijenhuis torsion** (`numerics/frolicher_nijenhuis.py`). On Lawson's explicit $\tau_{m,1}$ (only $\tau_{1,1}$, the Clifford torus, is embedded) $\lVert\tfrac12[A,A]\rVert^2$ is exactly $0$ for Clifford and grows with $m$; $[A,H_f]=0$ for the Clifford coordinate eigenfunctions ($\lambda=2$) but not for $\lambda=4$ (value $128$, matching the closed form). Panel (c) only illustrates the hypothetical bound $n-c\hat T$. A mesh estimate on the genus-$m$ Lawson $\xi_{m,1}$ did not converge under refinement and is not shown.

<p align="center"><img src="docs/figures/frolicher_nijenhuis_gap.png" alt="Frölicher–Nijenhuis torsion and conditional gap bound" width="960"></p>


**Kähler–Einstein & Futaki invariant spectral bounds.** Matsushima basic ($q=0$) eigenvalue exclusion above $n=2m+1$ and Futaki invariant vanishing at the Kähler–Einstein locus.
![Kahler-Einstein Futaki spectral bounds](https://github.com)

## Layout

```text
YauFirstEigenvalue/      Lean modules
  ChoiWang/              Choi–Wang lower bound, Reilly–Bochner estimate
  Inequalities/          Coordinate bound, Hersch–Yang–Yau, isoparametric, Tang–Yan, Jacobi index, …
  Submanifold/           Second-fundamental-form tensor algebra, Simons identity, Jacobi operator
  GMT/                   Area monotonicity, calibrated cones, radial stability
  CliffordSpectrum.lean  λ₁ = n for Clifford hypersurfaces
YauFirstEigenvalue.lean  Root file: levels 1–10 and AIDE² heuristic lemmas
src/                     AIDE² two-loop prover (outer planner, inner tactic agent, verifier)
tests/                   Unit tests for the prover harness
benchmarks/              Harness sub-goal tasks and numerical results (JSON/JSONL)
plans/                   Outer-loop search trees and verified proof snapshots
docs/figures/            README figures (regenerate with numerics/make_figures.py)
numerics/                Discrete-mesh λ₁ optimization, Hersch–Yang–Yau sweeps, isoparametric λ₁ = n checks
                         test_functions.py: Jacobi/Rayleigh/index checks on Clifford and Cartan hypersurfaces
```

## Build

Requires [elan](https://github.com/leanprover/elan); the toolchain is pinned in `lean-toolchain`
(Lean v4.36.0, Mathlib v4.36.0).

```bash
lake exe cache get
lake build
```

Harness tests (Python 3.10+):

```bash
python3 -m unittest tests.test_aide2
```

## AIDE² proof search

AIDE² is a two-loop agent for writing Lean proofs:

- **Inner loop** ([`src/inner_agent.py`](src/inner_agent.py)): a bandit over tactic-generation
  strategies. It drafts Lean, compiles it with [`src/verifier.py`](src/verifier.py), and repairs the
  errors until the file checks with no `sorry`. Only the Lean kernel decides what counts as proved.
- **Outer loop** ([`src/run_aide.py`](src/run_aide.py)): an LLM reads the inner agent's traces,
  writes a diagnosis, and proposes a rewritten strategy. A new strategy is accepted only if it
  improves the benchmark meta-score. Every proposal is logged with its diagnosis in
  [`plans/agents/outer_tree.json`](plans/agents/outer_tree.json).

**Logged runs so far** (small scale, reported as is):

| Run | Tasks | Strategy proposals | Accepted | Valid-attempt rate, baseline → proposal |
|---|---|---|---|---|
| Rayleigh / Yau subgoals | 2 | 2 | 1 (Yau task score 70 → 100) | 0.83 → 1.00 (accepted); 2nd proposal failed |
| Isoparametric (`iso_20261212`) | 3 | 1 | 0 | 0.25 → 0.08 |
| Hersch / coordinate bounds | 8 | 1 | 0 | 0.13 → 1.00, rejected: lower meta-score |

[`plans/verified/`](plans/verified) holds 9 verified proof snapshots. A rule-based prover that makes
no LLM calls ([`src/heuristic_prover.py`](src/heuristic_prover.py)) closed 5 more Bochner and
Simons-pinching lemmas in about 8 minutes.

**What the outer loop learned.** The rejected proposals say as much as the accepted one.
Unprompted, the outer model diagnosed that the inner agent was "chaining `debug` onto 120s-timed-out
branches" and over-recommending timeout-prone tactics (`nlinarith`, `field_simp`) on geometry goals.
The agent did not close the hard tasks, such as the Cartan–Münzner identities; those were
formalized by hand. Closing that gap is the next goal for the harness.

## License

No license has been chosen yet; all rights reserved by the author until one is added.
## Kahler Surgery Attack
- Lean: `YauFirstEigenvalue/Kahler/KahlerSurgery.lean` (`kahler_surgery_rigidity`, 0 sorries)
- Numerics & Plot: `numerics/kahler_surgery.py` -> `visualizations/kahler_surgery_summary.png`
## Complex Sobolev Truncation Attack
- Lean: `YauFirstEigenvalue/Sobolev/ComplexSobolevTruncation.lean` (radial/angular level-set identities, intrinsic `n-1` Bochner obstruction, and embedded ambient harmonic truncation `embedded_ambient_truncation_yau`, 0 sorries)
- Numerics & Plot: `numerics/complex_sobolev_truncation.py` -> `visualizations/complex_sobolev_truncation.png`
## Ambient Harmonic Extension Truncation Attack
- Lean: `YauFirstEigenvalue/Sobolev/AmbientHarmonicTruncation.lean` (`ambient_reilly_choi_wang` and `ambient_truncation_closes_yau_gap`, 0 sorries)
- Numerics & Plot: `numerics/ambient_harmonic_truncation.py` -> `visualizations/ambient_harmonic_truncation.png`
## De Giorgi Surgery & Minimal Faber-Krahn
- Lean: `DeGiorgiGenusSurgery.lean`, `MinimalFaberKrahn.lean` (0 sorries)
- Plots: `visualizations/degiorgi_genus_surgery.png`, `visualizations/minimal_faber_krahn.png`
## Ambient Harmonic Extension + De Giorgi Surgery Coupling
- Lean: `YauFirstEigenvalue/Sobolev/AmbientDeGiorgiCoupling.lean` (`coupled_caseA_ambient_extinction`, `coupled_caseB_ambient_surgery`, 0 sorries)
- Numerics & Plot: `numerics/ambient_degiorgi_coupling.py` -> `visualizations/ambient_degiorgi_coupling.png`
## Third-Order so(4) Casimir–Reilly & Quadratic Harmonic (Y2) Barrier
- Lean: `YauFirstEigenvalue/Spectral/SO4CasimirReilly.lean` (`so4_casimir_closes_yau_when_flux_controlled`, 0 sorries)
- Numerics & Plot: `numerics/so4_casimir_barrier.py` -> `visualizations/so4_casimir_y2_barrier.png`
## Explicit Boundary Flux Truncation on {|d_nu U| > k}
- Lean: `YauFirstEigenvalue/Spectral/BoundaryFluxTruncation.lean` (`total_boundary_ii_flux_bound`, `boundary_flux_truncation_closes_yau`, 0 sorries)
- Numerics & Plot: `numerics/boundary_flux_truncation.py` -> `visualizations/boundary_flux_truncation.png`
## Conformal Volume & Mobius Balancing Attack (Li-Yau / Marques-Neves)
- Lean: `YauFirstEigenvalue/Conformal/ConformalVolumeSpectrum.lean` (`li_yau_saturation_eq_dim`, `conformal_mobius_closes_yau`, 0 sorries)
- Numerics & Plot: `numerics/conformal_volume_mobius.py` -> `visualizations/conformal_volume_mobius.png`
## Hersch–Montiel–Ros Center-of-Mass Fixed-Point Proof
- Lean: `YauFirstEigenvalue/Conformal/HerschCenterOfMass.lean` (`hersch_center_of_mass_exists`, `hersch_balanced_rayleigh_bound`, 0 sorries)
- Numerics & Plot: `numerics/hersch_center_of_mass.py` -> `visualizations/hersch_center_of_mass.png`
## Almgren–Pitts / Marques–Neves Min-Max Sweepout Width Attack
- Lean: `YauFirstEigenvalue/MinMax/MinMaxSweepoutSpectrum.lean` (`minmax_sweepout_closes_yau`, 0 sorries)
- Numerics & Plot: `numerics/minmax_sweepout_width.py` -> `visualizations/minmax_sweepout_width.png`
## Heat Kernel / Minakshisundaram–Pleijel (a0, a1, a2) Spectral Bounds
- Lean: `YauFirstEigenvalue/HeatKernel/HeatKernelTraceSpectrum.lean` (`heat_trace_closes_yau`, `surface_a1_gauss_bonnet`, 0 sorries)
- Numerics & Plot: `numerics/heat_kernel_trace.py` -> `visualizations/heat_kernel_trace.png`
## Selberg / Geodesic Length Spectrum Trace Formula (g >= 2)
- Lean: `YauFirstEigenvalue/Selberg/SelbergGeodesicTrace.lean` (`selberg_systole_closes_yau`, 0 sorries)
- Numerics & Plot: `numerics/selberg_geodesic_trace.py` -> `visualizations/selberg_geodesic_trace.png`
## Ricci Flow / Yamabe Conformal Deformation Spectral Monotonicity
- Lean: `YauFirstEigenvalue/RicciFlow/RicciYamabeSpectrum.lean` (`perelman_eigenvalue_nondecreasing`, `ricci_yamabe_flow_closes_yau`, 0 sorries)
- Numerics & Plot: `numerics/ricci_yamabe_flow.py` -> `visualizations/ricci_yamabe_flow.png`
## Cheeger Isoperimetric Constant Spectral Lower Bounds
- Lean: `YauFirstEigenvalue/Isoperimetric/CheegerIsoperimetricSpectrum.lean` (`cheeger_spectral_lower_bound`, `cheeger_buser_closes_yau`, 0 sorries)
- Numerics & Plot: `numerics/cheeger_isoperimetric.py` -> `visualizations/cheeger_isoperimetric.png`
## Complex Monge–Ampère & Kodaira–Nakano Twistor Gauss Map Attack
- Lean: `YauFirstEigenvalue/ComplexGeom/ComplexMongeAmpereSpectrum.lean` (`complex_monge_ampere_closes_yau`, 0 sorries)
- Numerics & Plot: `numerics/complex_monge_ampere.py` -> `visualizations/complex_monge_ampere.png`
## Hodge Theory, Harmonic 1-Form Period Matrices & Jacobian Torelli
- Lean: `YauFirstEigenvalue/Hodge/HodgePeriodJacobian.lean` (`hodge_zero_one_form_equality`, `hodge_torelli_closes_yau`, 0 sorries)
- Numerics & Plot: `numerics/hodge_period_jacobian.py` -> `visualizations/hodge_period_jacobian.png`
## Optimal Transport, Bakry–Émery Ricci & Log-Sobolev Spectral Bounds
- Lean: `YauFirstEigenvalue/OptimalTransport/WassersteinSpectrum.lean` (`log_sobolev_implies_spectral_gap`, `wasserstein_transport_closes_yau`, 0 sorries)
- Numerics & Plot: `numerics/wasserstein_optimal_transport.py` -> `visualizations/wasserstein_optimal_transport.png`
## Arithmetic Tensor Geometry (Quaternion Orders, Hecke–Laplace Tensors & Arakelov Heights)
- Lean: `YauFirstEigenvalue/Arithmetic/ArithmeticTensorSpectrum.lean` (`hecke_tensor_ramanujan_bound`, `arithmetic_tensor_closes_yau`, 0 sorries)
- Numerics & Plot: `numerics/arithmetic_tensor_geometry.py` -> `visualizations/arithmetic_tensor_geometry.png`
## Persistent Homology, Morse Theory & Topological Data Analysis (TDA)
- Lean: `YauFirstEigenvalue/Topology/MorsePersistentHomology.lean` (`courant_total_nodal_domains`, `morse_barcode_closes_yau`, 0 sorries)
- Numerics & Plot: `numerics/morse_persistent_homology.py` -> `visualizations/morse_persistent_homology.png`

## Frobenius Involutive Foliation & Higher-Dimensional Lawson Sweeps

- Lean: `YauFirstEigenvalue/Frobenius/FrobeniusLawsonRigidity.lean` (`frobenius_foliation_closes_yau`, `lawson_product_factor_balance`, `lawson_genus_g_yau_verified`, 0 sorries, 0 axioms)
- Numerics & Plots (in `scripts/attacks/`): `frobenius_yau_attack.py`, `five_yau_attacks.py`, `lawson_higher_dim_sweep.py`, `lawson_lanczos_n6_12_sweep.py`, `lawson_genus_g_fem_sweep.py` -> `visuals/`

## Frontier Spectral Reductions & Reidemeister–Franz Torsion (g = 0..50)

- Lean: `YauFirstEigenvalue/Frontier/ConformalBootstrapSDP.lean`, `BarHijaziSpincDirac.lean`, `FukayaFloerSpectral.lean`, `ComplexAlgebraicTopology.lean`, `TopologicalSpectralAttacks.lean`, `ReidemeisterFranzTorsion.lean` (0 sorries, 0 axioms)
- Numerics & Plots: `visuals/conformal_bootstrap_sdp_4k.png`, `visuals/bar_hijazi_spinc_dirac_4k.png`, `visuals/complex_algebraic_topology_4k.png`, `visuals/fukaya_floer_spectral_4k.png`, `visuals/topological_attacks_4k.png`, `visuals/reidemeister_franz_torsion_g0_9_4k.png`, `visuals/reidemeister_franz_torsion_g10_50_4k.png`

## Reilly formula × SO(n+2) spectrum (conditional)

Lean: `YauFirstEigenvalue/Spectral/ReillySOEquivariant.lean` (no `sorry`, no `axiom`).
- `reilly_so_equivariant_closes_yau_gap`: given the defect identity
  `(n − λ₁)λ₁ = −(∫|Hess û|² + ∫II(∇u,∇u)) + C·w_{k≥2}` and no energy in the k ≥ 2 sectors, λ₁ = n.
- `casimir_k2_barrier_implies_lambda1_eq_n`: same conclusion if `C·w_{k≥2} ≤ ∫|Hess û|² + ∫II(∇u,∇u)`.
- `clifford_consistent`: Clifford data satisfy the hypotheses.

**Scope.** These are algebraic implications. The defect identity, `∫II(∇u,∇u) ≥ 0` and the barrier are
*assumed*, not derived. Panel C below shows that `∫II(∇u,∇u)` is negative for some Clifford coordinate
functions, so the sign hypothesis is a genuine restriction. This does not prove Yau's conjecture.

Numerics: `numerics/reilly_so_equivariant_attack.py` → `benchmarks/reilly_so_equivariant_results.jsonl`,
`results/reilly_so_equivariant_summary.md`. Clifford S^k×S^{n−k} (n = 2..10) are computed exactly, and a
finite-difference check gives λ₁ = 1.99974 on the Clifford torus. Lawson (g = 1..25) and isoparametric rows
are literature values, not computed here. Benchmarks: `benchmarks/reilly_so_equivariant.json`.

![Reilly SO bridge](visuals/reilly_so_equivariant_spectral_bridge_4k.png)
![Clifford torus harmonic extension](visuals/so_n2_casimir_harmonic_extension_3d_4k.png)

## Microlocal defect measures & ambient coupling (conditional)

Lean: `YauFirstEigenvalue/Microlocal/{SemiclassicalDefect,AmbientEgorovJacobi}.lean` (no `sorry`/`axiom`).
- `DefectMeasure`: positivity, mass one and Egorov invariance are *structure fields* (assumed).
  Proved consequences: `defect_monotone`, `defect_bounded`, `defect_bracket_invariant`.
- `microlocal_defect_closes_yau_gap`: `cov = 1 + n/λ` and `cov ≤ 2` ⇒ `n ≤ λ`.
  **Circular:** `covariance_is_two` and `sandwich_hypothesis_iff` show the true covariance is 2, so the
  hypothesis is equivalent to `λ = n`.
- `closed_geodesic_scarring_obstruction`: the scarring statement is an assumed field.

Numerics: `numerics/microlocal_quantum_chaos_attack.py` (Clifford torus only, 50 modes) gives
R_micro = 2 to 4·10⁻¹⁶ for every mode, so it carries no spectral information. Lawson and
isoparametric cases were not computed. This does not prove Yau's conjecture.

![Microlocal covariance](visuals/microlocal_phase_space_scarring_4k.png)

## Spectral zeta determinants & Connes Dirac triple (conditional)

Yau's conjecture remains **open**; nothing in this section proves it.

**Proved in Lean** (`YauFirstEigenvalue/ZetaNoncommutative/`, no `sorry`/`axiom`/`admit`):
- `SpectralZetaDeterminant.lean`: `zetaTrunc_pos`, `zetaTrunc_anti` (truncated ζ is antitone in
  the eigenvalues for s ≥ 0), `zeta_excess_pos` (δ(s) = λ₁^{-s} − n^{-s} > 0 if λ₁ < n, s > 0),
  `logdet_shift_pos` (log(n/λ₁) > 0), `zeta_gt_model_of_gap`. Iteration 2:
  `hasDerivAt_zetaTrunc` (d/ds Σλₖ^{-s} = −Σ log λₖ·λₖ^{-s}), `neg_zetaTrunc_deriv_zero`
  (−ζ_N′(0) = Σ log λₖ for a finite spectrum; no regularisation), `logdetTrunc_mono`.
  Iteration 3: `zetaTrunc_strict_anti` (lowering one eigenvalue strictly raises ζ_N(s), s > 0),
  `zetaExcess_factor` (δ(s) = λ₁^{-s}(1 − (λ₁/n)^s)) and the unconditional
  `zetaExcess_le_logdet_shift` (δ(s) ≤ s·log(n/λ₁)·λ₁^{-s}). Iteration 4: the matching lower
  bound `logdet_shift_le_zetaExcess` (s·log(n/λ₁)·n^{-s} ≤ δ(s)), `zetaExcess_ge_tangent`
  (δ(s) ≥ s·(1 − λ₁/n)·n^{-s}, s ≥ 0), and `logdet_shift_le_of_excess_le`
  (if δ(s) ≤ ε is assumed, then s·log(n/λ₁) ≤ ε·n^s). Iteration 5: `lam1_ge_of_excess_le`
  (conditional on δ(s) ≤ ε, s > 0: λ₁ ≥ n·exp(−ε·n^s/s)). Iteration 6:
  `zetaExcess_le_half_window` (assuming λ₁ ≥ n/2 as a hypothesis, s ≥ 0: δ(s) ≤ (2^s − 1)·n^{-s}). Iteration 7:
  `logdet_shift_window` (assuming n/2 ≤ λ₁ ≤ n: 0 ≤ log(n/λ₁) ≤ log 2). Iteration 8:
  `heatExcess_pos` (t > 0, λ₁ < n ⇒ e^{−tλ₁} − e^{−tn} > 0), `le_of_heatExcess_nonpos`
  (conditional: an assumed heat excess ≤ 0 at one t > 0 gives n ≤ λ₁), and
  `heatExcess_le_half_window` (assuming λ₁ ≥ n/2: excess ≤ e^{−tn/2} − e^{−tn}). Iteration 9:
  unconditional `heatExcess_ge_tangent` / `heatExcess_le_tangent`
  (t(n−λ₁)e^{−tn} ≤ e^{−tλ₁} − e^{−tn} ≤ t(n−λ₁)e^{−tλ₁}) and conditional
  `lam1_ge_of_heatExcess_le` (an assumed excess ≤ ε at t > 0 gives λ₁ ≥ n − ε e^{tn}/t).
  Iteration 10: conditional `lam1_ge_of_logdet_shift_le` (an assumed log(n/λ₁) ≤ ε gives
  λ₁ ≥ n e^{−ε}).
  Iteration 11: unconditional `logdet_shift_le_relative` (log(n/λ₁) ≤ (n−λ₁)/λ₁).
  Iteration 12: unconditional `relative_le_logdet_shift` ((n−λ₁)/n ≤ log(n/λ₁)).
  Iteration 13: conditional `logdet_shift_le_two_relative` (assumed n/2 ≤ λ₁ ≤ n gives
  log(n/λ₁) ≤ 2(n−λ₁)/n).
  Iteration 14: conditional `heatExcess_le_window_linear` (assumed n/2 ≤ λ₁ ≤ n, t ≥ 0 gives
  e^{−tλ₁} − e^{−tn} ≤ t(n−λ₁)e^{−tn/2}).
  Iteration 15: conditional `heatExcess_le_logdet_shift_window` (assumed n/2 ≤ λ₁ ≤ n, t ≥ 0
  gives e^{−tλ₁} − e^{−tn} ≤ t·n·log(n/λ₁)·e^{−tn/2}: heat excess bounded by the log det' shift).
  Iteration 16: conditional `logdet_shift_window_le_heatExcess` (same hypotheses give the
  matching lower bound t·(n/2)·log(n/λ₁)·e^{−tn} ≤ e^{−tλ₁} − e^{−tn}).
  Iteration 17: `heatExcess_anti_lam1` / `heatExcess_strict_anti_lam1` (unconditional: for
  t ≥ 0, λ ≤ μ ⇒ heat excess at μ ≤ heat excess at λ; strict for t > 0, λ < μ).
- `ConnesDiracTriple.lean`: `commutator_energy_sum` (Σₐ‖[D,xₐ]‖² = n), `exists_commutator_ge_avg`,
  `dirac_sq_formula`, `dirac_sq_pinched` (|A|² ≤ n ⇒ D² ≥ n(n−2)/4), `clifford_scalar`.
  Iteration 3: `scalar_nonneg_iff` (R ≥ 0 ⇔ |A|² ≤ n(n−1)), `dirac_sq_nonneg_of_secondForm_le`,
  `isoparametric_scalar` (if |A|² = (g−1)n is assumed, then R = n(n−g), D² ≥ n(n−g)/4).
  Iteration 4: `exists_commutator_le_avg`, `commutator_deficit_eq`
  (n‖u‖² − ‖[D,u]‖² = (n − λ₁)‖u‖² ≥ 0) and `commutator_deficit_zero_iff` (deficit = 0 ⇔ λ₁ = n).
  Iteration 5: `commutator_energy_window` (assuming λ₁ ≥ n/2 as a hypothesis, e.g. Choi–Wang:
  (n/2)‖u‖² ≤ ‖[D,u]‖² ≤ n‖u‖² and deficit ≤ (n/2)‖u‖²).
  Iteration 6: `lam1_window_of_deficit_le` (if the deficit n‖u‖² − ‖[D,u]‖² ≤ η‖u‖² is assumed,
  then n − η ≤ λ₁ ≤ n; η = 0 recovers the conditional gap-closing theorem).
  Iteration 7: `commSq_le_dim` (if |∇ᵀxₐ|² ≥ 0 is assumed, each ‖[D,xₐ]‖² ≤ n).
  Iteration 8: `commutator_rayleigh_quotient` (‖[D,u]‖²/‖u‖² = λ₁) and
  `commutator_quotient_window` (assuming λ₁ ≥ n/2: the quotient lies in [n/2, n]).
  Iteration 9: `commutator_relative_deficit` ((n‖u‖² − ‖[D,u]‖²)/(n‖u‖²) = 1 − λ₁/n) and
  `lam1_window_of_relative_deficit` (an assumed relative deficit ≤ ε gives (1 − ε)n ≤ λ₁ ≤ n).
  Iteration 10: `dirac_sq_pinched_eq` (algebraic: under |A|² ≤ n and n > 0, D² = n(n−2)/4
  forces |A|² = n and zero rough energy).
  Iteration 11: `dirac_sq_pinched_stable` (algebraic: an assumed |A|² ≤ n + ε gives
  D² ≥ n(n−2)/4 − ε/4).
  Iteration 12: `dirac_sq_near_pinched` (algebraic: assumed |A|² ≤ n and
  D² ≤ n(n−2)/4 + η give rough energy ≤ η and n − |A|² ≤ 4η).
  Iteration 13: `commutator_logdet_ratio` (n‖u‖²/‖[D,u]‖² = n/λ₁ from the Rayleigh field).
  Iteration 14: `commutator_logdet_window` (assuming λ₁ ≥ n/2:
  0 ≤ log(n‖u‖²/‖[D,u]‖²) ≤ 2(n−λ₁)/n).
  Iteration 15: `commutator_heat_window` (assuming λ₁ ≥ n/2, q = ‖[D,u]‖²/‖u‖², t ≥ 0:
  0 ≤ e^{−tq} − e^{−tn} ≤ t(n‖u‖²−‖[D,u]‖²)/‖u‖²·e^{−tn/2}).
  Iteration 16: `commutator_heat_logdet_lower` (assuming λ₁ ≥ n/2, n > 0, t ≥ 0:
  t·(n/2)·log(n/q)·e^{−tn} ≤ e^{−tq} − e^{−tn}).
  Iteration 17: `commutator_heat_le_of_comm_lower` / `_lt_` (assuming c‖u‖² ≤ ‖[D,u]‖², a
  hypothesis: heatExcess(q) ≤ heatExcess(c); with c = n the right side is 0).
  Iteration 18: `zetaExcess_anti_lam1` / `zetaExcess_strict_anti_lam1` (unconditional: for
  s ≥ 0, 0 < λ ≤ μ ⇒ zeta excess at μ ≤ zeta excess at λ; strict for s > 0, λ < μ).
  Iteration 18: `commutator_zeta_le_of_comm_lower` / `commutator_zeta_nonpos_of_comm_n`
  (assuming c‖u‖² ≤ ‖[D,u]‖² with c > 0, a hypothesis: zetaExcess(q) ≤ zetaExcess(c); the
  c = n case is the unproved full commutator bound and gives zetaExcess(q) ≤ 0).
  Iteration 19: `zetaExcess_mono_n` / `heatExcess_mono_n` (unconditional: both excesses are
  monotone in the model eigenvalue, 0 < n ≤ m ⇒ excess at n ≤ excess at m, for s, t ≥ 0).
  Iteration 19: `commutator_zeta_nonpos_iff` (assuming λ₁ > 0, s > 0: zetaExcess(q) ≤ 0 iff
  λ₁ = n; an equivalent restatement of the gap, not progress on deciding it).
  Iteration 20: `zetaExcess_cocycle` / `heatExcess_cocycle` (unconditional algebra:
  excess(λ,n) = excess(λ,m) + excess(m,n)). Iteration 20: `commutator_heat_nonpos_iff` (t > 0:
  heatExcess(q) ≤ 0 iff λ₁ = n; heat analogue of the zeta restatement, does not decide the gap).
  Iteration 21: `zetaExcess_antisymm` / `heatExcess_antisymm` (unconditional algebra);
  `logdet_shift_nonpos_iff` and `commutator_logdet_nonpos_iff` (0 < λ₁ ≤ n: log(n/λ₁) ≤ 0 iff
  λ₁ = n; log det' restatement of the gap, does not decide it).
  Iteration 22: `logdet_shift_cocycle` / `logdet_shift_strict_anti` (unconditional algebra:
  log(n/λ) = log(n/m) + log(m/λ); λ < μ ⇒ log(n/μ) < log(n/λ)); `commutator_logdet_cocycle`
  and `commutator_logdet_strict_anti` (commutator analogues; order data, do not decide the gap).
  Iteration 23: `logdet_shift_inj` (log(n/λ) = log(n/μ) ⇔ λ = μ) and
  `logdet_shift_strict_mono_n` (n < n' ⇒ log(n/λ) < log(n'/λ)), unconditional algebra;
  `commutator_logdet_inj` (equal commutator shifts ⇒ equal λ₁; does not decide the gap).
  Iteration 24: `heatExcess_inj_lam1` (t > 0) and `zetaExcess_inj_lam1` (s > 0, λ, μ > 0):
  each excess determines λ₁, unconditional; `commutator_heat_inj` (equal heat excess at the
  commutator Rayleigh quotient ⇒ equal λ₁; identification only, does not decide the gap).
  Iteration 25: `heatExcess_eq_zero_iff` (t > 0) and `zetaExcess_eq_zero_iff` (s > 0, λ, n > 0):
  excess = 0 ⇔ λ₁ = n, unconditional algebra (proving the vanishing for a minimal hypersurface
  *is* the open gap); `commutator_zeta_inj` (equal zeta excess at the commutator quotient ⇒
  equal λ₁). Numerics: both excesses vanish to 1e-16 on the exact Clifford spectra (λ₁ = n).
  Iteration 26: `zetaExcess_nonneg` (0 < λ ≤ n, s ≥ 0; unconditional) and
  `commutator_zeta_window` (**conditional** on the hypothesis n/2 ≤ λ₁: 0 ≤ q^{-s} − n^{-s} ≤
  (2ˢ − 1) n^{-s} for the commutator quotient q). Numerics: exact closed-form check on a
  hypothetical λ grid in [n/2, n], n = 2..10; upper bound attained at λ = n/2.
  Iteration 27: `zetaExcess_lt_half_window` and `commutator_zeta_window_strict`
  (**conditional** on the hypothesis n/2 < λ₁, s > 0: the ceiling (2ˢ − 1) n^{-s} is strict).
  Numerics: exact closed-form check on a hypothetical λ grid in (n/2, n], n = 2..10, min gap
  1.1e-3; equality only at the excluded boundary λ = n/2.
  Iteration 28: `heatExcess_lt_half_window`, `logdet_shift_lt_log_two` and
  `commutator_heat_logdet_strict` (**conditional** on the hypothesis n/2 < λ₁, t > 0: strict
  heat ceiling e^{-tq} − e^{-tn} < e^{-tn/2} − e^{-tn} and log(n/q) < log 2). Numerics: exact
  closed-form check on a hypothetical λ grid in (n/2, n], n = 2..10, t ∈ {0.05,…,2}.
  Iteration 29: `zetaExcess_one` and `commutator_zeta_one_deficit` (proved algebra, λ₁ > 0):
  λ₁⁻¹ − n⁻¹ = (n‖u‖² − ‖[D,u]‖²)/(n‖[D,u]‖²). Restates the gap; does not close it. Numerics:
  closed-form vs float check on a hypothetical λ grid, n = 2..10 (max rel. err 3.7e-16).
  Iteration 30: `zetaExcess_two_factor` and `commutator_zeta_two_factor` (proved algebra,
  λ₁ > 0): λ₁⁻² − n⁻² = (λ₁⁻¹ − n⁻¹)(‖u‖²/‖[D,u]‖² + n⁻¹). Restates the gap; does not close
  it. Numerics: closed-form vs float check, hypothetical λ grid, n = 2..10 (max rel. err 3.8e-16).
  Iteration 31: `zetaExcess_one_gap_sandwich` and `commutator_gap_zeta_one_sandwich`
  (proved algebra, **conditional** on the hypothesis n/2 ≤ λ₁; λ₁ ≤ n is the Takahashi field):
  n²δ(1)/2 ≤ n − ‖[D,u]‖²/‖u‖² ≤ n²δ(1), so δ(1) controls the gap linearly on [n/2, n]. It does
  not close the gap. Numerics: closed-form check, hypothetical λ grid, n = 2..10 (all hold).
  Iteration 32: `logdet_shift_zeta_one_sandwich` (proved, unconditional for λ₁, n > 0:
  λ₁δ(1) ≤ log(n/λ₁) ≤ nδ(1)) and `commutator_logdet_zeta_one_window` (**conditional** on
  n/2 ≤ λ₁): (n/2)δ(1) ≤ log(n‖u‖²/‖[D,u]‖²) ≤ nδ(1), so the log det' shift and δ(1) are
  comparable on [n/2, n]. Does not close the gap. Numerics: hypothetical λ grid, n = 2..10.
  Iteration 33: `zetaExcess_two_one_window` and `commutator_zeta_two_one_window`
  (**conditional** on n/2 ≤ λ₁ ≤ n): (2/n)δ(1) ≤ δ(2) ≤ (3/n)δ(1), so the s = 1 and s = 2
  excesses are comparable on [n/2, n]. Does not close the gap. Numerics: hypothetical λ grid,
  n = 2..10 (all hold).
  Iteration 34: `zetaExcess_two_logdet_window` and `commutator_zeta_two_logdet_window`
  (**conditional** on n/2 ≤ λ₁ ≤ n): (2/n²)log(n/λ₁) ≤ δ(2) ≤ (6/n²)log(n/λ₁), so δ(2) and the
  log det' shift are comparable on [n/2, n]. Does not close the gap. Numerics: hypothetical λ
  grid, n = 2..10 (all hold).
  Iteration 35: `zetaExcess_three_factor` (exact, unconditional for λ₁, n > 0:
  δ(3) = δ(1)(λ₁⁻² + λ₁⁻¹n⁻¹ + n⁻²)), `zetaExcess_three_one_window` and
  `commutator_zeta_three_one_window` (**conditional** on n/2 ≤ λ₁ ≤ n):
  (3/n²)δ(1) ≤ δ(3) ≤ (7/n²)δ(1). Does not close the gap. Numerics: hypothetical λ grid,
  n = 2..10 (all hold).
  Iteration 36: `zetaExcess_three_two_window` and `commutator_zeta_three_two_window`
  (**conditional** on n/2 ≤ λ₁ ≤ n): (3/(2n))δ(2) ≤ δ(3) ≤ (7/(3n))δ(2); upper bound tight at
  λ₁ = n/2, lower approached as λ₁ → n. Does not close the gap. Numerics: hypothetical λ grid,
  n = 2..10 (all hold).
  Iteration 37: `zetaExcess_four_factor` (exact: δ(4) = δ(2)(λ₁⁻² + n⁻²)),
  `zetaExcess_four_two_window` and `commutator_zeta_four_two_window` (**conditional** on
  n/2 ≤ λ₁ ≤ n): (2/n²)δ(2) ≤ δ(4) ≤ (5/n²)δ(2); upper tight at λ₁ = n/2. Does not close the
  gap. Numerics: hypothetical λ grid, n = 2..10 (all hold).
  Iteration 38: `zetaExcess_four_three_window` and `commutator_zeta_four_three_window`
  (**conditional** on n/2 ≤ λ₁ ≤ n): (4/(3n))δ(3) ≤ δ(4) ≤ (15/(7n))δ(3); upper tight at
  λ₁ = n/2. Does not close the gap. Numerics: hypothetical λ grid, n = 2..10 (all hold).
  Iteration 39: `zetaExcess_four_one_window` and `commutator_zeta_four_one_window`
  (**conditional** on n/2 ≤ λ₁ ≤ n): (4/n³)δ(1) ≤ δ(4) ≤ (15/n³)δ(1); upper tight at
  λ₁ = n/2. Does not close the gap. Numerics: hypothetical λ grid, n = 2..10 (all hold).
  Iteration 40: `zetaExcess_five_factor`, `zetaExcess_five_four_window` and
  `commutator_zeta_five_four_window` (**conditional** on n/2 ≤ λ₁ ≤ n):
  (5/(4n))δ(4) ≤ δ(5) ≤ (31/(15n))δ(4); upper tight at λ₁ = n/2. Does not close the gap.
  Numerics: hypothetical λ grid, n = 2..10 (all hold).
  Iteration 41: `zetaExcess_five_one_window` and `commutator_zeta_five_one_window`
  (**conditional** on n/2 ≤ λ₁ ≤ n): (5/n⁴)δ(1) ≤ δ(5) ≤ (31/n⁴)δ(1); upper tight at
  λ₁ = n/2. Does not close the gap. Numerics: hypothetical λ grid, n = 2..10 (all hold).
  Iteration 42: `zetaExcess_five_two_window` and `commutator_zeta_five_two_window`
  (**conditional** on n/2 ≤ λ₁ ≤ n): (5/(2n³))δ(2) ≤ δ(5) ≤ (31/(3n³))δ(2); upper tight at
  λ₁ = n/2. Does not close the gap. Numerics: hypothetical λ grid, n = 2..10 (all hold).
  Iteration 43: `zetaExcess_five_three_window` and `commutator_zeta_five_three_window`
  (**conditional** on n/2 ≤ λ₁ ≤ n): (5/(3n²))δ(3) ≤ δ(5) ≤ (31/(7n²))δ(3); upper tight at
  λ₁ = n/2. Does not close the gap. Numerics: hypothetical λ grid, n = 2..10 (all hold).
  Iteration 44: `zetaExcess_six_factor`, `zetaExcess_six_five_window` and
  `commutator_zeta_six_five_window` (**conditional** on n/2 ≤ λ₁ ≤ n):
  (6/(5n))δ(5) ≤ δ(6) ≤ (63/(31n))δ(5); upper tight at λ₁ = n/2. Does not close the gap.
  Numerics: hypothetical λ grid, n = 2..10 (all hold).
  Iteration 45: `zetaExcess_six_one_window` and `commutator_zeta_six_one_window`
  (**conditional** on n/2 ≤ λ₁ ≤ n): (6/n⁵)δ(1) ≤ δ(6) ≤ (63/n⁵)δ(1); upper tight at
  λ₁ = n/2. Does not close the gap. Numerics: hypothetical λ grid, n = 2..10 (all hold).
  Iteration 46: `zetaExcess_six_two_window` and `commutator_zeta_six_two_window`
  (**conditional** on n/2 ≤ λ₁ ≤ n): (3/n⁴)δ(2) ≤ δ(6) ≤ (21/n⁴)δ(2); upper tight at
  λ₁ = n/2. Does not close the gap. Numerics: hypothetical λ grid, n = 2..10 (all hold).
  Iteration 47: `zetaExcess_six_three_window` and `commutator_zeta_six_three_window`
  (**conditional** on n/2 ≤ λ₁ ≤ n): (2/n³)δ(3) ≤ δ(6) ≤ (9/n³)δ(3), via δ(6) = δ(3)(λ₁⁻³+n⁻³);
  upper tight at λ₁ = n/2. Does not close the gap. Numerics: hypothetical λ grid, n = 2..10.
  Iteration 48: `zetaExcess_six_four_window` and `commutator_zeta_six_four_window`
  (**conditional** on n/2 ≤ λ₁ ≤ n): (3/(2n²))δ(4) ≤ δ(6) ≤ (21/(5n²))δ(4), via
  δ(6)/δ(4) = (a⁴+a²b²+b⁴)/(a²+b²), a = λ₁⁻¹, b = n⁻¹. Does not close the gap.
  Numerics: hypothetical λ grid, n = 2..10.
  Iteration 49: `zetaExcess_seven_factor` (exact) and `zetaExcess_seven_six_window` /
  `commutator_zeta_seven_six_window` (**conditional** on n/2 ≤ λ₁ ≤ n):
  (7/(6n))δ(6) ≤ δ(7) ≤ (127/(63n))δ(6); upper tight at λ₁ = n/2. Does not close the gap.
  Numerics: hypothetical λ grid, n = 2..10.
  Iteration 50: `zetaExcess_eight_factor` (exact) and `zetaExcess_eight_seven_window` /
  `commutator_zeta_eight_seven_window` (**conditional** on n/2 ≤ λ₁ ≤ n):
  (8/(7n))δ(7) ≤ δ(8) ≤ (255/(127n))δ(7); upper tight at λ₁ = n/2. Does not close the gap.
  Numerics: hypothetical λ grid, n = 2..10.
  Iteration 51: `zetaExcess_nine_factor` (exact) and `zetaExcess_nine_eight_window` /
  `commutator_zeta_nine_eight_window` (**conditional** on n/2 ≤ λ₁ ≤ n):
  (9/(8n))δ(8) ≤ δ(9) ≤ (511/(255n))δ(8); upper tight at λ₁ = n/2. Does not close the gap.
  Numerics: hypothetical λ grid, n = 2..10.
  Iteration 52: `zetaExcess_ten_factor` (exact) and `zetaExcess_ten_nine_window` /
  `commutator_zeta_ten_nine_window` (**conditional** on n/2 ≤ λ₁ ≤ n):
  (10/(9n))δ(9) ≤ δ(10) ≤ (1023/(511n))δ(9); upper tight at λ₁ = n/2. Does not close the gap.
  Numerics: hypothetical λ grid, n = 2..10.
  Iteration 53: `zetaExcess_eleven_factor` (exact) and `zetaExcess_eleven_ten_window` /
  `commutator_zeta_eleven_ten_window` (**conditional** on n/2 ≤ λ₁ ≤ n):
  (11/(10n))δ(10) ≤ δ(11) ≤ (2047/(1023n))δ(10); upper tight at λ₁ = n/2. Does not close the gap.
  Numerics: hypothetical λ grid, n = 2..10.
  Iteration 54: `zetaExcess_succ_lower_window` / `commutator_zeta_succ_lower_window` (proved
  for every k ≥ 1, needing only λ₁, n > 0, via Bernoulli): ((k+1)/(kn))δ(k) ≤ δ(k+1). Covers the
  lower halves of iterations 40–53. Does not close the gap. Numerics: k = 1..30, λ/n ∈ [0.2, 3].
  Iteration 485: `zetaExcess_succ_recursion` (exact, λ₁, n > 0): δ(k+1) = λ₁⁻¹δ(k) + n⁻ᵏδ(1);
  `zetaExcess_succ_upper_window` (proved, all k, on [n/2, n]):
  δ(k+1) ≤ (2/n)δ(k) + n⁻ᵏδ(1). Elementary algebra; does not close the gap.
  Iteration 486: `zetaExcess_geom_factor` (exact, λ₁, n > 0): δ(k) = δ(1)·Σ_{j<k} λ₁⁻ʲn⁻⁽ᵏ⁻¹⁻ʲ⁾;
  `zetaExcess_geom_window` (proved, all k, on [n/2, n]):
  k n⁻⁽ᵏ⁻¹⁾δ(1) ≤ δ(k) ≤ k(2/n)ᵏ⁻¹δ(1). Elementary algebra; does not close the gap.
  Numerics: sampled check of the window, k = 1..20, n = 2..10 (hypothetical λ₁ grid).
  Iteration 487: `zetaExcess_one_le_inv`, `zetaExcess_abs_geom_bound` /
  `commutator_zeta_geom_window` (proved, all k, on [n/2, n]): 0 ≤ δ(k) ≤ k(2/n)ᵏ⁻¹/n,
  uniform in λ₁. Elementary algebra; does not close the gap. Numerics: k = 0..25, n = 2..10
  (hypothetical λ₁ grid), bound tight at λ₁ = n/2, k = 1.
  Iteration 488: `zetaExcess_tendsto_zero` / `commutator_zeta_tendsto_zero` (proved, n > 2,
  on [n/2, n]): δ(k) → 0 as k → ∞. Elementary; does not close the gap. Numerics: n = 3..10.
  Iteration 489: `zetaExcess_hasSum` / `commutator_zeta_hasSum` (proved, n > 2, λ₁ ≥ n/2
  as hypothesis): ∑ₖ δ(k) = 1/(λ₁-1) - 1/(n-1), > 0 iff λ₁ < n. Elementary; does not close
  the gap. Numerics: truncated-sum check, n = 3..10.
  Iteration 490: `zetaExcess_tsum_gap_bounds` / `commutator_zeta_tsum_gap_bounds` (proved,
  n > 2, λ₁ ≥ n/2 as hypothesis): (n-λ₁)/(n-1)² ≤ ∑ₖ δ(k) ≤ 2(n-λ₁)/((n-2)(n-1)), so the
  summed excess is comparable to the gap n - λ₁. Elementary; does not close the gap.
  Iteration 491: `zetaExcess_tsum_eq_zero_iff` / `zetaExcess_tsum_strictAnti` (proved,
  n > 2, λ₁ ≥ n/2): ∑ₖ δ(k) = 0 iff λ₁ = n, and ∑ₖ δ(k) is strictly decreasing in λ₁.
  `commutator_zeta_tsum_zero_closes_gap` assumes ∑ₖ δ(k) = 0 as a hypothesis (the missing
  analytic input) and concludes λ₁ = n. Does not close the gap.
  Iteration 492: `zetaExcess_tsum_inversion` / `commutator_zeta_tsum_inversion` (proved,
  n > 2, λ₁ ≥ n/2): λ₁ = 1 + (n-1)/(1 + (n-1)·∑ₖ δ(k)), i.e. the summed excess determines λ₁.
  Bookkeeping; no bound on ∑ₖ δ(k) is proved, so it does not close the gap.
  Iteration 493: `zetaExcess_tsum_gap_formula` / `commutator_zeta_tsum_gap_formula` (proved,
  n > 2, λ₁ ≥ n/2): n − λ₁ = (n−1)²S/(1 + (n−1)S), S = ∑ₖ δ(k). Exact identity only; bounding
  S (the needed analytic input) remains open, so the conjecture is not proved.
  Iteration 494: `zetaExcess_tsum_le_half_window` / `commutator_zeta_tsum_le_half_window`
  (proved, n > 2, λ₁ ≥ n/2): ∑ₖ δ(k) ≤ n/((n−2)(n−1)), equality at λ₁ = n/2. A priori bound
  only; showing ∑ₖ δ(k) = 0 is the missing analytic input, so the conjecture is not proved.
  Iteration 495: `zetaExcess_tsum_linear_gap` / `commutator_zeta_tsum_linear_gap` (proved,
  n > 2, λ₁ ≥ n/2): n − λ₁ ≤ (n−1)²∑ₖ δ(k), slack (n−λ₁)²/(λ₁−1). Linear gap control only;
  ∑ₖ δ(k) ≤ 0 remains the unproved analytic input, so the conjecture is not proved.
  Iteration 496: `zetaExcess_tsum_quadratic_upper` / `commutator_zeta_tsum_quadratic_upper`
  (proved, n > 2, λ₁ ≥ n/2): (n−1)²∑ₖ δ(k) ≤ (n−λ₁) + 2(n−λ₁)²/(n−2), equality at λ₁ = n/2.
  Two-sided a priori control only; the conjecture is not proved.
  Iteration 497: `zetaExcess_tsum_quadratic_rigidity` / `commutator_zeta_tsum_quadratic_rigidity`
  (proved, conditional): n > 2, λ₁ > n/2 and saturation of the iteration-496 bound (an explicit
  HYPOTHESIS, not known for minimal hypersurfaces) imply λ₁ = n. Numerics: truncated-sum check
  on a hypothetical λ grid. The conjecture is not proved.
  Iteration 498: `zetaExcess_tsum_quadratic_remainder` (proved, n > 2, λ₁ ≥ n/2):
  (n−1)²∑ₖ δ(k) − (n−λ₁) = (n−λ₁)²/(λ₁−1); `zetaExcess_tsum_quadratic_lower` (proved,
  n/2 ≤ λ₁ ≤ n): (n−λ₁) + (n−λ₁)²/(n−1) ≤ (n−1)²∑ₖ δ(k). Second-order bookkeeping only;
  numerics are truncated-sum checks on a hypothetical λ grid. The conjecture is not proved.
  Iteration 499: `zetaExcess_tsum_cubic_remainder` (proved, n > 2, λ₁ ≥ n/2), with g = n−λ₁:
  (n−1)²∑ₖ δ(k) − g − g²/(n−1) = g³/((n−1)(λ₁−1)); `zetaExcess_tsum_cubic_lower` (proved,
  n/2 ≤ λ₁ ≤ n): g + g²/(n−1) + g³/(n−1)² ≤ (n−1)²∑ₖ δ(k). Third-order bookkeeping only;
  numerics are truncated-sum checks on a hypothetical λ grid. The conjecture is not proved.
  Iteration 500: `zetaExcess_tsum_cubic_rigidity` (proved, conditional): for n > 2, λ₁ ≥ n/2,
  the **hypothesis** (n−1)²∑ₖ δ(k) ≤ g + g²/(n−1) + g³/(n−1)² forces λ₁ = n (the deficit is
  −g⁴/((n−1)²(λ₁−1))). Commutator forms `commutator_zeta_tsum_cubic_lower` /
  `_cubic_rigidity` (proved, given `ConnesEigenData`). The saturation hypothesis is not
  verified for any minimal surface; numerics are truncated sums on a hypothetical λ grid.
  Iteration 501: `zetaExcess_tsum_quartic_remainder` (proved, n > 2, λ₁ ≥ n/2):
  (n−1)²∑ₖ δ(k) − g − g²/(n−1) − g³/(n−1)² = g⁴/((n−1)²(λ₁−1)); `zetaExcess_tsum_quartic_lower`
  and `commutator_zeta_tsum_quartic_lower` (proved, n/2 ≤ λ₁ ≤ n): adds g⁴/(n−1)³ to the cubic
  lower bound. Fourth-order bookkeeping only; numerics are truncated sums on a hypothetical λ
  grid. The conjecture is not proved.
  Iteration 502: `zetaExcess_tsum_quintic_remainder` (proved, n > 2, λ₁ ≥ n/2): remainder after
  the g⁴/(n−1)³ term equals g⁵/((n−1)³(λ₁−1)); `zetaExcess_tsum_quintic_lower` and
  `commutator_zeta_tsum_quintic_lower` (proved, n/2 ≤ λ₁ ≤ n) add g⁵/(n−1)⁴. Bookkeeping only;
  numerics are truncated sums on a hypothetical λ grid. The conjecture is not proved.
  Iteration 503: `zetaExcess_tsum_allorder_remainder` (proved, n > 2, λ₁ ≥ n/2, every m):
  (n−1)²Σδ − Σ_{j<m} g^{j+1}/(n−1)^j = (n−1)g^{m+1}/((n−1)^m(λ₁−1)), subsuming the
  order-2..5 remainders; `zetaExcess_tsum_allorder_lower` and
  `commutator_zeta_tsum_allorder_lower` (proved, n/2 ≤ λ₁ ≤ n) give the lower bound at every
  order. Bookkeeping only; numerics (m = 0..12) are truncated sums on a hypothetical λ grid.
  The conjecture is not proved.
  Iteration 504: `zetaExcess_tsum_geometric_hasSum` and `commutator_zeta_geometric_hasSum`
  (proved, n > 2, n/2 ≤ λ₁ ≤ n): the full series Σ_{j≥0} g^{j+1}/(n−1)^j converges to
  (n−1)²Σδ, i.e. the all-order remainder tends to 0. Elementary geometric series; numerics are
  truncated series/sums on a hypothetical λ grid. The conjecture is not proved.
  Iteration 505: `zetaExcess_tsum_allorder_rigidity` and `commutator_zeta_allorder_rigidity`
  (proved, n > 2, n/2 ≤ λ₁ ≤ n): if any order-m truncation Σ_{j<m} g^{j+1}/(n−1)^j reaches
  (n−1)²Σδ, then λ₁ = n. The saturation is an explicit hypothesis, not proved; numerics check
  the closed-form remainder on a hypothetical λ grid. The conjecture is not proved.
  Iteration 506: `zetaExcess_tsum_remainder_geometric_decay` and
  `commutator_zeta_remainder_geometric_decay` (proved, n > 2, n/2 ≤ λ₁ ≤ n): the order-m
  remainder is ≤ (n−1)²Σδ·(n/(2(n−1)))^m. Elementary; numerics are truncated sums on a
  hypothetical λ grid. The conjecture is not proved.
  Iteration 507: `zetaExcess_tsum_remainder_step` and `commutator_zeta_remainder_step`
  (proved, n > 2, λ₁ ≥ n/2): exact recursion R_{m+1} = R_m·(n−λ₁)/(n−1). Elementary;
  numerics are truncated sums on a hypothetical λ grid. The conjecture is not proved.
  Iteration 508: `zetaExcess_tsum_remainder_strict_decrease` and
  `commutator_zeta_remainder_strict_decrease` (proved, n > 2, n/2 ≤ λ₁ < n): R_{m+1} < R_m.
  Elementary; numerics use the closed-form remainder on a hypothetical λ grid. The conjecture
  is not proved.
  Iteration 509: `zetaExcess_tsum_remainder_strictAnti` and
  `commutator_zeta_remainder_strictAnti` (proved, n > 2, n/2 ≤ λ₁ < n): m ↦ R_m is
  `StrictAnti`. Elementary; numerics check all pairs m < m′ ≤ 20 with the closed-form
  remainder on a hypothetical λ grid. The conjecture is not proved.
  Iteration 510: `zetaExcess_tsum_remainder_tendsto_zero` and
  `commutator_zeta_remainder_tendsto_zero` (proved, n > 2, n/2 ≤ λ₁ ≤ n): R_m → 0 as
  m → ∞. Elementary; numerics compare direct partial sums (m = 80) with the closed-form
  tsum on a hypothetical λ grid. The conjecture is not proved.
  Iteration 511: `zetaExcess_tsum_remainder_eq_zero_iff` and
  `commutator_zeta_remainder_eq_zero_iff` (proved, n > 2, n/2 ≤ λ₁ ≤ n): for every m,
  R_m = 0 ↔ λ₁ = n. Elementary; showing R_m = 0 for a real minimal hypersurface is the open
  analytic input. Numerics check the exact rational closed form on a hypothetical λ grid.
  Iteration 512: `zetaExcess_tsum_remainder_uniform_bound` and
  `commutator_zeta_remainder_uniform_bound` (proved, n > 2, n/2 ≤ λ₁ ≤ n):
  R_m ≤ 2(n−1)(n−λ₁)^{m+1}/((n−1)^m(n−2)), equality at λ₁ = n/2. Elementary; it does not
  prove Yau. Numerics check the exact rational closed form on a hypothetical λ grid.
  Iteration 513: `zetaExcess_tsum_remainder_lower_bound` and
  `commutator_zeta_remainder_lower_bound` (proved, n > 2, n/2 ≤ λ₁ ≤ n):
  (n−λ₁)^{m+1}/(n−1)^m ≤ R_m, sandwiching R_m with iteration 512. Elementary; it does not
  prove Yau. Numerics check the exact rational closed form on a hypothetical λ grid.
  Iteration 514: `zetaExcess_tsum_remainder_ratio` and `commutator_zeta_remainder_ratio`
  (proved, n > 2, λ₁ ≥ n/2): (λ₁−1)R_m = (n−1)(n−λ₁)^{m+1}/(n−1)^m, so the iteration-513
  lower bound is off by exactly (n−1)/(λ₁−1). Elementary; it does not prove Yau.
  Iteration 515: `zetaExcess_tsum_remainder_eq_lower_iff` and
  `commutator_zeta_remainder_eq_lower_iff` (proved, n > 2, λ₁ ≥ n/2): R_m equals the lower
  bound (n−λ₁)^{m+1}/(n−1)^m iff λ₁ = n. Elementary; it does not prove Yau.
  Iteration 516: `zetaExcess_tsum_remainder_eq_uniform_iff` and
  `commutator_zeta_remainder_eq_uniform_iff` (proved, n > 2, λ₁ ≥ n/2): R_m equals the
  iteration-512 uniform bound 2(n−1)(n−λ₁)^{m+1}/((n−1)^m(n−2)) iff λ₁ ∈ {n/2, n}.
  Numerics check this only on a hypothetical rational λ grid. Elementary; it does not prove Yau.
  Iteration 517: `zetaExcess_tsum_remainder_antitone` and `commutator_zeta_remainder_antitone`
  (proved, n > 2, n/2 ≤ λ ≤ μ ≤ n): R_m(μ) ≤ R_m(λ). Numerics check a hypothetical rational
  λ grid only. Elementary; it does not prove Yau.
  Iteration 518: `zetaExcess_tsum_remainder_strictAnti_lam` and
  `commutator_zeta_remainder_strictAnti_lam` (proved, n > 2, n/2 ≤ λ < μ ≤ n): R_m(μ) < R_m(λ).
  Numerics check a hypothetical rational λ grid only. Elementary; it does not prove Yau.
  Iteration 519: `zetaExcess_tsum_remainder_inj_lam` and `commutator_zeta_remainder_inj_lam`
  (proved, n > 2, λ, μ ∈ [n/2, n]): R_m(λ) = R_m(μ) ⇒ λ = μ. Numerics check a hypothetical
  rational λ grid only. Elementary; it does not prove Yau.
  Iteration 520: `zetaExcess_tsum_remainder_strictAntiOn` and `zetaExcess_tsum_remainder_lt_iff`
  (proved, n > 2): R_m is `StrictAntiOn [n/2, n]`, and R_m(λ) < R_m(μ) ⇔ μ < λ there. Numerics
  check all pairs of a hypothetical rational λ grid only. Elementary; it does not prove Yau.
  Iteration 521: `zetaExcess_tsum_remainder_le_iff` (proved, n > 2): R_m(λ) ≤ R_m(μ) ⇔ μ ≤ λ on
  [n/2, n]; `commutator_zeta_remainder_lt_iff` transfers the strict version to Connes eigendata.
  Numerics check a hypothetical rational λ grid only. Elementary; it does not prove Yau.
  Iteration 522: `zetaExcess_tsum_remainder_injOn` (proved, n > 2): R_m is `InjOn [n/2, n]`;
  `commutator_zeta_remainder_le_iff` transfers the non-strict order reflection to Connes
  eigendata. Numerics use hypothetical eigendata (C = λM) only. It does not prove Yau.
  Iteration 523: `zetaExcess_tsum_remainder_le_half` (proved, n > 2): R_m(λ) ≤ R_m(n/2) on
  [n/2, n]; `commutator_zeta_remainder_le_half` is the Connes-eigendata version. Numerics check
  a hypothetical rational λ grid only. Elementary; it does not prove Yau.
  Iteration 524: `zetaExcess_tsum_remainder_lt_half` (proved, n > 2): R_m(λ) < R_m(n/2) for
  λ ∈ (n/2, n]; `commutator_zeta_remainder_lt_half` is the Connes-eigendata version. Numerics
  check a hypothetical rational λ grid only. Elementary; it does not prove Yau.
  Iteration 525: `zetaExcess_tsum_remainder_ge_right` / `_gt_right` (proved, n > 2):
  R_m(n) ≤ R_m(λ) on [n/2, n], strictly for λ < n, so λ₁ = n is the unique minimizer of R_m on
  the window. Elementary; it does not prove Yau.
  Iteration 526: `zetaExcess_tsum_remainder_mem_Icc` (proved, n > 2): R_m(λ) ∈ [R_m(n),
  R_m(n/2)] for λ ∈ [n/2, n]. Elementary; it does not prove Yau.
  Iteration 527: `zetaExcess_tsum_remainder_mem_Ioo` (proved, n > 2): R_m(λ) ∈ (R_m(n),
  R_m(n/2)) for λ ∈ (n/2, n). Elementary; it does not prove Yau.
  Iteration 528: `zetaExcess_tsum_remainder_mapsTo_Icc` / `_mapsTo_Ioo` (proved, n > 2):
  λ ↦ R_m(λ) maps [n/2, n] into [R_m(n), R_m(n/2)] (open window into open interval).
  Elementary; it does not prove Yau.
  Iteration 529: `zetaExcess_tsum_remainder_eq_right_iff` / `_eq_half_iff` (proved, n > 2): on
  [n/2, n], R_m(λ) = R_m(n) ↔ λ = n and R_m(λ) = R_m(n/2) ↔ λ = n/2. Elementary; it restates
  the gap and does not prove Yau.
  Iteration 530: `commutator_zeta_remainder_eq_half_iff` (proved, n > 2): for Connes eigendata
  with λ₁ ∈ [n/2, n], the remainder of q = ‖[D,u]‖²/‖u‖² equals R_m(n/2) ↔ λ₁ = n/2.
  Elementary; it does not prove Yau.
  Iteration 531: `commutator_zeta_remainder_mem_Icc` (proved, n > 2): for Connes eigendata
  with λ₁ ∈ [n/2, n], the remainder of q lies in [R_m(n), R_m(n/2)]. Elementary; it does not
  prove Yau.
  Iteration 532: `commutator_zeta_remainder_mem_Ioo` (proved, n > 2): if λ₁ ∈ (n/2, n)
  (strictness is a hypothesis), the remainder of q lies in (R_m(n), R_m(n/2)). Elementary; it
  does not prove Yau.
  Iteration 533: `commutator_zeta_remainder_eq_right_iff` (proved, n > 2): if λ₁ ∈ [n/2, n],
  the remainder of q equals R_m(n) iff λ₁ = n. A reformulation only; it does not prove Yau.
  Iteration 534: `zetaExcess_tsum_remainder_at_right` (proved): R_m(n) = 0; `zetaExcess_tsum_remainder_pos`
  and `commutator_zeta_remainder_pos` (proved, n > 2): if λ₁ ∈ [n/2, n) (strictness is a
  hypothesis), R_m > 0. Elementary; it does not prove Yau.
  Iteration 535: `zetaExcess_tsum_remainder_nonneg` (proved): R_m ≥ 0 on [n/2, n];
  `zetaExcess_tsum_remainder_pos_iff` and `commutator_zeta_remainder_pos_iff` (proved, n > 2,
  λ₁ ≥ n/2 a hypothesis): R_m > 0 ↔ λ₁ < n. Restates the gap; it does not prove Yau.
  Iteration 536: `zetaExcess_tsum_remainder_recover_lam` and `commutator_zeta_remainder_recover_lam`
  (proved, n > 2, λ₁ ∈ [n/2, n) a hypothesis): λ₁ = n − (n−1)·R_{m+1}/R_m. Elementary inversion;
  it does not prove Yau.
  Iteration 537: `zetaExcess_tsum_remainder_sq_eq_mul` and `commutator_zeta_remainder_sq_eq_mul`
  (proved, n > 2, λ₁ ≥ n/2 a hypothesis): R_{m+1}² = R_m·R_{m+2} (geometric remainders);
  exact-rational numerics check it on a hypothetical λ grid. Elementary; it does not prove Yau.
  Iteration 538: `zetaExcess_tsum_remainder_shift` and `commutator_zeta_remainder_shift`
  (proved, n > 2, λ₁ ≥ n/2 a hypothesis): (n−1)^k·R_{m+k} = (n−λ₁)^k·R_m (k-step shift);
  exact-rational numerics check it on a hypothetical λ grid. Elementary; it does not prove Yau.
  Iteration 539: `zetaExcess_tsum_remainder_mul_eq_of_add_eq` and
  `commutator_zeta_remainder_mul_eq_of_add_eq` (proved, n > 2, λ₁ ≥ n/2 a hypothesis):
  a + b = c + d ⇒ R_a·R_b = R_c·R_d; exact-rational numerics check it on a hypothetical λ grid.
  Elementary; it does not prove Yau.
  Iteration 540: `zetaExcess_tsum_remainder_hasSum` and `commutator_zeta_remainder_hasSum`
  (proved; n > 2, n/2 ≤ λ₁ hypotheses, λ₁ ≤ n): ∑ₘ R_m = (n-1)²(n-λ₁)/(λ₁-1)² (geometric);
  exact-rational numerics check tails on a hypothetical λ grid. Elementary; it does not prove Yau.
  Iteration 541: `zetaExcess_tsum_remainder_tsum_eq_zero_iff` and
  `commutator_zeta_remainder_tsum_eq_zero_iff` (proved; same hypotheses): ∑ₘ R_m = 0 ⇔ λ₁ = n;
  exact-rational numerics check it on a hypothetical λ grid. Elementary; it does not prove Yau.
  Iteration 542: `zetaExcess_tsum_remainder_tsum_le` and `commutator_zeta_remainder_tsum_le`
  (proved; same hypotheses): ∑ₘ R_m ≤ 2n(n-1)²/(n-2)², equality at λ₁ = n/2;
  exact-rational numerics check it on a hypothetical λ grid. Elementary; it does not prove Yau.
  Iteration 543: `zetaExcess_tsum_remainder_tsum_antitone` and
  `commutator_zeta_remainder_tsum_antitone` (proved; same hypotheses): the total ∑ₘ R_m is
  antitone in λ₁ on [n/2, n]; exact-rational numerics check it. Elementary; not a proof of Yau.
  Iteration 544: `zetaExcess_tsum_remainder_tsum_ge_gap` and
  `commutator_zeta_remainder_tsum_ge_gap` (proved; same hypotheses): n − λ₁ ≤ ∑ₘ R_m, equality
  at λ₁ = n; exact-rational numerics check it. Elementary; not a proof of Yau.
  Iteration 545: `zetaExcess_tsum_remainder_tsum_le_gap` and
  `commutator_zeta_remainder_tsum_le_gap` (proved; same hypotheses): ∑ₘ R_m ≤
  4(n−1)²(n−λ₁)/(n−2)², sharp at λ₁ = n/2; exact-rational numerics check it. Not a proof of Yau.
  Iteration 546: `zetaExcess_tsum_remainder_tsum_strictAnti`, `..._injective` and
  `commutator_zeta_remainder_tsum_injective` (proved; same hypotheses): ∑ₘ R_m is strictly
  decreasing on [n/2, n], so it determines λ₁; exact-rational numerics check it. Not a proof of Yau.
  Iteration 547: `zetaExcess_tsum_remainder_tsum_sub_ge` and
  `commutator_zeta_remainder_tsum_sub_ge` (proved; same hypotheses): for λ ≤ μ in [n/2, n],
  ∑ₘ R_m(λ) − ∑ₘ R_m(μ) ≥ μ − λ; exact-rational numerics check it. Not a proof of Yau.
  Iteration 548: `zetaExcess_tsum_remainder_tsum_sub_le` and
  `commutator_zeta_remainder_tsum_sub_le` (proved; same hypotheses): that drop is at most
  4(n−1)²(3n−2)(μ−λ)/(n−2)³ (sharp near n/2); exact-rational numerics check it. Not a proof of Yau.
  Iteration 549: `zetaExcess_tsum_remainder_tsum_midpoint_convex` and
  `commutator_zeta_remainder_tsum_midpoint_convex` (proved; same hypotheses): the total remainder
  is midpoint-convex in λ on [n/2, n]; exact-rational numerics check it. Not a proof of Yau.
  Iteration 550: `zetaExcess_tsum_remainder_tsum_convex` and
  `commutator_zeta_remainder_tsum_convex` (proved; same hypotheses): the total remainder is
  convex in λ on [n/2, n] (weighted Jensen, t ∈ [0,1]); exact-rational numerics check it. Not Yau.
  Iteration 551: `zetaExcess_tsum_remainder_tsum_le_chord` and
  `commutator_zeta_remainder_tsum_le_chord` (proved; same hypotheses): the total remainder is at
  most the chord 4(n−1)²(n−λ)/(n−2)² on [n/2, n]; exact-rational numerics check it. Not Yau.
  (This restates iteration 545's `..._le_gap`.)
  Iteration 552: `zetaExcess_tsum_remainder_tsum_gt_gap` and
  `commutator_zeta_remainder_tsum_gt_gap` (proved; hypotheses n/2 ≤ λ₁ < n): strict bound
  n − λ < total remainder, refining iteration 544; exact-rational numerics check it. Not Yau.
  Iteration 553: `zetaExcess_tsum_remainder_tsum_lt_chord` and
  `commutator_zeta_remainder_tsum_lt_chord` (proved; hypotheses n/2 < λ₁ < n): the total
  remainder is strictly below the chord, refining iteration 551; exact-rational numerics check it.
  Not Yau.
  Iteration 554: `zetaExcess_tsum_remainder_tsum_ge_quadratic` and
  `commutator_zeta_remainder_tsum_ge_quadratic` (proved; hypotheses n/2 ≤ λ₁ ≤ n):
  (n − λ) + 2(n − λ)²/(n − 1) ≤ total remainder, refining iteration 544's gap bound;
  exact-rational numerics check it. Not Yau.
  Iteration 555: `zetaExcess_tsum_remainder_tsum_gt_quadratic` and
  `commutator_zeta_remainder_tsum_gt_quadratic` (proved; hypotheses n/2 ≤ λ₁ < n): the
  iteration-554 quadratic bound is strict, with exact gap d³(3(n−1) − 2d)/((n−1)(λ₁−1)²),
  d = n − λ₁; exact-rational numerics check it. Not Yau.
  Iteration 556: `zetaExcess_tsum_remainder_tsum_ge_cubic` and
  `commutator_zeta_remainder_tsum_ge_cubic` (proved; hypotheses n/2 ≤ λ₁ ≤ n):
  d + 2d²/(n−1) + 3d³/(n−1)² ≤ total remainder, d = n − λ₁, with exact gap
  d⁴(4(n−1) − 3d)/((n−1)²(λ₁−1)²); exact-rational numerics check it. Not Yau.
  Iteration 557: `zetaExcess_tsum_remainder_tsum_ge_quartic` and
  `commutator_zeta_remainder_tsum_ge_quartic` (proved; hypotheses n/2 ≤ λ₁ ≤ n):
  d + 2d²/(n−1) + 3d³/(n−1)² + 4d⁴/(n−1)³ ≤ total remainder, with exact gap
  d⁵(5(n−1) − 4d)/((n−1)³(λ₁−1)²); exact-rational numerics check it. Not Yau.
  Iteration 558: `zetaExcess_tsum_remainder_tsum_gt_quartic` and
  `commutator_zeta_remainder_tsum_gt_quartic` (proved; hypotheses n/2 ≤ λ₁ < n): the quartic
  bound is strict, since d⁵(5(n−1) − 4d) > 0 for d > 0; exact-rational numerics check it. Not Yau.
  Iteration 559: `zetaExcess_tsum_remainder_tsum_gt_quintic` and
  `commutator_zeta_remainder_tsum_gt_quintic` (proved; hypotheses n/2 ≤ λ₁ < n): adds
  5d⁵/(n−1)⁴ to the strict bound, exact gap d⁶(6(n−1) − 5d)/((n−1)⁴(λ₁−1)²) > 0;
  exact-rational numerics check it. Not Yau.
  Iteration 560: `zetaExcess_tsum_remainder_tsum_gt_partial` and
  `commutator_zeta_remainder_tsum_gt_partial` (proved; hypotheses n/2 ≤ λ₁ < n): for every K the
  total remainder strictly exceeds Σ_{k<K} (k+1)d^{k+1}/(n−1)^k, since it equals d/(1−r)²,
  r = d/(n−1); this subsumes the bounds of iterations 554–559. Exact-rational numerics check
  K ≤ 12. Not Yau.

**Hypotheses, not proved:** the Mellin–heat identity (`zeta_of_mellin_heat` takes it as input);
the Clifford relation [D,xₐ] = c(∇ᵀxₐ), Σₐ|∇ᵀxₐ|² = n, Lichnerowicz and Gauss formulas
(structure fields); Takahashi's λ₁ ≤ n (field). The two gap-closing theorems are conditional:
`zeta_determinant_yau_rigidity` assumes ζ(s) ≤ ζ_model(s), `logdet_yau_rigidity` assumes
log det′_model ≤ log det′, and `connes_commutator_closes_yau_gap`
assumes n‖u‖² ≤ ‖[D,u]‖² for the first eigenfunction. Each assumption is equivalent to λ₁ ≥ n
(see `zeta_gt_model_of_gap`, `gap_violates_commutator_bound`), so these reductions are circular.

**Numerics** (`numerics/spectral_zeta_noncommutative_attack.py`; summary in
`results/spectral_zeta_noncommutative_summary.md`):
- Clifford S^k×S^{n−k}, n = 2..10: λ₁ = n exactly. ζ(s) and log det′ come from a smooth-cutoff fit
  (approximate). For n = 2 it matches the exact ζ = 2^{-s}·4ζ_R(s)β(s) to 10⁻⁷
  (ζ(0) = −1, log det′ = 1.927919). Odd n gives ζ(0) ≈ −1 as theory predicts. Thin-S¹ cases
  (e.g. n = 9, k = 1) are flagged UNRELIABLE.
- Lawson ξ_{g,1}, g = 1..15: ζ(0) = χ/6 − 1 is exact; log det′ is a crude model (FEM λ₁ cluster from
  earlier unconverged meshes plus a Weyl tail; g ≥ 13 uses an extrapolated area).
- Cartan–Münzner g = 3, 4, 6: λ₁ = n is quoted from the literature (Muto; Tang–Yan) and only
  |A|² = (g−1)n is used; full spectra were not computed.
- Iteration 2: on truncated Clifford spectra (λ ≤ 60, exact finite sums) a central difference of
  ζ_N at 0 matches Σ log λₖ to rel. err ≤ 3·10⁻¹⁰, checking `neg_zetaTrunc_deriv_zero`. These are
  truncated sums, not the regularised log det′.
- Iteration 3: `zetaExcess_le_logdet_shift` is checked in closed form for hypothetical
  λ₁ ∈ [n/2, n], n = 2..10, all five s values (495 cases, all satisfied; δ/bound → 1 as λ₁ → n).
  These λ₁ values are test inputs; they are not spectra of any known minimal hypersurface.
- Iteration 4: the full chain tangent ≤ lower ≤ δ(s) ≤ upper is checked on the same 495
  hypothetical cases (all satisfied); the upper/lower width ratio is (n/λ₁)^s, at most 2^s.
- Iteration 5: with ε = δ(s) exactly, the recovered bound n·exp(−ε·n^s/s) ≤ λ₁ holds on all
  495 hypothetical cases; the slack grows with s (max 6% of n at s = 0.5, 40% at s = 3).
  No new spectral input: these check the Lean inequality, not the conjecture.
- Iteration 6: `zetaExcess_le_half_window` and `lam1_window_of_deficit_le` are checked on the same
  495 hypothetical cases (all satisfied; δ/ceiling = 1 exactly at λ₁ = n/2). Again a check of
  the Lean inequalities on test inputs, not evidence for the conjecture.
- Iteration 7: `logdet_shift_window` checked in closed form on 99 hypothetical λ₁ ∈ [n/2, n]
  (max shift = log 2 at λ₁ = n/2). `commSq_le_dim` checked on 25 Clifford tori at 200 random
  points each using |∇ᵀxₐ|² = 1 − xₐ²/rᵢ² (max single term 1, |Σ − n| ≤ 4·10⁻¹⁵).
- Iteration 8: the heat-excess lemmas and the commutator-quotient window are checked in closed
  form on 396 hypothetical (n, λ₁, t) cases (all satisfied; excess/ceiling = 1 at λ₁ = n/2).
  These test the Lean inequalities, not the conjecture.
- Iterations 9–23: further closed-form / random-algebraic checks of each new Lean inequality
  (iteration 20: 9 cocycle-identity cases, max float residual < 1e-15, and 9 random heat-sign
  gap-detection cases; iteration 21: 9 antisymmetry cases and 9 random log det'-sign cases;
  iteration 22: 9 log det'-cocycle cases, max residual < 1e-15, and 9 random strict-order
  cases; iteration 23: 9 random injectivity cases and 8 n → n+1 monotonicity cases; all
  satisfied); see the summary file. They do not test the conjecture.

![Spectral zeta landscape](visuals/spectral_zeta_determinant_landscape_4k.png)
![Connes Dirac](visuals/connes_dirac_torsion_minimal_3d_4k.png)

## Tropical / Berkovich skeleta & moment polytopes (conditional)

Yau's conjecture remains **open**; nothing in this section proves it. The two "gap-closing"
theorems below take their analytic inputs as explicit structure fields.

**Proved in Lean** (`YauFirstEigenvalue/Tropical/`, no `sorry`/`axiom`/`admit`):
- `BerkovichMetricGraph.lean`: finite metric graphs with weighted edge directions and
  tropical zero-tension balancing. Unconditional: `cut_flux_zero` (balancing passes from
  vertices to every cut), `no_single_edge_neck` (a balanced graph has no one-edge cut, so a
  single-neck dumbbell is never a tropical skeleton), `two_level_energy` / `dumbbell_energy`
  (a two-valued test function has Kirchhoff energy (a−b)²·cut weight), `kbip_quantum_lambda1`
  (von Below value π²/(4ℓ²) for `K_{2,m+1}`) and `tropical_scale_locks_n` (it equals n iff
  ℓ = π/(2√n): the "lock" at n is an edge-length normalisation). Conditional:
  `tropical_skeleton_closes_yau_gap` assumes spectral convergence λ₁(Σ_t) → λ₁(Γ).
- `MomentPolytopeSpectrum.lean`: discrete Duistermaat–Heckman measures. Unconditional:
  `firstMoment_eq_zero_iff` (vanishing first moment ⇔ DH barycenter), `lattice_shell_ge`
  (qᵢ ≥ n ⇒ ⟨Q m, m⟩ ≥ n for m ≠ 0), `unit_shell_eq`, `clifford_torus_shells`. Conditional:
  `moment_polytope_barycenter_yau` assumes the Hersch/Takahashi coordinate bound and the
  T^r weight decomposition.

**Numerics** (`numerics/tropical_berkovich_moment_attack.py`, 3 workers, ~8 min; summary in
`results/tropical_berkovich_moment_summary.md`):
- Skeleta g = 1..50: exact secular equation, von Below and 40k-node cable FEM agree
  (`K_{2,g+1}`: λ₁ = 2 to 1e-15 secular, 1.3e-6 FEM). At the same edge length the
  trivalent prism skeleton has λ₁ ≈ 0.0089 at g = 50 (∼1/g²). Combinatorics, not genus,
  controls the skeleton gap.
- Random edge-length asymmetry ε lowers λ₁ linearly (slope ≈ 0.98 in log-log). At ε = 0.3,
  λ₁ falls to 1.20.
- Single-neck dumbbells: λ₁ ≤ 2.1e-4 at neck weight 1e-3, and below n/2 on the whole map.
- Product family S^k(√c) × S^{n−k}(√(1−c)), n = 3..8, 201 slices each: λ₁ = n only at the
  minimal (DH-balanced) slice c = k/n, and λ₁ < n off it, where the product is not minimal.
  Zonal Sturm–Liouville FEM (N = 15000) matches the exact value to 2e-8.

![Tropical spectral bridge](visuals/tropical_berkovich_spectral_bridge_4k.png)
![Amoeba and moment polytope](visuals/amoeba_moment_polytope_minimal_3d_4k.png)
