# Target: Yau's conjecture for the Carlotto–Schulz minimal hypertori

**Update of 2026-12-24: $\lambda_1(M)=2n-1$ for every $n\ge2$**, given that the profile curve is
embedded and symmetric under $r\mapsto\pi-r$ and $\theta\mapsto\pi/2-\theta$. The positive
supersolution asked for in §4B is $\sin r\,(\cos\theta-\sin\theta)$. The ODE part is checked in
Lean. Proof, numerics and what is not formalized:
[results_cohom1/COHOMOGENEITY_ONE_REPORT.md](../results_cohom1/COHOMOGENEITY_ONE_REPORT.md).

Status of the rest: literature check of 2026-12-20. Sources: Perdomo, arXiv:2508.09104 (v2) and
arXiv:2606.16980 (Part II); Chen, arXiv:2611.26893 (v2). Parts of 2508 §5 and of the
second half of 2611 were read only through a summary. Those parts are marked *unverified*.

## 1. The examples

- Embedding: $X(y,z,t)=(\sin r\cos\theta\,y,\ \sin r\sin\theta\,z,\ \cos r)$ with
  $y,z\in S^{n-1}$. This gives $X:S^{n-1}\times S^{n-1}\times S^1\to S^{2n}$, an embedded
  minimal hypersurface of dimension $N=2n-1$.
- Profile ODE:
  $$r'=\cos\alpha,\quad \theta'=\frac{\sin\alpha}{\sin r},\quad
  \alpha'=(2n-2)\csc r\cos\alpha\cot 2\theta-(2n-1)\cot r\sin\alpha.$$
  The initial data are $\theta(0)=\pi/4$, $r(0)=r_0(n)$, $\alpha(0)=-\pi/2$. The period is
  $T(n)$.
- $r_0(n)$ and $T(n)$ are known only numerically. For example, $n=2$ gives
  $r_0\approx1.23207245$, $T/4\approx0.72803518$.
- The examples exist by Carlotto–Schulz.

## 2. Reduction to one dimension (Perdomo, 2508.09104)

Let $EG=\tfrac14\sin^4 r\,\sin^2 2\theta$ and $a_n(t)=\tfrac{n-1}{2}(\ln EG)'$. Consider the
**Yau ODE**
$$z''+a_n(t)\,z'+(2n-1)\,z=0,\qquad z(0)=1,\ z'(0)=0.$$

**Criterion** (2508 abstract; the §5 proof is *unverified*):
$\lambda_1(M)=2n-1$ if and only if $z'(T)>0$. Part II states the same criterion with data
shifted by $T/4$, as $z_1'(5T/4)>0$.

*Correction (2026-12-24).* With the initial data of §1 the criterion must be read in the form of
Part II: $z_1(T/4)=1$, $z_1'(T/4)=0$, where $t=T/4$ is a point with $\cos r=0$. At $t=0$ the
coordinate $\cos r$ is even, so there the solution with $z(0)=1$, $z'(0)=0$ is
$\cos r/\cos r_0$ and $z'(T)=0$. Below, $z'(T)$ stands for $z_1'(5T/4)$.

The mechanism:
- Separating variables over the $S^{n-1}$ spherical harmonics gives the operators $L_{ij}$.
  Only the $L_{11}$ block, the one with no spherical harmonic, can carry an eigenvalue
  below $2n-1$.
- After the gauge change $z=(EG)^{(n-1)/4}\eta$, $L_{11}$ becomes the Hill operator
  $\tilde L_{11}=-\partial_t^2+V_{11}$, where
  $$V_{11}=\tfrac{n-1}{4}\tfrac{(EG)''}{EG}-\tfrac{(n-1)(5-n)}{16}
  \Big(\tfrac{(EG)'}{EG}\Big)^2 .$$
- $2n-1$ is a periodic eigenvalue of $\tilde L_{11}$, with an eigenfunction that has two
  zeros per period.
- By Hill/Floquet theory (Magnus–Winkler), it is the first positive periodic eigenvalue
  $\lambda_1$ or $\lambda_2$. The sign of $\delta'(\lambda)=z_1'(T)\int z_2^2$ tells which.

## 3. What is known

| Claim | Status |
|---|---|
| Reduction to the sign of $z'(T)$ | Analytic (Perdomo 2025); §5 not yet read in full |
| $z'(T)>0$ for $2\le n\le260$ | **Floating-point only** (Part II §6). No error bounds. Ten values are tabulated, e.g. 5.82 at $n=2$ and 54.6 at $n=200$; the rest are on the author's website. Recomputed here: 5.8188 at $n=2$, 35.00 at $n=100$ and 49.50 at $n=200$; the last does not match the quoted 54.6, for an unknown reason |
| $z'(T)>0$ for all $n$ | **Proved here** (`deriv_period_pos`), for embedded profile curves with both reflection symmetries. The paper gives no asymptotic analysis |
| $\lambda_1(M)=2n-1$ for all $n$ | **Proved here** without the criterion (`isLeast_dim_of_exchange`), up to separation of variables, which is standard but not formalized |
| Index $\ge n^2+4n+3$ | Proved (2508 Thm 4.3) |
| Index $=\tfrac13(n^3+9n^2+11n+3)$ for $n>2$, and 27 for $n=2$ | Conjecture, checked numerically |
| Chen 2611.26893: $\lambda_1=N$ when $\lvert A\rvert^2$ is constant | Does **not** apply, because $\lvert A\rvert^2$ varies along $t$ (eq. (7) of 2508). At $n=2$ the constant case would force the equator, Clifford, or Cartan, and none of these is $T^3$ |

Inconsistencies in Part II to watch for:
- §5.1 uses $r_0=1.2321501$, but Table 1 gives $1.2320724535$.
- The multiplicity of eigenvalue $-3$ is reported as 9 with "expected 5".

## 4. Attack plan

Written before the update above. B is done, by its last alternative; A is no longer needed for
$\lambda_1$.

**A. Certified finite range (near-term, Lean-friendly).**
1. Use validated ODE integration (Taylor models or interval Runge–Kutta, e.g. CAPD or
   VNODE) to enclose $r_0(n)$ and $T(n)$ by shooting on the symmetry conditions at $T/4$.
2. Enclose $z'(T)$ and check that the whole interval is $>0$.
3. Lean side: state the theorem with
   - the Floquet criterion as a named hypothesis;
   - the interval certificate as a checkable `decide`/`norm_num` fact about rational
     bounds.

   Outcome: "Yau holds for CS hypertori, $2\le n\le n_0$". It is rigorous, but its
   trust base is the ODE-enclosure tool.

**B. All $n$ (the real prize).**
- Rescale for large $n$. Part II's table shows $r_0\to\pi/2$ and $T\sim n^{-1/2}$, which
  suggests a boundary layer or limit profile.
- Do a perturbation expansion of $z'(T)$ in $1/n$ and prove its leading term is positive.
- Large $n$ by asymptotics plus small $n$ by A would cover every $n$.
- Alternative: a Sturm comparison argument showing that $\tilde L_{11}-(2n-1)$ has the
  right sign structure directly. One way is to find a positive supersolution on half a
  period, using the reflection symmetries $t\mapsto -t$ and $t\mapsto T/2-t$ of the
  profile.

**C. Before investing:**
- Read 2508 §5 in full and check the reduction proof.
- Contact or check Perdomo's site for newer work.
- Check Wiygul's "stacked Clifford tori" paper (arXiv:2609.07423) and 2604.17731 for
  overlapping methods.

Recommended first concrete step: run A for $n=2$ in Python with `mpmath`/interval
arithmetic. This reproduces $z'(T)\approx5.82$ with rigorous bounds and validates the
whole pipeline before any Lean work.
