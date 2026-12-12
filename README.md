# YauFirstEigenvalue

[![Lean CI](https://github.com/MonodeepMukherjee/yau_first_eigenvalue/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/MonodeepMukherjee/yau_first_eigenvalue/actions/workflows/lean_action_ci.yml)
![Lean](https://img.shields.io/badge/Lean-v4.36.0-blue)
![Mathlib](https://img.shields.io/badge/Mathlib-v4.36.0-blueviolet)
![sorry-free](https://img.shields.io/badge/sorry%20%2F%20axiom-0-brightgreen)

Lean 4 / Mathlib formalization work toward **Yau's first eigenvalue conjecture**, together with
an AI-driven proof-search harness (AIDE²) and numerical experiments.

> **Conjecture (Yau, 1982).** If $\Sigma^n \subset \mathbb{S}^{n+1}$ is a closed embedded minimal
> hypersurface, then the first nonzero eigenvalue of its Laplacian is $\lambda_1(\Sigma) = n$.

The conjecture is **open**. This repository does not prove it. It formalizes the classical
reductions around it: the coordinate upper bound $\lambda_1 \le n$, the Choi–Wang lower bound
$\lambda_1 \ge n/2$, Simons' gap dichotomy, and Cheeger/Hersch–Yang–Yau bounds. In most of these
the analytic and geometric inputs (Reilly's formula, Bochner, Frankel separation) appear as
**explicit hypotheses**. The Lean proofs check that the stated conclusions follow from them.

## Highlights

| | |
|---|---|
| **134** theorems and lemmas | across **21** Lean modules, ~2,300 lines, zero `sorry` / `axiom` |
| **Yau's conjecture proved for Clifford hypersurfaces** | $\lambda_1 = n$ on every $S^k\times S^{n-k}$, by exact minimization over the full spectrum |
| **Both ends of the window** | $\lambda_1 \le n$ (coordinate functions) and $\lambda_1 \ge n/2$ (Choi–Wang) formalized |
| **New bridges to modern theory** | Jacobi-index count ⇒ any counterexample has Morse index $\ge 6$; Simons curvature term from the Gauss equation |
| **52 meshes of minimal surfaces in $\mathbb{S}^3$** | discrete $\lambda_1$ within ~0.15% of $n=2$ on Lawson and Karcher–Pinkall–Sterling surfaces |
| **AIDE² proof-search harness** | two-loop AI prover (outer strategy search + inner tactic bandit) that produced the Level 1–10 lemmas |

<p align="center">
  <img src="docs/figures/roadmap.png" alt="The window n/2 ≤ λ₁ ≤ n and what is formalized" width="900">
</p>

## Status

| Result | Module | What is formal |
|---|---|---|
| **Yau's conjecture for Clifford hypersurfaces** $S^k\times S^{n-k}$: $\lambda_1 = n$ | `CliffordSpectrum` | Exact minimization over the full product spectrum (`IsLeast`); only the classical sphere-spectrum formula is taken as the model |
| Isoparametric hypersurfaces ($g\in\{1,2,3,4,6\}$): $2n=g(m_1+m_2)$, $\lvert A\rvert^2=(g-1)n$, Cartan–Münzner algebra, minimal level $t^*=(m_2-m_1)/(m_1+m_2)$ | `Inequalities/Isoparametric` | Proved from the cotangent power-sum model (checked by addition-formula identities for $g=2,3,4,6$; for $g=6$ the shift $\cot 3(\theta+\pi/6)=-1/\cot 3\theta$ is proved as a rational identity, `triple_shift`); polar-coordinate identities are named hypotheses. **$\lambda_1=n$ is a conditional reduction**: the Tang–Yan gradient-alignment bound is assumed, and a witness shows it is not redundant |
| $\lambda_1 \le n$ via coordinate functions | `Inequalities/CoordinateIntegral` | Measure-theoretic: Mathlib integrals over a finite measure space. **Pointwise identities now proved** (`coordinate_upper_bound_frame`): $\sum x_i^2 = 1$ from $x\in S^{N-1}$, and $\sum\lvert\nabla x_i\rvert^2 = n$ by Parseval on an orthonormal tangent frame (also from $\Delta x=-nx$ and the product rule, `coordinate_gradient_sum_bochner`). Still assumed: the per-coordinate Rayleigh inequality and integrability |
| Choi–Wang $\lambda_1 \ge n/2$ | `ChoiWang` | Frankel component selection and Rayleigh step; integrated Reilly inequality assumed |
| Pointwise Reilly–Bochner estimate | `ChoiWang/ReillyBochner` | Real-number algebra from Bochner identity + Cauchy–Schwarz |
| Simons gap $\lvert A\rvert^2 \in \{0, n\}$ | `Inequalities/SimonsIdentity` | Integrated identity $\int\lvert\nabla A\rvert^2+\int(n-\lvert A\rvert^2)\lvert A\rvert^2=0$ **derived** from the pointwise Simons identity (`integrated_simons`); only the divergence theorem $\int\Delta\lvert A\rvert^2=0$ is assumed. `simons_gap_ae`: under $0\le\lvert A\rvert^2\le n$, $\nabla A=0$ and $(n-\lvert A\rvert^2)\lvert A\rvert^2=0$ a.e. The constant-$\lvert A\rvert^2$ dichotomy `simons_gap_dichotomy` is kept |
| Cheeger, Courant, Hersch–Yang–Yau | `Inequalities/CheegerNodal`, `UpperBounds` | Scalar consequences of the stated inequalities; `hersch_yang_yau_from_balanced` derives $\lambda_1\,\mathrm{Area}\le 8\pi\lfloor(\gamma+3)/2\rfloor$ from balanced coordinates via the integral Rayleigh sum (conformal energy bound assumed) |
| Hersch / Yang–Yau Möbius balancing | `Inequalities/HerschBalancing` | Proved: Möbius dilations preserve the sphere; a center-of-mass map that is continuous on the closed ball and the identity on its boundary has a zero, given Brouwer; Brouwer proved in dimension 1 (IVT). Assumed: Brouwer in dimension $\ge 2$ (not in Mathlib), and continuity and boundary behavior of the center-of-mass map for atomless $\mu$ |
| Yang–Yau (1980) Thm 2 gap $\lambda_{k+1}-\lambda_k \le m + \frac{\sqrt{\Lambda_k^2+2m^2\Lambda_k(k+1)}+\Lambda_k}{m(k+1)}$; area corollary $\lvert\Sigma\rvert \le 4\pi(g+1)$ under Yau | `Inequalities/YangYauGap` | Final optimisation of the proof fully proved; the PPW trial-function estimates (3.6)–(3.10) and Thm 1 are hypotheses. In $S^3$: $\lambda_5 \le 4+(8+8\sqrt6)/10 \approx 6.76$ |
| Spectral sandwich | `Inequalities/SpectralSandwich` | Combines the above; the step "gap closure ⇒ $\lambda_1 \ge n$" is a hypothesis |
| Tang–Yan integral form; unified classification | `Inequalities/TangYanIntegral` | Tang–Yan alignment needed only for $u\perp x$ and $u\perp F$ (formally weaker); $\int F u=0$ is **proved** from $F\vert_\Sigma\equiv t$ and $\int u=0$. `spectral_classification`: $n/2\le\lambda_1\le n$, $\lvert A\rvert^2=(g-1)n$, and $\lvert A\rvert^2\in\{0,n\}\iff g\le 2$; $\lambda_1=n$ is still conditional on the Tang–Yan inequality |
| Jacobi index counts small eigenvalues | `Inequalities/JacobiIndexCount` | Morse index as a supremum in $\mathbb{N}_\infty$ over negative-definite subspaces; proved `index ≥ 5 + #{eigenvalues < 2}`, so with Urbano's theorem a counterexample to Yau has index $\ge 6$ (`six_le_index_of_counterexample`). Rayleigh bound and $\int\lvert A\rvert^2u^2>0$ are hypotheses |
| Simons identity, curvature term | `Submanifold/SimonsTensor` | Fully proved tensor algebra: Ricci contraction of the Gauss equation and the curvature term of Simons' formula for any symmetric $h$, which reduces to $n\lvert A\rvert^2 - \lvert A\rvert^4$ when $h$ is traceless (minimal), in index notation over `Fin n`. **Pointwise Simons identity** $\Delta\lvert A\rvert^2 = 2\lvert\nabla A\rvert^2 + 2(n-\lvert A\rvert^2)\lvert A\rvert^2$ (`SimonsJet.simons_identity`) from Codazzi and the Ricci commutation identity, stated on the 2-jet of $A$ at a point (that a smooth hypersurface yields such jets is not formalized) |
| Jacobi operator $L=\Delta+\lvert A\rvert^2+n$ | `Submanifold/JacobiOperator` | From the Gauss–Weingarten formulas on the 2-jet at a point: $\Delta x_a = H\nu_a - n x_a$, $\Delta\nu_a = -\langle\nabla H,a^T\rangle-\lvert A\rvert^2\nu_a+Hx_a$ (Codazzi), hence $Lx_a=\lvert A\rvert^2x_a$ and $L\nu_a=n\nu_a$ on minimal $\Sigma$. $Lx_a=2n\,x_a$ holds iff $\lvert A\rvert^2=2n$ (`jacobi_coord_eq_two_n_iff`). Parseval: $\sum_a x_a^2=1$, $\sum_a\lvert\nabla x_a\rvert^2=n$ |
| Area monotonicity, $\lvert\Sigma\rvert\ge\lvert S^n\rvert$ | `GMT/VarifoldMonotonicity` | Proved: the ODE step $kM\le rM'\Rightarrow M(r)/r^k$ nondecreasing (mean value theorem), density comparison $\Theta(0^+)\le\Theta(\infty)$, the cone density at infinity by squeezing, and $\lvert S^n\rvert\le\lvert\Sigma\rvert$ ($\ge 4\pi$ in $S^3$). Assumed (`StationaryConeData`): the first-variation inequality, density one at $p\in\Sigma$, and the cone-mass sandwich. Varifolds, Michael–Simon, Allard regularity and Almgren–Pitts are **not** formalized |
| Audit of Zeng, arXiv:2508.06123 (claimed proof of Yau) | `Inequalities/ZengAudit` | Fully proved: the paper's §8.2 step ("$R[u_\beta]\to n$ and $u_\beta\to x_i$, hence $\lambda_1=n$") is false as an inference (`not_zengInference`); what it yields is only $\lambda_1\le n$ (`rayleigh_limit_upper`). Run on the embedded minimal equator $S^n\subset S^{n+1}$ with a degree-2 harmonic, the same steps would give $\lambda_1=2(n+1)$, but $\lambda_1=n$ (`zeng_argument_overclaims_on_equator`). The conjecture stays open |
| Levels 1–10, heuristic lemmas | `YauFirstEigenvalue.lean` | Scalar lemmas produced by the AIDE² search |

Everything builds with no `sorry`, `admit` or `axiom`.

**Numerical cross-checks** (`numerics/test_functions.py`, 40k Monte Carlo samples, results in
`benchmarks/yau_test_functions.jsonl`). On Clifford $S^k\times S^{n-k}$ ($n\le5$) and Cartan's $g=3$
hypersurfaces ($n=3,6$): $\lvert A\rvert^2=(g-1)n$, $H\approx10^{-10}$. Rayleigh quotients are $n$ for the coordinates and
$(g-1)n$ for the normal components. $L\nu_a=n\nu_a$ holds to a relative residual $\le 2\cdot10^{-4}$. The Ritz
Morse-index lower bound on $\mathrm{span}\{1,x_a,\nu_a,x_ax_b\}$ is exactly $n+3$ on every Clifford case,
with $(k+1)(n-k+1)$ Killing nullity, and exactly $20$ on Cartan $m=1$. Both match the exact index from the spectrum.

## Visual tour

All figures are generated from the data checked into `benchmarks/` by
[`numerics/make_figures.py`](numerics/make_figures.py) (`python3 numerics/make_figures.py`).

**What λ₁ = n looks like.** On the Clifford torus (the Lawson surface $\xi_{1,1}$), each ambient
coordinate of $\mathbb{R}^4$ restricts to an eigenfunction with eigenvalue exactly $n = 2$.

<p align="center"><img src="docs/figures/clifford_torus.png" alt="Clifford torus coloured by first eigenfunctions" width="820"></p>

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

**Convergence under refinement.** All 52 meshes together: the error $|\lambda_1 - 2|$ shrinks roughly like
$1/V$ in the number of vertices $V$.

<p align="center"><img src="docs/figures/convergence.png" alt="Discrete λ₁ convergence under mesh refinement" width="900"></p>

**Independent checks.** Heat traces against the Weyl term, $\lambda_1$ read off from heat-flow decay,
and the focal geometry of $\xi_{m,1}$: each complementary side keeps half-width $\pi/4$ while the
focal radius shrinks.

<p align="center"><img src="docs/figures/heat_and_focal.png" alt="Heat trace, heat-flow λ₁, and focal width" width="960"></p>

> The meshes are numerical evidence, not proof: discrete eigenvalues carry discretization error
> and most Plateau solves are not run to full convergence (`plateau_converged` in the JSONL files).

## Layout

```text
YauFirstEigenvalue/      Lean modules
  ChoiWang/              Choi–Wang lower bound, Reilly–Bochner estimate
  Inequalities/          Coordinate bound, Hersch–Yang–Yau, isoparametric, Tang–Yan, Jacobi index, …
  Submanifold/           Second-fundamental-form tensor algebra (Simons identity)
  CliffordSpectrum.lean  λ₁ = n for Clifford hypersurfaces
YauFirstEigenvalue.lean  Root file: levels 1–10 and AIDE² heuristic lemmas
src/                     AIDE² two-loop prover (outer planner, inner tactic agent, verifier)
tests/                   Unit tests for the prover harness
benchmarks/              Sub-goal benchmark tasks for the harness
plans/                   Outer-loop search tree and verified proof snapshots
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

## AIDE² harness

- **Outer loop:** proposes and scores revisions of the inner agent's prompting/strategy code,
  keeping a candidate only when it improves benchmark score (`plans/agents/outer_tree.json`).
- **Inner loop:** a bandit over tactic-generation strategies that writes Lean, compiles it, and
  repairs errors until the file checks without `sorry`.

## License

No license has been chosen yet; all rights reserved by the author until one is added.
