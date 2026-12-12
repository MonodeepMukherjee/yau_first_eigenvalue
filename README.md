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

<p align="center">
  <img src="docs/figures/roadmap.png" alt="The window n/2 ≤ λ₁ ≤ n and what is formalized" width="900">
</p>

## Status

| Result | Module | What is formal |
|---|---|---|
| **Yau's conjecture for Clifford hypersurfaces** $S^k\times S^{n-k}$: $\lambda_1 = n$ | `CliffordSpectrum` | Exact minimization over the full product spectrum (`IsLeast`); only the classical sphere-spectrum formula is taken as the model |
| Isoparametric hypersurfaces ($g\in\{1,2,3,4,6\}$): $2n=g(m_1+m_2)$, $\lvert A\rvert^2=(g-1)n$, Cartan–Münzner algebra, minimal level $t^*=(m_2-m_1)/(m_1+m_2)$ | `Inequalities/Isoparametric` | Proved from the cotangent power-sum model (checked by addition-formula identities for $g=2,4$); polar-coordinate identities are named hypotheses. **$\lambda_1=n$ is a conditional reduction**: the Tang–Yan gradient-alignment bound is assumed, and a witness shows it is not redundant |
| $\lambda_1 \le n$ via coordinate functions | `Inequalities/CoordinateIntegral` | Measure-theoretic: Mathlib integrals over a finite measure space; pointwise identities $\sum x_i^2 = 1$, $\sum \lvert\nabla x_i\rvert^2 = n$ and per-coordinate Rayleigh inequalities assumed |
| Choi–Wang $\lambda_1 \ge n/2$ | `ChoiWang` | Frankel component selection and Rayleigh step; integrated Reilly inequality assumed |
| Pointwise Reilly–Bochner estimate | `ChoiWang/ReillyBochner` | Real-number algebra from Bochner identity + Cauchy–Schwarz |
| Simons gap $\lvert A\rvert^2 \in \{0, n\}$ | `Inequalities/SimonsIdentity` | Dichotomy from integrated Simons identity (assumed) |
| Cheeger, Courant, Hersch–Yang–Yau | `Inequalities/CheegerNodal`, `UpperBounds` | Scalar consequences of the stated inequalities |
| Yang–Yau (1980) Thm 2 gap $\lambda_{k+1}-\lambda_k \le m + \frac{\sqrt{\Lambda_k^2+2m^2\Lambda_k(k+1)}+\Lambda_k}{m(k+1)}$; area corollary $\lvert\Sigma\rvert \le 4\pi(g+1)$ under Yau | `Inequalities/YangYauGap` | Final optimisation of the proof fully proved; the PPW trial-function estimates (3.6)–(3.10) and Thm 1 are hypotheses. In $S^3$: $\lambda_5 \le 4+(8+8\sqrt6)/10 \approx 6.76$ |
| Spectral sandwich | `Inequalities/SpectralSandwich` | Combines the above; the step "gap closure ⇒ $\lambda_1 \ge n$" is a hypothesis |
| Levels 1–10, heuristic lemmas | `YauFirstEigenvalue.lean` | Scalar lemmas produced by the AIDE² search |

Everything builds with no `sorry`, `admit` or `axiom`.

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
YauFirstEigenvalue/      Lean modules (Choi–Wang, inequalities)
YauFirstEigenvalue.lean  Root file: levels 1–10 and AIDE² heuristic lemmas
src/                     AIDE² two-loop prover (outer planner, inner tactic agent, verifier)
tests/                   Unit tests for the prover harness
benchmarks/              Sub-goal benchmark tasks for the harness
plans/                   Outer-loop search tree and verified proof snapshots
docs/figures/            README figures (regenerate with numerics/make_figures.py)
numerics/                Discrete-mesh λ₁ optimization, Hersch–Yang–Yau sweeps, isoparametric λ₁ = n checks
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
