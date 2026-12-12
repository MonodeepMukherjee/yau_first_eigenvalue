# YauFirstEigenvalue

Lean 4 / Mathlib formalization work toward **Yau's first eigenvalue conjecture**, together with
an AI-driven proof-search harness (AIDE²) and numerical experiments.

> **Conjecture (Yau, 1982).** If $\Sigma^n \subset \mathbb{S}^{n+1}$ is a closed embedded minimal
> hypersurface, then the first nonzero eigenvalue of its Laplacian is $\lambda_1(\Sigma) = n$.

The conjecture is **open**. This repository does not prove it. It formalizes the classical
reductions around it: the coordinate upper bound $\lambda_1 \le n$, the Choi–Wang lower bound
$\lambda_1 \ge n/2$, Simons' gap dichotomy, and Cheeger/Hersch–Yang–Yau bounds. In most of these
the analytic and geometric inputs (Reilly's formula, Bochner, Frankel separation) appear as
**explicit hypotheses**. The Lean proofs check that the stated conclusions follow from them.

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
| Spectral sandwich | `Inequalities/SpectralSandwich` | Combines the above; the step "gap closure ⇒ $\lambda_1 \ge n$" is a hypothesis |
| Levels 1–10, heuristic lemmas | `YauFirstEigenvalue.lean` | Scalar lemmas produced by the AIDE² search |

Everything builds with no `sorry`, `admit` or `axiom`.

## Layout

```text
YauFirstEigenvalue/      Lean modules (Choi–Wang, inequalities)
YauFirstEigenvalue.lean  Root file: levels 1–10 and AIDE² heuristic lemmas
src/                     AIDE² two-loop prover (outer planner, inner tactic agent, verifier)
tests/                   Unit tests for the prover harness
benchmarks/              Sub-goal benchmark tasks for the harness
plans/                   Outer-loop search tree and verified proof snapshots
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
