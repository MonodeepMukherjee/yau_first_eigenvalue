<div align="center">

# Yau's First Eigenvalue Conjecture: a machine-checked attack

[![Lean CI](https://github.com/MonodeepMukherjee/yau_first_eigenvalue/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/MonodeepMukherjee/yau_first_eigenvalue/actions/workflows/lean_action_ci.yml)
![Lean](https://img.shields.io/badge/Lean-v4.36.0-blue)
![Mathlib](https://img.shields.io/badge/Mathlib-v4.36.0-blueviolet)
![sorry-free](https://img.shields.io/badge/sorry%20%2F%20axiom-0-brightgreen)
![theorems](https://img.shields.io/badge/theorems-467-orange)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

**Lean 4 formalization, a formal audit of a claimed proof, and large-scale numerics on an open problem from Yau's 1982 list. The work was driven by an AI proof-search loop.**

<img src="docs/figures/clifford_torus.png" width="760" alt="Clifford torus coloured by its first eigenfunctions, λ₁ = 2">

</div>

---

## TL;DR for reviewers (60 seconds)

- **Verifier-grounded result.** A Lean kernel located a concrete gap in a 2025 arXiv claimed proof of a 40-year-old conjecture. [Axiom audit](scripts/audit/Axioms.lean), run in CI: the headline theorems use only `propext`, `Classical.choice` and `Quot.sound`, with no `sorryAx`.
- **Agent built and evaluated honestly.** AIDE² is a two-loop LLM prover (a strategy LLM over a tactic bandit, with the Lean kernel as the only judge). Its logged runs are small, and the report includes the cases where a no-LLM symbolic baseline beat it.
- **Scale and rigor.** 467 theorems in 8.2k lines of Lean, all built in CI with 0 `sorry`. Every unproved input is stated as an explicit hypothesis. 47 speculative modules were [archived](experimental/) rather than padded into the headline count.
- **Negative results reported.** [What didn't work](docs/LESSONS.md): most of the theorem count only restates the gap, and the writeup says so.

## Why this matters for AI

Frontier reasoning models are increasingly trained and evaluated on mathematics, where the hard problem is **trustworthy verification of long informal arguments**. This repo is a small working example of the stack that problem needs:

| AI problem | Instance here |
|---|---|
| Reward hacking / unverifiable rewards | The Lean kernel is the *only* reward signal, and `sorry`/`axiom` are blocked in the harness and audited in CI |
| Scalable oversight of long arguments | Formalizing *one decisive step* was enough to refute a long informal proof |
| Agent self-improvement | The outer LLM rewrites the inner agent's strategy, and changes are accepted only when the measured meta-score improves |
| Honest evaluation | Small-n runs are reported as is, with baselines and failures |
| Hypothesis falsification | Numerics are run *before* formalization to kill false conditional routes |

## The problem

> **Conjecture (S.-T. Yau, 1982, Problem 100).** Let $\Sigma^n \subset \mathbb{S}^{n+1}$ be a closed, embedded minimal hypersurface. Then the first nonzero eigenvalue of its Laplacian is
> $$\lambda_1(\Sigma) = n.$$

The upper bound $\lambda_1 \le n$ is classical: the ambient coordinates $x_i$ satisfy $\Delta x_i = -n x_i$. The best known lower bound for general $\Sigma$ is Choi–Wang's $\lambda_1 \ge n/2$, and Tang–Yan settled the isoparametric case. The window $[n/2,\,n]$ has been open for over forty years.

<p align="center"><img src="docs/figures/roadmap.png" width="880" alt="The window n/2 ≤ λ₁ ≤ n and what is formalized"></p>

**This repository does not claim a proof.** It makes the problem's landscape machine-checkable. Every unproved classical input (Reilly's formula, Bochner, Frankel, Stokes, Brouwer for $d\ge 2$) appears as a **named Lean hypothesis, never an `axiom`**, so each theorem states exactly what it depends on.

## The approach

```mermaid
flowchart LR
    A["Literature<br/>reductions"] --> B["Lean 4 / Mathlib<br/>formalization<br/>(hypotheses explicit)"]
    B --> C{"Lean kernel"}
    C -- checks --> D["467 theorems<br/>0 sorry · 0 axiom"]
    E["AIDE² agent<br/>outer: strategy LLM<br/>inner: tactic bandit"] -->|drafts proofs| C
    C -->|errors| E
    F["Numerics<br/>FEM / DEC / SDP / Lanczos"] -->|cross-check & falsify| B
    B -->|audit| G["Zeng 2025 claimed proof<br/>gap found"]
```

There are three independent lines of evidence, and each keeps the others honest:

1. **Formal.** Each classical reduction is a Lean statement. Only the Lean kernel decides what counts as proved.
2. **Agentic.** AIDE² is a two-loop LLM prover. An outer model rewrites the search strategy and an inner bandit drafts Lean, compiles it and repairs the errors. Every search tree and accepted strategy is logged in [`plans/`](plans).
3. **Numerical.** Discrete Laplacians on Lawson, Karcher–Pinkall–Sterling, Clifford and isoparametric hypersurfaces, plus SDP and sum-of-squares certificates. Their job is to try to *break* each conditional reduction before effort goes into formalizing it.

## Milestones

### 1. A formal audit of a claimed proof

[Zeng, arXiv:2508.06123](https://arxiv.org/abs/2508.06123) claims to resolve the conjecture. [`ZengAudit.lean`](YauFirstEigenvalue/Inequalities/ZengAudit.lean) isolates the decisive step of §8.2 and checks it with no `sorry` and no `axiom`:

| Lean theorem | Result |
|---|---|
| `not_zengInference` | The inference "$R[u_\beta]\to n$ and $u_\beta\to x_i$ $\Rightarrow$ $\lambda_1=n$" is **false**, by an explicit counterexample |
| `rayleigh_limit_upper` | What the step actually yields is $\lambda_1\le n$, which was already known |
| `zeng_argument_overclaims_on_equator` | Run on the equator $S^n$, the same argument would "prove" $\lambda_1 = 2(n+1)$, but the truth is $n$ |

The argument proves too much, so the conjecture remains open. A Lean kernel found a gap in an informal proof of a famous problem, and anyone can recheck it with `lake build`.

### 2. Yau's conjecture for every Clifford hypersurface

For $S^k(\sqrt{k/n})\times S^{n-k}(\sqrt{(n-k)/n})$, [`CliffordSpectrum.lean`](YauFirstEigenvalue/CliffordSpectrum.lean) proves $\lambda_1 = n$ by exact minimization (`IsLeast`) over the entire product spectrum $\mu_{j,\ell}=\tfrac nk j(j+k-1)+\tfrac n{n-k}\ell(\ell+n-k-1)$.

<p align="center"><img src="docs/figures/clifford_spectrum.png" width="860" alt="Clifford spectrum; minimum n at degree-one modes"></p>

### 3. Both ends of the window, plus structural constraints

- **$\lambda_1\le n$** with measure-theoretic integrals in Mathlib. Parseval on a tangent frame gives $\sum|\nabla x_i|^2=n$ pointwise ([`CoordinateIntegral`](YauFirstEigenvalue/Inequalities/CoordinateIntegral.lean)).
- **$\lambda_1\ge n/2$** (Choi–Wang), via Frankel component selection and a Reilly–Bochner estimate ([`ChoiWang`](YauFirstEigenvalue/ChoiWang.lean)).
- **Any counterexample has Morse index $\ge 6$** ([`JacobiIndexCount`](YauFirstEigenvalue/Inequalities/JacobiIndexCount.lean)).
- **The Simons identity** is derived from Gauss–Codazzi, and the integrated Simons gap $|A|^2\in\{0,n\}$ follows from it.
- **Isoparametric hypersurfaces** for $g\in\{1,2,3,4,6\}$: the Cartan–Münzner algebra, $|A|^2=(g-1)n$, and a reduction of $\lambda_1=n$ to the Tang–Yan bound. A witness in Lean shows that hypothesis cannot be dropped.

### 4. Numerical evidence on 52 minimal surfaces

Discrete $\lambda_1$ on Lawson surfaces $\xi_{m,k}$ and the KPS genus-6 surface stays within **≈0.15% of $n=2$**, and the error decays roughly like $1/V$ under refinement. No eigenvalue lands in the gap $(0,2)$, and the eigenvalue 2 has multiplicity exactly 4, carried by the coordinate functions.

<p align="center">
  <img src="docs/figures/lawson_lambda1.png" width="49%" alt="Lawson λ₁ vs genus">
  <img src="docs/figures/convergence.png" width="49%" alt="Convergence under refinement">
</p>

### 5. Falsifying conditional routes before formalizing them

Numerics are used adversarially. For example, the four-pillar sheaf check found that the Verdier-coercivity hypothesis **fails** on coarse Lawson meshes: the flux pairing drops to rank 2. That route was therefore marked as non-viable rather than formalized on a false premise. Every conditional module documents its hypotheses and their numerical status in the [research log](docs/RESEARCH_LOG.md).

<p align="center"><img src="docs/figures/sheaf_four_pillars.png" width="860" alt="Four-pillar sheaf cross-checks"></p>

## The work behind it

<div align="center">

| 47 core Lean files | 8,182 Lean lines | 467 theorems | 0 `sorry` / `axiom` |
|:-:|:-:|:-:|:-:|
| **94 Python attack scripts** | **27 benchmark datasets** | **60+ figures** | **268 commits** |

</div>

Over **40 independent mathematical attack routes** were each formalized, tested numerically, or both. The routes that only reformulated the problem were [archived](experimental/) after review; the core library keeps the ones that carry weight. They span geometric measure theory (Allard, Brakke flow, calibrated cones), spectral geometry (heat kernels, Selberg trace, spectral zeta and Connes triples), PDE (De Giorgi, Faber–Krahn, Steklov/DtN), complex and Kähler geometry, optimal transport (Bakry–Émery $\Gamma_2$), microlocal analysis, tropical and Berkovich skeleta, SDP and sum-of-squares certificates, and spin$^c$ Dirac operators.

<p align="center">
  <img src="docs/figures/effort_by_area.png" width="49%" alt="Lean lines and theorems by area">
  <img src="docs/figures/commit_timeline.png" width="49%" alt="Commit timeline">
</p>

## Gallery

| | | |
|:-:|:-:|:-:|
| <img src="docs/figures/lawson_spectrum.png" width="280"><br/>Lawson low spectra: empty gap $(0,2)$ | <img src="docs/figures/heat_and_focal.png" width="280"><br/>Heat trace, heat-flow $\lambda_1$, focal width | <img src="docs/figures/hyperkahler_spectrum.png" width="280"><br/>$Sp(1)$-isotypic spectrum in $S^7$ |
| <img src="docs/figures/hyperkahler_hopf_projection.png" width="280"><br/>Quaternionic Hopf projection $S^7\to S^4$ | <img src="docs/figures/cartan_munzner_higher_order.png" width="280"><br/>Cartan–Münzner higher-order identities | <img src="docs/figures/sos_sdp_spectral_envelope.png" width="280"><br/>SOS / SDP spectral envelope |
| <img src="docs/figures/reilly_so_equivariant_spectral_bridge_4k.png" width="280"><br/>Reilly × $SO(n{+}2)$ spectral bridge | <img src="docs/figures/spectral_zeta_determinant_landscape_4k.png" width="280"><br/>Spectral zeta determinant landscape | <img src="docs/figures/microlocal_phase_space_scarring_4k.png" width="280"><br/>Microlocal phase-space defect measures |
| <img src="docs/figures/huisken_mcf_entropy.png" width="280"><br/>Huisken MCF entropy | <img src="docs/figures/perelman_w_entropy.png" width="280"><br/>Perelman $\mathcal W$-entropy | <img src="docs/figures/tropical_berkovich_spectral_bridge_4k.png" width="280"><br/>Tropical / Berkovich skeleton |
| <img src="docs/figures/frolicher_nijenhuis_gap.png" width="280"><br/>Frölicher–Nijenhuis torsion gap | <img src="docs/figures/friedrich_spinor_dirac.png" width="280"><br/>Friedrich spinor Dirac bound | <img src="docs/figures/allard_epsilon_regularity.png" width="280"><br/>Allard ε-regularity |

Some panels show numerics for routes that were later archived. More figures are in [`docs/figures/`](docs/figures), [`visuals/`](visuals) and [`visualizations/`](visualizations).

## AIDE²: the proof-search agent

- **Inner loop** ([`src/inner_agent.py`](src/inner_agent.py)): a bandit over tactic-generation strategies. It drafts Lean, compiles it through [`src/verifier.py`](src/verifier.py), and repairs errors until the file is `sorry`-free.
- **Outer loop** ([`src/run_aide.py`](src/run_aide.py)): an LLM reads the inner traces, diagnoses failures and proposes a rewritten strategy. A proposal is kept only if it raises the benchmark meta-score. Every proposal is logged in [`plans/agents/outer_tree.json`](plans/agents/outer_tree.json).

The outer model found, unprompted, that the inner agent was chaining debug steps onto branches that had already timed out after 120 s, and that it was over-using `nlinarith` and `field_simp` on geometry goals. The logged runs are small, and they are reported as is in the [research log](docs/RESEARCH_LOG.md#aide-proof-search). The hard algebra (Cartan–Münzner) was formalized by hand. Closing that gap is the harness's next goal.

## Reproduce

```bash
lake exe cache get && lake build          # all Lean, checked against pinned Mathlib
python3 -m unittest tests.test_aide2      # prover harness tests
python3 numerics/make_figures.py          # regenerate milestone figures from benchmarks/
python3 numerics/make_readme_figures.py   # regenerate effort and timeline charts
lake env lean scripts/audit/Axioms.lean   # axiom audit of headline theorems
```

## Repository map

```text
YauFirstEigenvalue/     Core Lean library (all built in CI): ChoiWang, Inequalities, Submanifold, GMT, …
experimental/           47 archived speculative modules (not built; see its README)
src/  tests/            AIDE² two-loop prover and its tests
numerics/               Discrete Laplacians, SDP/SOS, Lanczos sweeps, figure generation
scripts/attacks/        40+ attack scripts (run from repo root)
scripts/audit/          Axiom audit of headline theorems (runs in CI)
benchmarks/  results/   Raw numerical outputs (JSON/JSONL)
plans/                  Outer-loop search trees and verified proof snapshots
docs/RESEARCH_LOG.md    Full module-by-module status, hypotheses and every attack route
docs/LESSONS.md         Postmortem: what worked, what didn't, next steps
```

## Honesty statement

- Yau's conjecture is **open**. Nothing here proves it in general.
- "Conditional" modules prove implications from named hypotheses. Those hypotheses are listed, not hidden.
- Mesh computations are evidence, not proof. Not every Plateau solve was run to full convergence; see `plateau_converged` in the JSONL files.

## Citation

See [`CITATION.cff`](CITATION.cff).

## License

Released under the [MIT License](LICENSE). Issues and pull requests from formalizers and geometers are welcome.
