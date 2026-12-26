# Write-up: an LLM prover against Yau's first eigenvalue conjecture

This write-up covers the engineering, the agent data, the routes I killed and why, and what
I would do next. The mathematics, module by module, is in [`REPORT.md`](../REPORT.md).

## 1. Goal and ground rules

The goal was to make the landscape of an open problem *machine-checkable*, not to claim a
proof. There were three rules:

1. **The Lean kernel is the only judge.** No `sorry`, no `admit`, no custom `axiom`
   ([`CLAUDE.md`](../CLAUDE.md)).
2. **Unproved classical inputs are visible.** Reilly's formula, Stokes, Frankel separation and the
   Tang–Yan bound are named hypotheses or structure fields, so every theorem says what it
   depends on.
3. **Statements are audited, not just proofs.** [`verify/Headline.lean`](../verify/Headline.lean)
   restates each headline result with all hypotheses visible, and CI checks its axioms.

## 2. Engineering

- **Compiler in the loop.** [`scripts/verify_and_log.py`](../scripts/verify_and_log.py) builds
  a module after each edit. It rejects any `sorry` warning, logs the *first* error rather than
  the tail, and appends to `benchmarks/results.jsonl`.
- **AIDE², a two-loop agent** ([`src/`](../src)). The inner loop is a UCB bandit over
  tactic-generation strategies: draft, compile, repair. The outer loop is an LLM that reads the
  inner traces, writes a diagnosis and proposes a rewritten harness. A proposal is accepted only
  if the benchmark meta-score improves. The harness validator blocks `subprocess`, `os.system`
  and similar escapes in generated code (see `tests/test_aide2.py`, 15 tests).
- **Numerics as a falsifier.** Discrete Laplacians (FEM/DEC) on Lawson and KPS surfaces,
  SDP/SOS certificates, and Lanczos sweeps. These ran *before* a route was formalized, so a
  false premise did not cost a week of Lean.

## 3. Results

| Result | Status |
|---|---|
| Zeng (arXiv:2508.06123) §8.2 inference is false; on the equator it "proves" a wrong value | kernel-checked, unconditional |
| $\lambda_1 = n$ for every Clifford hypersurface | kernel-checked, unconditional given the sphere spectrum formula |
| $\lambda_1 \le n$ with Mathlib integrals | kernel-checked; per-coordinate integrability assumed |
| Choi–Wang $\lambda_1 \ge n/2$, and $\lambda_1 > n/2$ | kernel-checked from Stokes' theorem and harmonic extension; an earlier version was vacuous, see [HEADLINE_GAPS](HEADLINE_GAPS.md) |
| $\lambda_1 = n$ over all test functions for $O(k_1)\times O(k_2)$ arcs and the Carlotto–Schulz hypertori | kernel-checked; metric formula, sphere eigenvalues and existence of the curves are inputs |
| Counterexample ⇒ Morse index $\ge 6$ | kernel-checked (abstract Jacobi form) |
| Simons gap $\lvert A\rvert^2 \in \{0,n\}$ | kernel-checked from the integrated identity |
| 52 Lawson/KPS meshes: $\lambda_1$ within 0.15% of 2 | numerical evidence only |

## 4. How the agent actually did

The logged AIDE² outer loop has **9 generations over 4 runs**
([`plans/agents/outer_tree.json`](../plans/agents/outer_tree.json)):

- **4 baselines, 5 strategy proposals.** 2 were accepted: Rayleigh (meta-score 501 → 600,
  valid-attempt rate 83% → 100%) and the second Hersch run (−1.3 → 3.4, a trivial gain).
- **2 proposals were rejected** because the meta-score fell (isoparametric 648 → 448; Hersch 150 → 4).
  One raised the valid rate to 100% while lowering the score, which shows that validity is
  not progress.
- **1 was lost to infrastructure**: the LLM API returned 503. Infra failures need retries, and
  they need to be logged separately from model failures.
- **Best diagnosis, found unprompted.** The outer model noticed the inner agent was "chaining
  `debug` onto 120s-timed-out branches" and over-using `nlinarith` and `field_simp` on
  geometry goals.
- **Symbolic baseline.** A rule-based prover with no LLM calls
  ([`src/heuristic_prover.py`](../src/heuristic_prover.py)) closed 5 Bochner/Simons lemmas in about
  8 minutes, which beat the LLM loop on that slice. 30 verified proof snapshots are in
  [`plans/verified/`](../plans/verified).

**The agent did not close the hard goals.** The Cartan–Münzner identities and the Zeng audit
were formalized by hand, with an LLM coding assistant in the editor.

## 5. Routes I killed, and why

1. **Reformulation is not progress.** About 5,000 lines of spectral-zeta, heat-trace and
   Connes-triple identities *restate* the gap $n/2 \le \lambda_1 \le n$ in new variables, for
   example $\lambda_1^{-1}-n^{-1} = (n\lVert u\rVert^2-\lVert[D,u]\rVert^2)/(n\lVert[D,u]\rVert^2)$.
   They are correct, but none of them closes the gap. They now live in
   [`experimental/`](../experimental) (47 modules), outside the build and the headline numbers.
   **Lesson:** theorem count is a vanity metric. What counts is how many hypotheses were
   *discharged*.
2. **Conditional routes with false premises.** The four-pillar sheaf numerics showed that the
   Verdier-coercivity hypothesis fails on Lawson meshes: the flux-pairing rank is 2, not 4.
3. **Discretization limits evidence.** Not every Plateau solve was converged
   (`plateau_converged` in the JSONL files). The meshes are evidence, not certificates.

## 6. What is and is not established

The conjecture is **open**. Nothing here proves it in general. Every "conditional" result is an
implication from named hypotheses.

## 7. Next steps

- Build the minimal Riemannian-submanifold API that Stokes' theorem needs, so the remaining named
  fields of `HarmonicFilling` become theorems, and upstream it to Mathlib.
- Evaluate AIDE² on a public benchmark (miniF2F / PutnamBench) against the symbolic baseline,
  reporting pass@k together with its compute budget.
- Replace mesh evidence with interval-arithmetic certified eigenvalue enclosures.
