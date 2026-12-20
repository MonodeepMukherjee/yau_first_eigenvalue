# What worked, what didn't, and what I learned

A short postmortem on the project. Negative results are reported alongside the positive ones.

## Verified (kernel-checked, axiom-audited)

`scripts/audit/Axioms.lean` (run in CI) prints the axioms behind each headline theorem. All of them
depend only on Lean's standard `propext`, `Classical.choice`, `Quot.sound`: no `sorryAx` and no
custom axioms.

| Theorem | Meaning |
|---|---|
| `ZengAudit.not_zengInference` | The key inference in a 2025 claimed proof is false (explicit counterexample) |
| `ZengAudit.zeng_argument_overclaims_on_equator` | The same argument "proves" a false value on $S^n$ |
| `Clifford.yau_clifford` | $\lambda_1 = n$ on every Clifford hypersurface |

## What did not work

1. **Reformulation is not progress.** The `ZetaNoncommutative` area holds 329 theorems: spectral
   zeta, heat-trace and Connes-triple identities. Almost all of them *restate* the gap
   $n/2 \le \lambda_1 \le n$ in new variables (for example
   $\lambda_1^{-1}-n^{-1} = (n\lVert u\rVert^2-\lVert[D,u]\rVert^2)/(n\lVert[D,u]\rVert^2)$). They are
   correct, but none of them closes the gap. **Lesson:** theorem count is a vanity metric. The
   metric that matters is whether a hypothesis was *discharged*.
   These modules, along with other speculative routes (47 in total), now live in
   [`experimental/`](../experimental) and are excluded from the build and the headline numbers.
2. **Conditional routes with false premises.** The four-pillar sheaf numerics showed that the Verdier
   coercivity hypothesis fails on Lawson meshes (flux-pairing rank 2, not 4). **Lesson:** run cheap
   numerical falsification *before* formalizing a conditional route.
3. **The LLM prover did not close the hard goals.** AIDE² accepted 1 of 4 outer-loop strategy
   proposals. The Cartan–Münzner identities were formalized by hand. A rule-based prover with no
   LLM calls closed 5 Bochner/Simons lemmas in about 8 minutes, which beat the LLM loop on that
   slice. **Lesson:** a cheap symbolic baseline belongs in every agent evaluation.
4. **Discretization limits evidence.** Mesh $\lambda_1$ agrees with $n=2$ to about 0.15%, but not
   every Plateau solve was converged. That makes the meshes evidence, not certificates.

## Discharged vs. assumed

Each conditional module names its open inputs (Reilly's integrated inequality, Stokes,
Tang–Yan gradient alignment, …) as structure fields, never as axioms. Turning those fields into
theorems is the real frontier. It needs Mathlib infrastructure for Riemannian submanifolds, which
does not exist yet.

## If I continued

- Build the minimal Riemannian-submanifold API that Reilly and Stokes need, and upstream it to Mathlib.
- Evaluate AIDE² on a public benchmark (miniF2F / PutnamBench) against a symbolic baseline,
  reporting pass@k together with its compute budget.
- Replace mesh evidence with interval-arithmetic certified eigenvalue enclosures.
