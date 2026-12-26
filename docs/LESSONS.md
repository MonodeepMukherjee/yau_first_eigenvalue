
## miniF2F-test slice: public-benchmark evaluation (2026-12-20, in progress)

Harness: `scripts/eval/aide2_minif2f.py`. It takes 50 problems sampled with seed 0 from miniF2F-test (yangky11/miniF2F-lean4 @ `5746b7d`, MIT). All 50 statements elaborate on our Lean v4.36.0 / Mathlib pin. The Lean kernel is the only judge, and a proof only counts if the theorem statement is left unchanged.

| Prover | Budget | Solved (n=50) |
|---|---|---|
| `heuristic_prover` tactic cascade (no LLM, deterministic, so pass@1 = pass@8) | 6 tactics, 0 tokens | **5 / 50 (10%)** |
| AIDE² inner loop (Gemini, 4 LLM steps per attempt, 8 attempts per problem) | not run yet | — |

The baseline solved only easy linear-arithmetic problems (`amc12b_2002_p2`, `mathd_algebra_141/160/176/400`). We have not run AIDE² yet: on the 8 GB development Mac one `import Mathlib` check took 624 s (it was memory-bound and paging). The run needs about 2,000 checks, which is roughly two weeks of wall time on that Mac. We need a machine with at least 16 GB of RAM before we can report AIDE² pass@k. Per-problem baseline results: `benchmarks/heuristic_minif2f.jsonl`.

## Lemma benchmark: tactics only, frozen statements (2026-12-26)

Harness: `scripts/eval/lemma_bench.py`. It has 12 lemmas from this project (harmonics, Reilly, quadratic forms), fixed by hash. A prover returns one tactic block and cannot change the statement. So the score separates tactic synthesis from the choice of what to prove, which is where the earlier comparisons mixed the two.

| Prover | Budget | Solved (n=12) |
|---|---|---|
| fixed tactic list, no LLM | 10 tactics per problem | **2 / 12** |
| reference proofs (sanity check of the harness) | 1 | 12 / 12 |
| LLM | not run yet | — |

The reference proofs are in the repository, so an LLM that has seen it is not a fair entry.

**A clean axiom audit does not mean that a theorem says something.** `choi_wang_lower_bound` passed `#print axioms` with contradictory hypotheses. Every structure of hypotheses needs a witness that it can be satisfied. `YauFirstEigenvalue/Consistency.lean` has them, and `tests/test_structure_witnesses.py` fails if one is missing.
