
## miniF2F-test slice: public-benchmark evaluation (2026-12-20, in progress)

Harness: `scripts/eval/aide2_minif2f.py`. It takes 50 problems sampled with seed 0 from miniF2F-test (yangky11/miniF2F-lean4 @ `5746b7d`, MIT). All 50 statements elaborate on our Lean v4.36.0 / Mathlib pin. The Lean kernel is the only judge, and a proof only counts if the theorem statement is left unchanged.

| Prover | Budget | Solved (n=50) |
|---|---|---|
| `heuristic_prover` tactic cascade (no LLM, deterministic, so pass@1 = pass@8) | 6 tactics, 0 tokens | **5 / 50 (10%)** |
| AIDE² inner loop (Gemini, 4 LLM steps per attempt, 8 attempts per problem) | not run yet | — |

The baseline solved only easy linear-arithmetic problems (`amc12b_2002_p2`, `mathd_algebra_141/160/176/400`). We have not run AIDE² yet: on the 8 GB development Mac one `import Mathlib` check took 624 s (it was memory-bound and paging). The run needs about 2,000 checks, which is roughly two weeks of wall time on that Mac. We need a machine with at least 16 GB of RAM before we can report AIDE² pass@k. Per-problem baseline results: `benchmarks/heuristic_minif2f.jsonl`.
