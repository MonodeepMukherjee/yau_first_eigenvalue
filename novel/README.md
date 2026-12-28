# Ten new routes at Yau's first eigenvalue conjecture (28 December 2026)

**The conjecture is still open.** Each route has its own `NOTES.md` (proofs, checks, what is not
established), `run.py`, `results.json` and a 3840×2160 `figure.png`. The proofs were written by AI
agents and have had no outside review. Only route 08 is checked in Lean. Much of the prior art is
cited from memory, as each note says.

| Route | Main finding | Status |
|---|---|---|
| [02 Large-n hypertori](02_hypertori_asymptotics/NOTES.md) | λ₁ = 2n−1 for every Carlotto–Schulz hypertorus, n ≥ 2 | Proof by hand, given Carlotto–Schulz's existence theorem and Lemma 3.1; re-derived once; no earlier proof found in a brief search |
| [03 Weighted Reilly](03_weighted_reilly/NOTES.md) | No pointwise weighted Reilly certificate gives more than n/2 | Proof by hand |
| [04 Immersed controls](04_immersed_controls/NOTES.md) | Otsuki tori have λ₁ < 4/q², so a proof of Yau must use embeddedness | Proof by hand; partly known |
| [05 Two-point principle](05_two_point/NOTES.md) | Lower bounds above 1 under a non-collapsing condition; cannot beat Choi–Wang for genus ≥ 4 | Proof by hand; may be vacuous for genus 2 and 3 |
| [07 Neck doublings](07_neck_doubling/NOTES.md) | Minimality tunes the sheet-antisymmetric mode to exactly 2 | Proved in a singular-limit model only |
| [08 Discrete Picone](08_lean_picone/NOTES.md) | Eigenfunctions below the mirror ground state are mirror-even | Lean, finite weighted graphs only |
| [09 Constraint atlas](09_constraint_atlas/NOTES.md) | A counterexample in S³ needs genus ≥ 2, bounded area and index ≥ 6; no genus ≥ 2 is excluded | Combines cited theorems |

Routes 01 (CMC homotopy), 06 (Hsiang hyperspheres) and 10 (phase field) were still running when
this page was written.

## Figures
| | |
|---|---|
| ![02](02_hypertori_asymptotics/figure.png) | ![03](03_weighted_reilly/figure.png) |
| ![04](04_immersed_controls/figure.png) | ![05](05_two_point/figure.png) |
| ![07](07_neck_doubling/figure.png) | ![08](08_lean_picone/figure.png) |
| ![09](09_constraint_atlas/figure.png) | |

Run any route with `.venv/bin/python novel/<route>/run.py`.
