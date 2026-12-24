# Arc survey: embedded profile arcs between two sides of the orbit triangle

**Status.** Numerical survey, no Lean theorem. Among the embedded arcs found, the smallest
`λ₁^inv / n` is 2.2857 (= 16/7), so no arc gives a counterexample to `λ₁ ≥ n`. The survey is not
exhaustive, and nothing here proves the conjecture.

## Method (`numerics/arc_survey.py`)

An arc of an invariant minimal hypersurface, for `m = (m₀, m₁, m₂)`, meets an octant side `r_j = 0`
orthogonally at both ends. A geodesic started orthogonally on side `i` at angle `t` never crosses a
side, since the term `m_j ν_j / r_j` repels it. Instead it reflects. Define

    μ(t) = min { r_j(τ) : τ > 0.2 is a local minimum of r_j, up to time 2.6 }.

`μ` is continuous and nonnegative, and its zeros are the arcs. The search evaluates `μ` on a grid of
120 angles per side. It refines every small grid point that is a local minimum within two steps,
by bounded minimisation over one grid step. A zero is accepted if `μ < 10⁻⁵`. The integrator and the
start offset `10⁻⁷` limit `μ` at an arc to about `10⁻⁶`, so `10⁻⁵` is the appropriate cut.
Each arc is checked for embeddedness (far pairs stay apart by more than `10⁻³`), and `λ₁^inv` is
computed by finite elements with natural ends and 800 elements.

Validation: for `m = (1,1,1)` the search reproduces the arc starts `0.04738`, `π/6`, `0.77826`,
`π/3`, `1.52342` of an earlier exploratory shooting search, with the same lengths.

## Results (`results_arcs/arc_survey.json`)

| m | n | arcs found | embedded | min λ₁^inv / n (embedded) |
| :-: | :-: | :-: | :-: | :-: |
| (1,1,1) | 4 | 9 | 9 | 2.5001 |
| (1,1,2) | 5 | 8 | 8 | 2.4000 |
| (1,2,3) | 7 | 6 | 5 | 2.2857 |
| (2,2,2) | 7 | 10 | 8 | 2.2857 |

The minimum ratios are converged. For the two `n = 7` arcs the ratio is 2.285733 at 800 elements and
2.285739 at 1600, against 16/7 = 2.285714. For the `(1,1,1)` arc at `π/6` it is 2.666668 at 800
elements against 8/3. The values 16/7 and 8/3 suggest exact closed forms, which I have not verified.

## Notes on the list

* Arcs related by the symmetries of `m` are listed separately. For `m = (1,1,1)` the list is the
  `S₃`-orbit of the arcs, with the same length and ratio.
* Some arcs have both ends on the same side (`i → i`). Those are valid arcs if embedded.
* The arcs marked not embedded have far-pair separation of about `10⁻¹²`. They retrace an arc, so
  they are not embedded and are excluded from the minimum. Their eigenvalues are not interpreted.
* For `m = (1,2,3)` the arc at `t = 1.1832` has `μ = 4.4·10⁻⁶`. Its ratio, 2.33, does not change the
  minimum, but its endpoint is less accurate than the others.

## Limits

* The grid has 120 angles per side. An arc whose `μ` dips below `10⁻⁵` only between grid points, far
  from any grid minimum, could still be missed, so the list is not complete.
* Only arcs with reflection time below 2.6 are found. Longer arcs are not searched.
* Closed curves are not surveyed here; the single-mirror survey covers part of that.
* The minima may be exact rational values, but this is a numerical observation.

## Reproduce

```bash
python3 numerics/arc_survey.py        # about 90 s, writes results_arcs/arc_survey.json
python3 -m pytest tests/test_arc_survey.py
```
