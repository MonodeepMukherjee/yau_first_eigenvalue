# Single-mirror attack: closed curves with one exchange symmetry

**Status.** Numerical attack, no new Lean theorem. The Lean period argument needs two mirrors, and
with one mirror the question stays open. Within the family searched, every embedded closed curve
has `λ₁^inv / n` between 2.016 and 2.072. This is not a proof for the general conjecture.

## Setup

`m = (p, p, q)`. A closed curve that leaves the wall `r₀ = r₁` orthogonally and returns to it
orthogonally at time `T` is symmetric about both points, so its period is `L = 2T`. The only
symmetry imposed is the exchange `0 ↔ 1`. The search shoots from the wall over a grid of 60 angles
and refines each sign change of the return residual by bisection. Each curve is then checked for
closure, the mirror, embeddedness (far pairs stay at least `10⁻³` apart), and the first invariant
eigenvalue by the periodic finite-element method (1440 elements).

## Results (`numerics/single_mirror.py`, `results_single/single_mirror.json`)

| m | n | x | L | embedded | min separation | λ₁^inv / n |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| (1,1,1) | 4 | 0.252938 | 2.1776 | yes | 0.310 | 2.0724 |
| (1,1,2) | 5 | 0.425812 | 1.9566 | yes | 0.279 | 2.0494 |
| (1,1,3) | 6 | 0.542276 | 1.7908 | yes | 0.255 | 2.0388 |
| (1,1,4) | 7 | 0.628352 | 1.6609 | yes | 0.237 | 2.0322 |
| (1,1,6) | 9 | 0.749990 | 1.4682 | yes | 0.209 | 2.0242 |
| (1,1,10) | 13 | 0.896122 | 1.2245 | yes | 0.174 | 2.0163 |
| (2,2,1) | 6 | 0.198744 | 1.7919 | yes | 0.255 | 2.0397 |
| (2,2,3) | 8 | 0.446399 | 1.5574 | yes | 0.223 | 2.0293 |
| (2,2,4) | 9 | 0.525672 | 1.4698 | yes | 0.211 | 2.0250 |
| (3,3,1) | 8 | 0.169028 | 1.5571 | yes | 0.222 | 2.0278 |

Each row is one closed curve. Every curve in the table has mirror residual below `2·10⁻¹⁰`,
and its closure is below `10⁻⁹`. The minimum over embedded curves is `λ₁^inv/n = 2.016`.

## Excluded curves

Some roots give curves with far-pair separation near `10⁻¹²`. These are the same arc traversed
twice, along the parallel `r₂ = 1/2` from one side of the octant to another. They are not embedded
and are excluded. Their periodic eigenvalue is `0.1874 n` for every `m` in the sweep, which points
to an artefact of the double cover (odd modes on the doubled period) or of discretisation near the
turning points. I have not analysed this value, and it says nothing about embedded hypersurfaces.

## Limits

* Only curves that meet the wall `r₀ = r₁` orthogonally are found. A closed curve symmetric under
  `0 ↔ 1` with no fixed point, that is, one with `γ(s + L/2) = σ γ(s)`, is not searched.
* The 60-point grid could miss two roots closer together than about `0.03`.
* Only `m = (p, p, q)` with small `p` and `q` are tested, so this is not a complete survey.
* The eigenvalues are numerical. The embeddedness check is a sample test.

## Reproduce

```bash
python3 numerics/single_mirror.py          # about 80 s, writes results_single/single_mirror.json
python3 -m pytest tests/test_single_mirror.py
```
