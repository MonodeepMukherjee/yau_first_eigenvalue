# Jacobian-matrix attack on Yau's first eigenvalue conjecture

**The conjecture is still open.** This is a numerical search for a counterexample, plus one exact
identity. The search found none. No literature search was done, so nothing here is claimed to be
new to the field. Everything is floating point on meshes of about 900 to 5,000 vertices.

![Where a push on the surface moves λ₁](../visuals_jacobian/hero_jacobian_sensitivity_preview.jpg)

## Setup

A surface in S³ is moved by a normal push φ, one number per mesh vertex. Two Jacobians drive
everything:

- **dH/dφ**, a sparse matrix: how mean curvature responds. At a minimal surface it is the Jacobi
  (stability) operator L = Δ + |A|² + 2.
- **dλ/dφ**, a vector per eigenvalue: how the spectrum responds.

Both are computed exactly, by complex steps on a coloured mesh. They match finite differences to
5e-10. A counterexample is an embedded surface with ‖H‖ = 0 and λ₁ < 2. The coordinate functions
always have eigenvalue 2 when H = 0, so it would need a *non-coordinate* mode below 2.

## Exact identity: first-order attacks cannot work

Let x_i be the coordinates, ν the unit normal, φ any push of a minimal surface, and δH = Lφ the
change in H. The derivative of the 4×4 coordinate eigenvalue block is

> D_ij(φ) = ½ ∫ (Lφ)(ν_i x_j + ν_j x_i)   (sign depends on the orientation of ν).

*Proof.* The metric changes by ∓2φA, which is trace-free since H = 0, so
D_ij = ±2∫φ A(∇x_i, ∇x_j). From Δx_j = −2x_j, Δν_i = −|A|²ν_i and ∇ν_i = −A∇x_i we get
L(ν_i x_j) = −2A(∇x_i, ∇x_j). Symmetrise and use that L is self-adjoint. ∎

Consequences:

1. **No free move.** If Lφ = 0 then D = 0. A push that keeps H = 0 to first order leaves the
   coordinate modes at 2.
2. **tr D = 0**, because Σν_i x_i = ⟨ν, x⟩ = 0. So if D ≠ 0, some coordinate mode falls below 2 to
   first order, for φ and for −φ. The price is δH ≠ 0.
3. **Exchange rate.** Per unit ‖δH‖ in L², a coordinate mode falls by at most
   max_a ‖ν_a x_a‖/∫x_a²: 0.28 for the Clifford torus and 0.34 for ξ₂,₁.

Numerical check: the two sides differ by 1.6%, 0.75%, 0.42% on ξ₂,₁ as the mesh is refined (n = 4, 6,
8), consistent with second-order convergence. D reaches 9 of the 10 symmetric directions on ξ₂,₁
(all but the trace) and 5 on the Clifford torus. The matrix also gives Morse index 7 and six
near-zero rotation modes on ξ₂,₁.

![Eigenmodes of the Jacobian matrix](../visuals_jacobian/modes_jacobian_eigenvectors_preview.jpg)

## Results

![Results dashboard](../visuals_jacobian/results_dashboard_preview.jpg)

### 1. Random restarts: always back to λ₁ = 2

Each surface was deformed at random 12 times (push up to 0.1–0.45), then driven to H = 0 by
Gauss–Newton with no symmetry imposed.

| Start | Reached ‖H‖ < 1e-3 | Lowest λ₁ at start | λ₁ at the end | Embedded |
|---|---|---|---|---|
| Clifford torus | 12 / 12 | 1.81 | 2.021–2.026 | all |
| ξ₂,₁ (genus 2) | 12 / 12 | 1.70 | 2.013–2.014 | all |
| ξ₃,₁ (genus 3) | 10 / 12 | 1.70 | 2.009–2.011 | all |
| ξ₂,₂ (genus 4) | 12 / 12 | 1.53 | 2.015 | all |

The excess over 2 is mesh error and shrinks on refinement. Most Clifford runs stall between 1e-6 and
6e-4 instead of reaching machine precision. Two ξ₃,₁ runs with the largest push did not converge.

### 2. Thin necks: one hit on ξ₃,₁, two mesh artifacts

Two parallel spheres joined by thin necks have small λ₁, so they are the most hostile start.

![From four necks to a minimal surface](../visuals_jacobian/flow_newton_to_lawson_preview.jpg)

- **4 necks of radius 0.2** (λ₁ = 1.30) converge in 8 steps to an embedded genus-3 surface with
  λ₁ = 1.994, or 1.997 after refinement. Its area, 22.84, is close to that of ξ₃,₁ (22.76 on a
  coarser mesh).
- **2 and 3 necks of radius 0.2** reached ‖H‖ = 8e-8 and 1.1e-6 with **λ₁ = 0.53 and 0.91**. Neither is a
  counterexample: both cross themselves, and neither survives refinement.
- The other 9 thin-neck runs (radius 0.025–0.1) did not converge, so they say nothing.

![Artifact audit](../visuals_jacobian/ghost_audit_preview.jpg)

**Audit.** Subdivide every triangle and solve again:

| Solution | ‖H‖ coarse | ‖H‖ after refining and re-solving | λ₁ | Verdict |
|---|---|---|---|---|
| 2 necks | 8e-8 | 9.6 | – | artifact |
| 3 necks | 1e-6 | 11.8 | – | artifact |
| 4 necks | 7e-14 | 6e-12 | 1.997 | real, embedded |
| Clifford restart (1) | 8e-14 | 8e-14 | 2.007 | real, embedded |
| ξ₂,₁ restarts (3) | ≤ 1e-12 | ≤ 1e-12 | 2.003–2.004 | real, embedded |
| Immersed τ₃,₁ | 4e-12 | 2e-12 | 0.746 | real, not embedded |

Lesson: a tiny ‖H‖ on one mesh is not evidence of a minimal surface.

### 3. Positive control

The immersed minimal torus τ₃,₁ really has λ₁ < 2. All 4 perturbed copies return to it with
λ₁ = 0.753. So the method can see a violation when there is one nearby.

### 4. Forcing a new mode down costs curvature

Continuation lowers the first non-coordinate eigenvalue while keeping ‖H‖ as small as it can.

| Surface | Mode at H = 0 | Lowest value reached on a good mesh | ‖H‖ there |
|---|---|---|---|
| Clifford torus | 4.1 | 2.76 | 2.8 |
| ξ₂,₁ | 3.06 | 2.38 | 4.9 |
| ξ₃,₁ | 2.74 | 2.35 | 2.9 |
| ξ₂,₂ | 4.4 | 2.27 | 3.1 |

"Good" means embedded with all angles above 5°. **No path reached 2 on a good mesh.** These are local
searches, so they give upper bounds on the cost near each surface, not a barrier. The ξ₂,₂ curve
is not even monotone, so better paths exist there.

## What this does and does not show

- **Shown exactly:** first-order motion through minimal surfaces cannot lower the coordinate modes.
- **Supported numerically:** no counterexample turned up near four Lawson surfaces or from thin necks.
- **Not shown:** anything about minimal surfaces far from these starts, other genera, higher
  dimensions, or a lower bound on ‖H‖. Thin necks with λ₁ = 0.29 have ‖H‖ = 1.5, and that falls as
  the necks shrink, so a uniform ‖H‖ barrier looks unlikely.
- **Next:** the identity is short algebra once Δx, Δν and ∇ν are given, so it is a good Lean target.

## Files and reproduction

8K images (7680×4320) are in [`visuals_jacobian/`](../visuals_jacobian). Seven coloured 3D models are in
[`visuals_jacobian/models/`](../visuals_jacobian/models) as `.glb`, with `.stl` copies that GitHub
previews. Raw numbers are in [`results_jacobian/`](../results_jacobian). Mesh files (`.npz`) are not
committed; `run.py` recreates them, and the renders need them.

```bash
cd scripts/jacobian_attack
python3 run.py identity 2 1 8
python3 run.py restart 2 1 6
python3 run.py frontier 2 1 8
python3 run.py doubling 4 0 3
python3 run.py control 3 1 9
python3 run.py audit doubling_4_0_n3 e1
python3 render.py charts
```

An earlier audit restarted from freshly built finer necks. None of those 10 runs converged, so
their files were dropped in favour of the direct audit above.
