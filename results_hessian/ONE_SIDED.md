# No universal constant on one side

**Status: a negative result.** [THICKNESS.md](THICKNESS.md) left open whether λ₁ ≥ 1 + c could be proved with one constant c > 0 for all embedded minimal
surfaces by looking at each side separately. It cannot. **This says nothing against Yau's conjecture**: on the surfaces used here λ₁ = 2, computed.

Notation: Ω is one side of Σ ⊂ S³, f is harmonic in Ω, T = ∫|∇²f|², W = ∫|∇f|².

![The doubled great sphere](../visuals_gluing/previews/17_doubled_sphere.jpg)

[8K version](../visuals_gluing/17_doubled_sphere_8k.png)

## 1. The reason

Let s be the signed distance to a great sphere S² ⊂ S³. The function

> **f = tan s**

is harmonic, and at every point |∇²f|² = 6 tan²s · |∇f|². So in every region Ω of the slab |s| ≤ ε

> **T ≤ 6 tan²ε · W.**

*Proof.* The level sets of s have principal curvatures ±tan s, both of the same sign. With f′ = 1/cos²s, the Hessian has the eigenvalues f″ = 2 tan s f′ and twice
−tan s f′. Their sum is 0 and the sum of their squares is 6 tan²s f′². ∎ In Sⁿ⁺¹ take f′ = 1/cosⁿs; the factor is n(n + 1).
**[Lean]** `hasDerivAt_profile`, `hessian_profile`, `thin_region`

Kapouleas ([part I](https://arxiv.org/abs/1409.0226), [part II](https://arxiv.org/abs/1707.08526)) constructed closed embedded minimal surfaces that look like two copies of a great
sphere joined by many small necks. They approach the great sphere, so the region between the two sheets lies in a slab with ε → 0. Hence:

> **There is no c > 0 with T ≥ cW for all harmonic f on one side of every embedded minimal surface in S³.**

**[Lean]** `no_universal_constant`, with the family of surfaces as a hypothesis. I read only summaries of the two papers, not the proofs.

## 2. The surfaces, computed **[numerics]**

I solved for these surfaces with Newton's method: m necks on a great circle and one at each pole, genus m + 1. In each case both sheets are graphs over the great sphere.

| m | genus | largest height ε | thinnest neck | T/W of tan s | smallest T/W between the sheets | on the other side | both sides |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| 4 | 5 | 0.331 | 0.170 | 0.184 | 0.170 | 1.53 | 1.97 |
| 6 | 7 | 0.247 | 0.093 | 0.097 | 0.095 | 1.55 | 1.97 |
| 8 | 9 | 0.199 | 0.058 | 0.060 | 0.062 | 1.60 | 1.98 |
| 10 | 11 | | | | 0.055 | 1.65 | 1.95 |
| 20 | 21 | 0.076 | 0.0091 | 0.0081 | | | |
| 40 | 41 | 0.024 | 0.0015 | 0.00079 | | | |
| 80 | 81 | 0.0046 | 0.00013 | 0.000027 | | | |

* tan s is almost the worst function: for m = 4 and 6 the true minimum is only 2 to 7% lower. (For m = 8 the span of 60 functions, on a coarser mesh, does not quite reach it.)
* **Both sides together the value stays near 2.** The necks pay for it: a function that is close to s between the sheets has to jump across every neck
  on the other side, and that costs Hessian there.
* The bound of THICKNESS.md is T/W ≥ 1/(3(1 + Λ²)). With Λ ≈ 1/(neck radius), the values here are 0.20 to 0.24 times (log Λ)⁴/Λ² for m from 20 to 80. **So, by these numbers, the power Λ⁻² cannot be improved
  on one side**, at most the logarithms and the constant.

## 3. Only great spheres are dangerous for thin regions

On a thin slab over a minimal surface M, T/W → 0 forces ∇f to be nearly parallel along M. A parallel field V of S³ along M satisfies ⟨Y, V⟩X = ⟨X, V⟩Y for tangent X, Y (curvature 1), so V
is normal to M, and then ∇V = 0 says that M is totally geodesic. This is a heuristic to leading order, not a theorem about all regions.

For the doubled Clifford torus the limit can be computed: the smallest T/W on the thin slab is **6 − 3√2 = 1.757**. Computed on the surfaces: 1.53 for 4 × 4 necks and 1.61 for 5 × 5.

## 4. The doubled great sphere is the tightest case so far

The mode that is odd in x₃ and in x₄ has eigenvalue μ(m) = the first Dirichlet eigenvalue of {x₃ > 0, x₄ > 0} on Σ. It is **larger than 2** for every m, because {x₄ > 0} is
larger and has first eigenvalue 2, with eigenfunction x₄. But the margin closes:

| m | 4 | 8 | 12 | 20 | 40 | 80 |
| :-- | :-: | :-: | :-: | :-: | :-: | :-: |
| μ(m) | 3.90 | 3.21 | 2.98 | 2.77 | 2.56 | 2.41 |

So an eigenvalue other than the coordinates' appears to tend to 2. If it does, a proof has very little room here: two different eigenvalues have to be told apart at 2.

## 5. What this means for a proof

* Reilly's formula side by side, with any geometric input that is uniform over embedded surfaces, gives λ₁ ≥ 1 and nothing better.
* A universal gain has to couple the two sides through the continuity of f across Σ. The natural question is now: **is there c > 0 with T₁ + T₂ ≥ c (W₁ + W₂) for every f that is
  continuous on S³ and harmonic off Σ?** All surfaces computed so far have about 2. I do not have an argument for any c > 0.

## 6. Limits

* The existence of the surfaces for m → ∞ is Kapouleas's theorem; the computed ones are numerical solutions without error bounds.
* The minima are taken over spans of 60 eigenfunctions. The values for both sides move by up to 0.03 with the mesh.
* I found no reference for this observation, but searched only briefly. It may be known.

```bash
python3 numerics/doubled_sphere.py && python3 numerics/doubled_figures.py
```

## 7. Both sides together, more necks **[numerics]**

`numerics/doubled_both.py` computes the smallest T₁ + T₂ over W₁ + W₂ on both sides together, with 60 eigenfunctions, on meshes with 8 points per neck radius.
Checks: 12 necks with 100 eigenfunctions and 12 points per radius gives 1.915 (1.916 with 8 points); 16 necks gives 1.845 with 12 points and 1.844 with 100 eigenfunctions.

| necks m | 4 | 6 | 8 | 10 | 12 | 14 | 16 |
| :-- | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| both sides | 1.979 | 1.978 | 1.979 | 1.950 | 1.916 | 1.882 | 1.848 |

The value falls steadily, by about 0.03 per two extra necks. The computed values are upper bounds for the true minimum. Whether it tends to 0 or to a positive limit, the numbers
here cannot say: the decline is too slow to extrapolate with confidence. So the two-sided route is **not** ruled out, and it is no longer obviously safe either.

Continued to 40 necks (same method, 8 points per radius, 60 eigenfunctions; `numerics/doubled_both.py` for m ≤ 16, the rest by the same call):

| necks m | 20 | 24 | 28 | 32 | 36 | 40 |
| :-- | :-: | :-: | :-: | :-: | :-: | :-: |
| both sides | 1.788 | 1.741 | 1.702 | 1.669 | 1.641 | 1.623 |

The decrements shrink slowly: 0.044, 0.038, 0.033, 0.028, 0.018 per four necks, and the one-sided value on the other side of the sphere grows (0.85 at 40 necks), so the picture is not simply "one side goes to 0". Least-squares fits to the m = 20 to 40 values: a + b/m gives a limit 1.46, a + b/m² gives 1.58, a + b/log m gives 0.90, and a + b log m gives a value that falls below 0 at m ≈ 10⁴ (its slope is −0.24 per unit of log m). Each form fits these six points about equally well, so the data cannot tell a positive limit from a limit at 0. The question stays open. This is the strongest evidence so far that a two-sided bound is not simply false, but it is not a proof either.

## 8. Correction: the two-sided values are not converged

Section 7 said the decline with m was "not an artefact" because 12 and 16 necks agreed at K = 60 and K = 100. That check was too weak. At 24 necks (8 points per radius):

| eigenfunctions K | 60 | 120 | 200 |
| :-- | :-: | :-: | :-: |
| both sides | 1.741 | 1.720 | 1.681 |

The value is still falling at K = 200, so the true minimum is lower than any value in Sections 7 and 8, and its size is unknown. The decline with m is not established, and the fits in Section 8 do not show a limit. The two-sided question is open, and the numbers in the table of Section 7 are only upper bounds that depend on K.

**Heuristic that a converged computation should test.** The necks shrink like exp(−c·m), so their capacity goes to 0 and the two sheets should decouple. If so, the two-sided minimum should tend to the value for two separate doubled spheres, not to 0. This is a plausibility argument, not a proof, and it must be checked against converged numbers.

## 9. Converged values, 24 to 40 necks

Eigenfunction count K, with 8 points per radius:

| necks m | 24 | 32 | 40 |
| :-- | :-: | :-: | :-: |
| K = 60 | 1.741 | 1.669 | 1.623 |
| K = 200 | 1.681 | 1.534 | 1.443 |
| K = 300 | 1.681 | fails | — |

* At 24 necks the value is converged: K = 200 and K = 300 agree to 0.0007.
* At 32 and 40 necks, K = 200 is the best available. The K = 300 run at 32 necks failed because the Gram matrix of the basis became numerically singular (not positive definite), so there is no check of convergence there. At 24 necks, K = 200 was already converged.
* The value still falls with m: 1.681, 1.534, 1.443 at K = 200. The K = 60 values in Section 8 were badly off, so none of the earlier fits stand.

So the two-sided minimum keeps decreasing across the range computed, and it is not yet clear whether it levels off. The question is open.

## 10. 32 and 40 necks, larger eigenfunction counts

The generalised eigenproblem now drops numerically null directions of the Gram matrix (`geneig` in `numerics/thickness_bound.py`).
It reproduces all earlier values; the K = 200 value at 32 necks is unchanged to 10⁻⁹.

| necks m | K = 200 | K = 300 | K = 400 |
| :-- | :-: | :-: | :-: |
| 32 | 1.5341 | 1.5258 | — |
| 40 | 1.4434 | 1.4226 | not finished |

* At 32 necks the change from K = 200 to K = 300 is 0.008: the value is nearly converged, but not certified.
* At 40 necks the change is 0.021, so K = 300 is not converged. The K = 400 run was killed by the machine running out of memory, which shares its limit with other jobs.
* The value still falls with m: 1.526 at 32 necks, 1.423 at 40, both with K = 300.

The value is still falling with m across the range computed. Whether it levels off is open, and the remaining runs need more memory or fewer workers at once.

Retry: 40 necks with K = 400 and two workers was again killed for lack of memory. The dense matrices of size (vertices × K) and the boundary-integral arrays in `flux` and `single_layer` need several gigabytes at this size. Reaching K = 400 at 40 necks needs a memory-lean rewrite of those kernels, not just fewer workers.

Kernel change: `flux` (in `numerics/thickness_bound.py`) and `rows_at` (in `numerics/hessian_resonance.py`) now process 8 base vertices per block instead of 64. The value at 24 necks, K = 60, is unchanged (1.7406). The K = 400 run at 40 necks was still killed for lack of memory after this change. The peak is then in the dense (vertices × K) arrays of `sides` and `flux`, which were not measured, so the next step is to measure that peak before changing anything else.

## 11. Memory peak and the 40-neck run at K = 400

Measured peak memory (resident, sampled every two seconds) for 40 necks:

| K | 300 | 400 |
| :-- | :-: | :-: |
| peak, before the change | 10.6 GB | not run (killed) |
| peak, after the change | 3.8 GB | 5.8 GB |
| both sides | 1.4226 | 1.399 |

The large peak came from one `einsum` over all triangles at once, which is now summed in blocks of 20 000 triangles (`numerics/thickness_bound.py`). The value is unchanged to 10⁻⁹ at 24 necks, K = 60.

**The 40-neck values are not converged.** Going from K = 200 to 300 lowers the value by 0.020, and from 300 to 400 by 0.024. The decrement does not shrink, so more eigenfunctions keep lowering it. At 24 necks the value was converged (K = 200 and 300 agree to 0.0007). Whatever the converged value at 40 necks is, it is below 1.40.
