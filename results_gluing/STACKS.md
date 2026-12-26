# Doublings and stacks: the order of the sheets protects Yau's bound

**Status.** This does not prove Yau's conjecture. λ₁ = 2 is already known for the doublings of Kapouleas–McGrath and,
in a preprint, for Pigazzini's stacks. New here are a single mechanism for both, checked in Lean at the level of the limit, and
a computation on actual doublings. Not peer reviewed.

![Stacks](../visuals_gluing/previews/11_stacks.jpg)

## The danger

[HIGH_GENUS.md](HIGH_GENUS.md) leaves out sheets that collapse onto the same torus. Take N + 1 nearly parallel copies of the
Clifford torus, joined by many tiny necks. A function that is constant on each sheet, with different constants, costs energy
only in the necks. If the necks are thin enough, its eigenvalue is below 2 and Yau's bound fails.

## The limit **[paper, at the level of matched asymptotics]**

Let h<sub>i</sub> be the height of sheet i over the torus and |T| the area of the torus. Let n necks of waist τ join the sheets i − 1 and i.

* **Heights.** A minimal sheet satisfies Δh + (2 + |A|²)h = 0 away from the necks, and 2 + |A|² = 4. Each neck contributes the
  flux 2πτ. Averaging gives L h = 4h, where L is the Laplacian of the path 0 – 1 – … – N with couplings
  c<sub>i</sub> = 2πτn / (|T| (h<sub>i</sub> − h<sub>i−1</sub>)).
* **Eigenfunctions.** Near a neck, a function with different values on the two sheets behaves like the height of the catenoid.
  So it feels the *same* couplings: −Δu + Lu = λu.

On the Fourier mode (p, q), −Δ is 2(p² + q²). The eigenvalues of the stack are therefore 2(p² + q²) + κ, with κ an eigenvalue of L. The
question is whether L has an eigenvalue between 0 and 2. Balancing says only that 4 is *one* of its eigenvalues.

## The theorem **[Lean]**

> `chain_gap`. If the sheets are ordered, h<sub>0</sub> < h<sub>1</sub> < … < h<sub>N</sub>, and L h = 4h, then 4 is the **smallest** nonzero
> eigenvalue of L.
>
> `stack_clifford`. The limit then has only the eigenvalues 0 and 2 below 4, and their eigenfunctions are the same on all sheets.
>
> `unordered_stack`. Without the order this is false. Three sheets at the heights 1, −2, 1 with couplings 4/3 are balanced, but
> (1, 0, −1) has the eigenvalue 4/3 < 2.

The proof is Barta's method on the partial sums H<sub>i</sub> = h<sub>0</sub> + … + h<sub>i</sub>: order and balance make all of them negative, so they serve
as a positive test function. The necks may differ in number and size from level to level, and N is arbitrary.

**This is where embeddedness enters.** Embedded sheets over a torus can be ordered by height. In the limit, that order is
exactly what separates λ₁ = 2 from a counterexample. The unordered example is a statement about the limit;
[UNORDERED.md](UNORDERED.md) computes immersed surfaces that realize it.

## Actual doublings **[numerics]**

I solved the minimal surface equation for doublings with m × m necks and computed the spectrum of the closed surface.
"Odd" is the first eigenvalue whose function has opposite signs on the two sheets.

| m | genus | waist, computed | waist, predicted | 2 (four times) | odd |
| :-: | :-: | :-: | :-: | :-: | :-: |
| 4 | 17 | 0.2088 | 0.1677 | 1.998 – 2.003 | 4.747 |
| 5 | 26 | 0.0701 | 0.0656 | 2.000 – 2.001 | 4.113 |
| 6 | 37 | 0.0237 | 0.0228 | 2.000 | 4.018 |
| 7 | 50 | 0.0071 | 0.0069 | 2.000 | 4.000 |
| 8 | 65 | 0.0019 | 0.0018 | 2.000 | 3.998 |

No surface has an eigenvalue strictly between 0 and 2 beyond the mesh error of about 0.003. The prediction is
τ = √2 m⁻¹ η(i)⁻² e<sup>−m²/4π</sup>, with η(i) = 0.7682. For m = 3 the solver did not converge from this starting
surface; I draw no conclusion from that. For three or more sheets only the limit was computed.

## Limits

* The passage from the stack to its limit is matched asymptotics, not a proof. For the known families, the cited papers
  contain proofs by other means.
* Other base surfaces: with 2 + |A|² not constant, L becomes a system of equations on the surface. The height is still a
  positive solution for two sheets, which gives the bound 2 for the odd modes by Barta's method, and 2 is attained for the
  equator, where |A| = 0. **[paper]** The case of more sheets is not treated.

## Sources

* N. Kapouleas, P. McGrath, [New minimal surface doublings of the Clifford torus and contributions to questions of Yau](https://arxiv.org/abs/2411.00613)
* A. Pigazzini, [Yau's conjecture for the stacked Clifford tori of Wiygul](https://arxiv.org/abs/2609.07423)

I read abstracts and summaries of these, not the full papers, so this mechanism may already appear there.

```bash
python3 numerics/doubling_yau.py
```

Lean: [`StackGap`](../YauFirstEigenvalue/Inequalities/StackGap.lean).
