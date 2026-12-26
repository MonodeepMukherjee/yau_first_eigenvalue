# Glued Clifford tori with many tunnels satisfy Yau's bound

**Status.** A conditional theorem about certain sequences of embedded minimal surfaces, not a proof of Yau's conjecture. The gap
of the limit is checked in Lean. The passage to the limit is proved below on paper, assuming three standard properties of
the surfaces. Not peer reviewed.

![Gap](../visuals_gluing/previews/10_gap.jpg)

## Statement

W<sub>k</sub> is the union of the k ≥ 2 Clifford tori {θ₂ − θ₁ ∈ (π/k)ℤ}. They cross along the circles C and C′. Let M<sub>l</sub> be
closed embedded minimal surfaces in S³ with these properties, for constants R, r₀, Λ that do not depend on l:

* **(G1)** Away from C ∪ C′, M<sub>l</sub> converges to W<sub>k</sub> in C¹, with multiplicity one.
* **(G2)** The part of M<sub>l</sub> at distance between R/l and r₀ from the circles consists of 2k sheets at each circle. Each is
  Λ-bi-Lipschitz to the corresponding strip {R/l ≤ t ≤ r₀} × S¹ of W<sub>k</sub>, by maps that agree with those of (G1).
* **(G3)** The part within distance R/l of a circle is a union of at most Λl pieces that overlap at most Λ times. Magnified by l,
  each piece is Λ-bi-Lipschitz to one of finitely many compact connected surfaces with Lipschitz boundary, and each piece touches
  all 2k sheets along arcs of length at least 1/Λ.

> **Theorem.** There is l₀ such that for l ≥ l₀ the first eigenvalue of M<sub>l</sub> is λ₁ = 2, and its eigenspace is spanned
> by the four coordinates. Moreover lim inf λ₅(M<sub>l</sub>) ≥ 4.

(G1)–(G3) describe tori whose circles of intersection are replaced by Karcher–Scherk towers. The abstract of Kapouleas and Wiygul
states convergence to W<sub>k</sub> and, after magnifying at the circles, to such a tower. I could not open the full paper, so
**I have not checked (G2) and (G3) against their construction.** For the Choe–Soret surfaces, whose construction is
different, I know of no published proof of these properties.

## Step 1. The limit has a gap **[Lean]**

A function on W<sub>k</sub> consists of functions on the 2k half-tori that agree on C and C′. Its eigenvalues λ₀ ≤ λ₁ ≤ … are defined
by the Dirichlet form on these functions.

* `clifford_gap`: an eigenvalue in (0, 4) equals 2 and lies in the sectors e<sup>±ix</sup>.
* `Mode.eq_coordinates`: there, the eigenfunctions are A cos y + B e<sup>±iφ</sup> sin y: restrictions of coordinates.

So the list begins 0, 2, 2, 2, 2, and λ₅(W<sub>k</sub>) ≥ 4. (Separation of variables is standard and not formalized.)

## Step 2. Eigenvalues cannot drop in the limit **[paper]**

**Claim.** λ<sub>j</sub>(W<sub>k</sub>) ≤ lim inf λ<sub>j</sub>(M<sub>l</sub>) for every j.

Pass to a subsequence that realizes the lim inf, and assume that it is finite. Let u₀, …, u<sub>j</sub> be orthonormal eigenfunctions
on M<sub>l</sub> for the eigenvalues up to λ<sub>j</sub>(M<sub>l</sub>). Let u be a combination of them with ∫u² = 1. Then ∫|∇u|² ≤ λ<sub>j</sub>(M<sub>l</sub>) ≤ E.
Below, c depends only on E, R, r₀, Λ and k.

*(a) No mass gathers at the circles.* Use (G2) and write a sheet as a strip with coordinates (t, x). For almost every x, by the
fundamental theorem of calculus,

    u(t, x)² ≤ c ∫ (u² + |∂_t u|²) dt',   integrated over R/l ≤ t' ≤ r₀.

Integrating over x gives ∫ u(t, x)² dx ≤ c for every t. Hence the part of the strip with t ≤ r has ∫u² ≤ cr. On a piece P of (G3)
the Poincaré inequality with boundary term, scaled by 1/l, says

    ∫_P u² ≤ c ( l⁻¹ ∫_{arcs of P} u² + l⁻² ∫_P |∇u|² ).

Summing over the pieces, the core has ∫u² ≤ c/l.

*(b) The sheets agree at the circles.* Let a, b be two sheets at one circle, and u<sub>a</sub>, u<sub>b</sub> the values of u at t = R/l. On a
connected piece P the traces differ from the mean of u by a multiple of the gradient, by the scaled trace and Poincaré
inequalities. So for the arcs of P

    ∫ |u_a − u_b|² dx ≤ c l⁻¹ ∫_P |∇u|².

The two arcs may be shifted against each other by at most c/l. A shift by h changes the trace of an H¹ function on a strip
in L² by at most c h^{1/2} times its H¹ norm, because traces lie in H^{1/2}. Therefore ‖u<sub>a</sub> − u<sub>b</sub>‖ ≤ c l^{−1/2} in L²(dx).
Finally ‖u(δ, ·) − u(R/l, ·)‖ ≤ (cδ)^{1/2} on each sheet, by Cauchy–Schwarz.

*(c) Limit.* By (G1), after passing to a subsequence, u₀, …, u<sub>j</sub> converge weakly in H¹ and strongly in L² on compact parts of W<sub>k</sub> away
from the circles. The limits lie in H¹ of each half-torus. By (b), letting l → ∞ and then δ → 0, their traces on C and C′ agree
for all sheets, so they are admissible on W<sub>k</sub>. By (a) no L² mass is lost, so they are still orthonormal. The Dirichlet
form is lower semicontinuous. So on their span, of dimension j + 1, it is at most lim inf λ<sub>j</sub>(M<sub>l</sub>) times the L² norm. The min-max principle
gives the claim. ∎

## Step 3. No room for a fifth low eigenvalue **[Lean]** `eventually_first_eigenvalue_eq_two`

By steps 1 and 2, lim inf λ₅(M<sub>l</sub>) ≥ 4, so λ₅(M<sub>l</sub>) > 2 for large l. The four coordinates are linearly independent on M<sub>l</sub> and have
eigenvalue 2. They occupy the positions 1 to 4 completely. An eigenvalue in (0, 2) would push one of them to position 5.
Hence λ₁ = 2, with the coordinates as its eigenspace. ∎

## What the argument shows

* **It is a stability principle.** The same proof works for any sequence with (G1)–(G3) over a balanced union W, as soon as W has λ₁ = 2 with
  multiplicity 4. Gluing counterexamples in the limit of many tunnels would need a limit W with λ₁ < 2, or with more than
  four eigenvalues ≤ 2. By Theorem 1 of the [gluing report](GLUING_REPORT.md), balanced half-tori rule out the first.
* **Embeddedness enters only through multiplicity one.** For doublings the sheets converge with multiplicity two, a fifth low
  function appears (+1 on one sheet, −1 on the other), and the neck size decides. That case needs a different
  argument: see [STACKS.md](STACKS.md).
* **It is not effective.** l₀ is not computed. The numerics suggest that l₀ = 1.

| l **[numerics]** | 1 | 2 | 3 | 4 | 5 | 6 | limit |
| :-- | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| λ₅, two tori | 4.616 | 4.024 | 4.007 | 4.003 | 4.002 | 4.001 | 4 |
| λ₅, three tori | 4.528 | 4.043 | 4.013 | | | | 4 |

These are the surfaces of kind A. The computed values at 2 lie between 1.998 and 2.0001; the deviations are mesh errors.

## Related work

* J. Choe, M. Soret, [New minimal surfaces in S³ desingularizing the Clifford tori](https://arxiv.org/abs/1304.3184)
* N. Kapouleas, D. Wiygul, [Minimal surfaces in the three-sphere by desingularizing intersecting Clifford tori](https://arxiv.org/abs/1701.05658)
* N. Kapouleas, P. McGrath, [New minimal surface doublings of the Clifford torus and contributions to questions of Yau](https://arxiv.org/abs/2411.00613)
* A. Pigazzini, [Yau's conjecture for the stacked Clifford tori of Wiygul](https://arxiv.org/abs/2609.07423): λ₁ = 2 for stacked tori with many necks, a neighbouring family, by a different argument

A short search found no statement of the theorem for desingularized tori. That is not a claim of novelty.

```bash
python3 numerics/high_genus.py
```
