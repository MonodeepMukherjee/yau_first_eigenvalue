# A geometric lower bound for T/W

**Status: this does not prove Yau's conjecture.** It gives an explicit improvement of Choi and Wang's bound λ₁ ≥ 1 that uses only the
curvature of the surface, and it shows how far any argument of this kind can go. The one-variable core is proved in Lean, the geometric steps are
proved on paper below. Nobody else has checked the proof yet.

> **Theorem.** Let Σ ⊂ S³ be closed, embedded and minimal, not a great sphere, with principal curvatures at most Λ in absolute value. Then
>
> **λ₁(Σ) ≥ 1 + 1 / (6 (1 + Λ²)).**

![Lower bounds](../visuals_gluing/previews/16_thickness.jpg)

[8K version](../visuals_gluing/16_thickness_8k.png)

## 1. Proof

Σ cuts S³ into two regions. Let Ω be one of them, f harmonic in Ω and smooth up to Σ, h = |∇f|, t = |∇²f|, T = ∫t², W = ∫h², and d the distance to Σ.
Put L² = 1 + Λ². **Claim: T ≥ W / (3L²).**

**(a) Two pointwise facts.** Bochner's formula with Ric = 2 is ½Δh² = t² + 2h². Kato's inequality is t² ≥ (3/2)|∇h|². **[Lean]** `kato`

**(b) An inequality without boundary terms.** Let ψ ≥ 0 be Lipschitz with ψ = 0 on Σ. Multiply Bochner by ψ and integrate by parts:

    ∫ ψ (t² + 2h²) + h⟨∇h, ∇ψ⟩ = 0.     Add this to T and use Kato:
    T ≥ ∫ (3/2)(1 + ψ)|∇h|² + h⟨∇h, ∇ψ⟩ + 2ψh².

No eigenvalue enters, and neither does the sign of the second fundamental form. (With the cutoff ψ ~ d² this gives the simple form T ≥ (3/2)∫ d²|∇f|².)

**(c) Normal segments.** Σ is embedded and minimal, so normal segments of length less than ρ = arccot Λ do not meet: at a first contact two sheets
would be joined by a locally shortest segment orthogonal to both, and its second variation, summed over two parallel fields, is −∫Ric < 0
because H = 0. So Ω is, up to a null set, a union of normal segments {0 ≤ s < c(p)} with c(p) ≥ ρ ≥ 1/L, on which d = s. The volume factor is

    J = (cos s − k sin s)(cos s + k sin s) = 1 − (1 + k²) sin² s,     k ≤ Λ the principal curvature at p.

**(d) The choice of ψ.** With x = Ls let ψ = (6/5)(x − x²/2)/L² for x ≤ 1, and constant for x ≥ 1. Where x ≥ 1, the integrand in (b) is at least
2ψh² = (6/5)h²/L², more than needed. For x ≤ 1 drop the tangential part of ∇h. What remains, on each segment, is

    ∫₀¹ J [ (3/2)L²h_x² + (6/5)(1 − x) h h_x + (6/5)(2x − x²) h²/L² ] dx  ≥  (1/(3L²)) ∫₀¹ J h² dx.

(h may fail to be differentiable where ∇f = 0. Use h_δ = √(h² + δ²) there: it is smooth, h_δ∇h_δ = h∇h and |∇h_δ| ≤ |∇h|; then let δ → 0.)

**[Lean]** `segment_bound`, for 1/L² ≤ 1/2, and `weight_sin`: J satisfies its hypotheses. *Idea:* add the total derivative (Qh²)′ with Q′ = (φ + δ)J, where
φ = 1/3 − (6/5)(2x − x²) + (γ²/6)(1 − x)², γ = 31/15. φ decreases and ∫φ(1 − x²) = −19/4500 < 0. Since J/(1 − x²) is nondecreasing, ∫φJ ≤ 0 too.
Choose δ ≥ 0 with ∫(φ + δ)J = 0. Then 0 ≤ Q ≤ (13/15)(1 − x)J, and the integrand is a nonnegative quadratic form.

**(e) Λ ≥ 1.** Σ is not a great sphere, so it has positive genus (Almgren). By Gauss–Bonnet ∫(1 − k²) ≤ 0, so k ≥ 1 somewhere and L² ≥ 2.

**(f) Conclusion.** Let u be a first eigenfunction and f its harmonic extension to both sides. Reilly's formula on both sides gives (2λ₁ − 2)(W₁ + W₂) = T₁ + T₂. The claim on
each side gives the theorem. **[Lean]** `one_add_le` ∎

Embeddedness is used twice: in (c), and in (f), where the crossing term X of [CROSSING.md](../results_gluing/CROSSING.md) is 0.

## 2. Checks **[numerics]**

* **The inequality T ≥ (3/2)∫d²|∇f|²** holds for nine harmonic functions on the solid Clifford torus, with factors from 5.6 to 7,600 to spare.
* **The constant.** With the ψ of the proof, the best constant in T ≥ cW/L² on all admissible segments is 0.55 to 0.61. The proof gives 1/3.
* **The best ψ.** Optimizing ψ(d) by its size gives T ≥ B(Λ)W with B(Λ)·(1 + Λ²) between 1.01 and 1.36. For Λ → ∞ the optimal ψ can be computed by hand; the constant
  tends to 1.0118. So the method would give about λ₁ ≥ 1 + 1/(2(1 + Λ²)). This better constant is numerical, not proved.

## 3. Comparison

| lower bound for λ₁ − 1 | Λ = 1 | Λ = 5 | large Λ |
| :-- | :-: | :-: | :-: |
| **this theorem** | 0.083 | 0.0064 | 1/(6Λ²) |
| same method, best constant (numerical) | 0.29 | 0.020 | 1/(2Λ²) |
| Yu, 2026 | 0.0099 | 0.00071 | 1/(54Λ²) |
| [earlier in this repository](../ten_models/README.md) | 0.0013 | 0.00010 | 1/(384Λ²) |

Yu's bound ([arXiv:2606.10962](https://arxiv.org/abs/2606.10962)) is λ₁ ≥ n/2 + n²/(27(√(|A|² + 2n) + |A|)²), with |A|² = 2Λ² here. **I know it only from a search
result; the paper could not be opened from here.** So the order 1/Λ² is not new, and the comparison of constants must be checked against the text. The first explicit bound is due to Duncan,
Sire and Spruck ([arXiv:2308.12235](https://arxiv.org/abs/2308.12235)), with 1/|A|⁶; I know that one from its abstract. A further preprint
([arXiv:2603.20890](https://arxiv.org/abs/2603.20890)) announces another bound, which I could not read or compare. I do not know whether step (b) is new.

## 4. How far this can go

I computed the true minimum of T/W over all harmonic functions on **one side** of Lawson's surfaces.

| surface | Λ (mesh) | min T/W on one side | bound for λ₁ this could give at best | min T/W, both sides |
| :-- | :-: | :-: | :-: | :-: |
| ξ<sub>1,1</sub> (exact: 0.812) | 1.0 | 0.814 | 1.41 | 2.00 |
| ξ<sub>1,2</sub> | 2.4 | 0.62 | 1.31 | 2.00 |
| ξ<sub>1,5</sub> | 6 to 7 | 0.60 | 1.30 | 1.95 |
| ξ<sub>1,9</sub> | 12 to 15 | 0.62 | 1.31 | 1.90 |
| ξ<sub>2,2</sub> | 2.2 | 1.49 | 1.74 | 2.00 |
| ξ<sub>3,3</sub> | 3.5 | 1.68 | 1.84 | 2.00 |

* **One side is never enough.** An inequality T ≥ κW for all harmonic functions on one region has κ < 2 on each of these surfaces. No such inequality
  can prove λ₁ = 2, whatever geometry goes into it. Coordinates already show κ ≤ 2 in general (`one_sided_constant_le`).
* **Thickness does not track T/W.** Along ξ<sub>1,k</sub> the bound falls like 1/Λ², but the true one-sided value stays near 0.6. So a bound that does
  not depend on Λ may exist on one side: λ₁ ≥ 1 + c with a universal c > 0. That would be a real step, and these data do not exclude it. They cover only six surfaces.

## 5. Limits

* The proof is new here and has been checked only by me: the core in Lean, the rest on paper.
* The one-sided values are upper bounds in spans of 60 to 80 functions, without error bounds. They change by up to 10% between meshes. The largest curvature of ξ<sub>1,5</sub> and
  ξ<sub>1,9</sub> is not resolved.

```bash
python3 numerics/thickness_bound.py && python3 numerics/thickness_figures.py
```
