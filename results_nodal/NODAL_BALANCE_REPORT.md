# Nodal balancing attack on Yau's first eigenvalue conjecture

**Status: the conjecture is not proved here.** The attack gives necessary conditions on the nodal
domains and the nodal set of any counterexample, and a short proof of one step of Choe–Soret.

## 1. The identity

x : Σⁿ → Sⁿ⁺¹ closed and minimal, −Δu = λu, N a component of {u > 0}. Green's identity with
−Δx = n x gives

    (n − λ) ∫_N u x + ∫_∂N |∂_ν u| x ds = 0.

For λ < n this is a *positive* measure on the closure of N with barycentre 0. Hence:

1. **Nodal domains surround the origin.** N lies in no closed hemisphere, and 0 is interior to
   conv x(N). This holds for immersed Σ too.
2. **The nodal set surrounds the origin if Σ is embedded.** By Ros' two-piece property every open
   hemisphere meets Σ in a connected set. By (1) that set meets {u > 0} and {u < 0}, so it meets
   Z = {u = 0}. Hence 0 is interior to conv x(Z).
3. **Every eigenfunction with λ < n is even under every reflection symmetry of an embedded Σ.** An
   odd one vanishes on the mirror, so a nodal domain stays on one side, against (1). This is the
   step of Choe–Soret (2009) that `ChoeSoretInvariance.lean` takes as a hypothesis, here for λ < n,
   without Courant's theorem or a fundamental domain.

(1) is equivalent in spirit to domain monotonicity: a domain inside a hemisphere has first
Dirichlet eigenvalue ≥ n. No literature search was made, so no claim of novelty.

## 2. Lean

`YauFirstEigenvalue/Inequalities/NodalBalance.lean`, standard axioms only.

| Theorem | Content |
| :-- | :-- |
| `zero_mem_interior_convexHull` | no half-space contains S ⇒ 0 ∈ int conv S |
| `NodalDomain.exists_neg`, `NodalDomain.zero_mem_interior` | (1) |
| `nodalSet_surrounds` | (2) |
| `odd_eigenfunction_false`, `eigenfunction_reflection_invariant` | (3) |

Named hypotheses: Green's identity on N with a positive boundary measure, N not inside a great
sphere (unique continuation), existence of a nodal domain for a nonzero eigenfunction, and in (2)
the two-piece property.

## 3. Numerics (n = 2)

depth(S) = min over unit v of max_S ⟨p, v⟩; it is positive iff 0 is interior to conv S.
No embedded surface with λ₁ < 2 is known, so λ < 2 is tested on immersed Lawson tori.

| Surface | lowest λ | min depth of a nodal domain, λ < 2 | depth of Z, λ < 2 (min … max) | most pieces cut by a hemisphere |
| :-- | --: | --: | --: | :-: |
| τ₃,₁ | 0.746 | 0.683 | 0.001 … 0.707 | 3 |
| τ₅,₁ | 0.415 | 0.364 | 0.003 … 0.706 | 5 |
| τ₅,₃ | 0.249 | 0.692 | 0.005 … 0.707 | 5 |
| τ₇,₃ | 0.159 | 0.572 | 0.004 … 0.707 | 7 |
| ξ₁,₁, ξ₁,₂, ξ₂,₂, ξ₁,₅, ξ₃,₃, ξ₂,₅ | 2 | no λ < 2 | no λ < 2 | 1 |

* (1) holds on every immersed torus: all 138 nodal domains tested surround the origin.
* **(2) fails on all four tori**, so embeddedness is really used. The lowest modes
  cos(jx + a)φ(y) vanish on great circles x = const, where the exact depth is 0 (the table shows
  mesh error), and a hemisphere that misses the circle cuts the torus into several pieces.
* Later surfaces show that the two-piece property is not sufficient: [ORDER.md](../results_gluing/ORDER.md).
* On embedded surfaces every one of 158 hemispheres per surface gave one piece. That is a sample.
* Control: for λ > 2 nodal domains may lie in a hemisphere, and 93 of 312 on the embedded
  surfaces do.
* The identity itself: relative residual up to 0.5% on the tori and up to 3% on the coarsest ξ
  meshes. For λ < 2 on the tori both terms vanish separately by symmetry, so there it is no real
  test. The meaningful checks are the λ > 2 domains, where each term is up to 44% of the total mass.

Floating-point results without rigorous bounds.

## 4. What is missing

(1)–(3) constrain a counterexample but do not exclude one. By (3) it suffices, on a surface with
reflection group G, to treat G-invariant u, but then the measure in §1 is often balanced by symmetry
alone and (1) says nothing new. Next step: use (2) quantitatively. Z must reach into *every*
hemisphere, which bounds its length from below; an upper bound for ∫_Z |∇u| in terms of λ that
beats this would give a contradiction.

## Reproduce

```bash
python3 numerics/nodal_balance.py && python3 -m pytest -q tests/test_nodal_balance.py
```
