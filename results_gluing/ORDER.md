# What replaces the order of the sheets?

**Status: not answered, and Yau's conjecture is not proved.** For stacks, "order" is weakened to a much simpler condition, in Lean.
For general embedded surfaces, the two natural candidates are ruled out by computed examples. The examples are
numerical, not certified.

## 1. For stacks: one sign change is enough **[Lean, for the limit model]**

[STACKS.md](STACKS.md) needs a chain of sheets with increasing heights. `network_gap` in
[`SheetNetwork`](../YauFirstEigenvalue/Inequalities/SheetNetwork.lean) allows any finite network of sheets:

> Let c<sub>ij</sub> ≥ 0 be the couplings and h<sub>i</sub> ≠ 0 the heights, balanced: Σ<sub>j</sub> c<sub>ij</sub>(h<sub>i</sub> − h<sub>j</sub>) = κh<sub>i</sub>. If h changes sign
> across **at most one** junction, then κ is the smallest nonzero eigenvalue of the network.

Over the Clifford torus κ = 4, so nothing lies between 0 and 2. The reason is one identity (`ground_state`), with u = h·w:

    energy(u) − κ Σ u² = ½ Σ c_ij h_i h_j (w_i − w_j)².

Only junctions between opposite signs contribute negatively. One such junction gives one negative direction, and the
constants use it up. In the out-of-order example 1, −2, 1 there are two such junctions, and the second one is the
eigenvalue 4/3.

In words: **the torus cuts the stack at a single junction, into one part above and one part below.** The order within each part does
not matter. A sheet at height exactly 0 is not covered.

## 2. Candidate: every great sphere cuts M into two pieces

This is a theorem of Ros for embedded minimal surfaces, and earlier attacks here used it as *the* consequence of embeddedness. All
immersed surfaces tested so far violated it. The surfaces of [UNORDERED.md](UNORDERED.md) do not. **[numerics]**

| Surface | embedded | λ₁ | most pieces on one side of a great sphere | pieces of M off the Clifford torus |
| :-- | :-: | :-: | :-: | :-: |
| Lawson ξ<sub>2,1</sub> | yes | 2 | 1 | 4 + 1 |
| Lawson ξ<sub>2,2</sub> | yes | 2 | 1 | 1 + 6 |
| glued tori, genus 9 | yes | 2 | 1 | 1 + 1 |
| doublings, genus 26 and 37 | yes | 2 | 1 | 1 + 1 |
| **out of order, genus 31** | no | **0.940** | **1** | 1 + 2 |
| **out of order, genus 49** | no | **1.146** | **1** | 1 + 2 |
| **out of order, genus 81** | no | **1.228** | **1** | 1 + 2 |
| Lawson's torus τ<sub>3,1</sub> | no | 0.746 | 3 | 1 + 1 |
| Lawson's torus τ<sub>5,3</sub> | no | 0.249 | 5 | 1 + 1 |

So, up to sampling, **the two-piece property does not imply λ₁ = 2**, even for smooth closed minimal surfaces in S³. If that holds for all
great spheres, a proof of Yau's conjecture cannot use embeddedness only through this property.

The surfaces of genus 49 and 81 also satisfy λ₁ ≥ 1, the Choi–Wang bound for embedded surfaces. So the two properties
together are not enough either.

*How it was checked.* 984 great spheres per surface: 250 random ones, 250 aimed at the highest points of possible small extra pieces,
and 484 symmetric ones. The symmetric ones matter: the tori τ<sub>m,k</sub> fall apart only for special directions, and a first run
without them missed this. A sample cannot exclude that some other great sphere cuts off a further piece.

## 3. Candidate: the Clifford torus cuts M into two pieces

This is section 1 read literally, and it separates stacks in order from stacks out of order. For general surfaces it fails both ways:

* it is **not necessary**: ξ<sub>2,1</sub> and ξ<sub>2,2</sub> are cut into 5 and 7 pieces and have λ₁ = 2;
* it is **not sufficient**: τ<sub>3,1</sub> and τ<sub>5,3</sub> are cut into 2 pieces and have λ₁ < 2.

## 4. What is left

Whatever replaces order must fail for the out-of-order surfaces. That excludes everything which only sees how M is cut by great
spheres, together with minimality and balance. These surfaces are a cheap test for any future idea: compute it on them first.

What does tell them apart is that their two crossing sheets lie on no boundary: M does not bound a region on each side. Proofs
that use the regions themselves, such as Reilly's formula in Choi and Wang's proof, are not excluded by this test. The
attempts here in that direction ([Hessian](../results_hessian/HESSIAN_ATTACK_REPORT.md),
[Dirichlet-to-Neumann](../results_dtn/DTN_ATTACK_REPORT.md)) reach other obstacles. [CROSSING.md](CROSSING.md) runs them on these surfaces.

```bash
python3 numerics/two_piece.py
```

Sources: A. Ros, *A two-piece property for compact minimal surfaces in a three-sphere* (1995); H. Choi, A. Wang, *A first eigenvalue
estimate for minimal hypersurfaces* (1983). Both are cited from memory of the statements, not reread.
