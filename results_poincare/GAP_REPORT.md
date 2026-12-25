# Can the gap 168 of the Poincaré sphere bound λ₁ from below?

**Short answer.** Not through Reilly's formula: there the gap has the wrong sign **[Lean]**. A different gap
does work. If ν is the next eigenvalue of *coordinate-type sections* on Σ, then **λ₁(Σ/Γ) ≥ ν − 2**
(the inequality is **[Lean]**, its use on surfaces **[paper]**). On the three surfaces in the Poincaré sphere
this gives 80.1, 89.2 and 90.9, where λ₁ is 92.5, 97.7 and 104.1 **[numerical]**.

**What is missing.** ν was computed for each surface, not bounded in advance. No lower bound for λ₁ that uses
only 168 was found, and Yau's conjecture stays open.

![Gap transfer](../visuals_poincare/preview/p7_gap_transfer.jpg)
*8K: [p7_gap_transfer.png](../visuals_poincare/p7_gap_transfer.png)*

## 1. Why Reilly's formula cannot use 168

Let Σ be minimal and separating in a closed 3-manifold M = S³/Γ, and −Δu = λu on Σ. Extend u to f with
−Δf = κf on both sides. Put B = ∫f², D = ∫|∇f|² and T = ∫|∇²f + (κ/3) f g|² ≥ 0. Adding Reilly's formula for
the two sides cancels the curvature term and gives

    λ = 1 + κ(1 − κ/3) B / (D − κB) + T / (2(D − κB)).

The standard step is to drop T. What remains is large only if D/B is *small*. The gap says that D/B is
*large*: if ∫f = 0 over M, then D/B ≥ 168.

**Theorem [Lean, `reilly_cap`, `reilly_poincare`].** If D/B ≥ 168, the middle term is at most 0.0046 for every κ.

So at least λ − 1.0046 comes from the Hessian defect T. For comparison, D/B = 3 is the best case and gives
λ ≥ 2 in the limit κ → 3.

The condition ∫f = 0 holds for the surfaces here **[paper]**: f averaged over the reflection group extends
the average of u, which is 0 because the first eigenfunctions are not invariant (compare the lowest invariant
eigenvalue 386 or more in the [main report](POINCARE_REPORT.md)). If ∫f ≠ 0, the gap gives only
D/B ≥ 168 (1 − (∫f)²/(B·vol M)).

## 2. Gap transfer

A *coordinate-type section* is a map s: Σ̃ → ℝ⁴ on the lift with s(γp) = γ s(p). The position x is one. By
Takahashi it has eigenvalue 2.

**Theorem [Lean, `transfer`].** Let ν be a lower bound for the energy of the sections orthogonal to x and to Sx
for all skew S. Then every nonzero eigenvalue of Σ/Γ satisfies λ ≥ ν − n (here n = 2).

*Proof.* Take s = u x. Since |x| = 1, Σ xᵢ∇xᵢ = 0 and Σ|∇xᵢ|² = n, its energy is ∫|∇u|² + n∫u² = (λ + n)∫|s|².
It is orthogonal to x because ∫u = 0, and to Sx because ⟨x, Sx⟩ = 0. ∎

If Γ consists of left multiplications by quaternions that span ℍ (Q₈, 2T, 2I), the matrices that commute with
Γ are the right multiplications, which have the form c + S. So the sections removed are four copies of the
coordinates. The computation finds eigenvalue 2 exactly four times, so ν is the *next* eigenvalue.

Multiplying an eigenfunction by coordinates is a classical device (Payne–Pólya–Weinberger, Yang). I did not
check whether this use is new.

## 3. Numbers [numerical]

| Space | genus | ν | error estimate | bound ν − 2 | λ₁ | bound / λ₁ |
| :-- | --: | --: | --: | --: | --: | --: |
| S³/Q₈ | 3 | 8.49 | 0.01 | **6.49** | 13.45 | 48% |
| S³/Q₈ | 6 | 9.41 | 0.01 | **7.41** | 12.14 | 61% |
| S³/Q₈ | 8 | 8.96 | 0.01 | **6.96** | 14.31 | 49% |
| S³/2T | 4 | 21.23 | 0.01 | **19.23** | 29.83 | 64% |
| S³/2T | 5 | 20.96 | 0.05 | **18.96** | 24.30 | 78% |
| S³/2T | 8 | 21.37 | 0.02 | **19.37** | 30.58 | 63% |
| **S³/2I** | 6 | 82.15 | 0.10 | **80.15** | 92.51 | 87% |
| **S³/2I** | 15 | 91.15 | 0.66 | **89.15** | 97.71 | 91% |
| **S³/2I** | 20 | 92.87 | 0.06 | **90.87** | 104.08 | 87% |

ν comes from 8 × 8 and 16 × 16 grids per patch with h² extrapolation. The error estimate is the size of the last
correction. The lens-space surfaces are left out: a cyclic group does not span ℍ.

## 4. What this means for Yau's conjecture

* If a surface Σ̃ ⊂ S³ with such a symmetry group had λ₁(Σ̃/Γ) < 2, then ν < 4. So the invariant part of Yau's
  conjecture follows from **ν ≥ 4**. This is a sufficient condition, not a proof.
* In S³/2I itself the coordinate sector has the eigenvalues 3 and then 11·13 = 143, because degree 11 is the
  next one that contains coordinate-type sections. There, ν ≥ 4 holds with a lot of room.
* **Open step.** Pass from the ambient 143 to ν on Σ. Section 5 is an attempt.

## 5. Attempt: ν ≥ 4 from the gap 143

**Result: not proved.** The gap 143 and minimality alone cannot give it, and for embedded surfaces the
problem reduces to one inequality, which is open.

**A counterexample without embeddedness [paper].** Project a great sphere S² ⊂ S³ to S³/2I. This is an immersed
minimal surface in the same manifold, with the same gap 143. It is simply connected, so coordinate-type sections
are just maps S² → ℝ⁴. The constant maps are orthogonal to all x and Sx and have energy 0, so ν = 0. Any proof
must therefore use that Σ is embedded. (An embedded minimal Σ separates S³/2I, and by Frankel its fundamental
group maps onto 2I, so constant sections do not exist.)

**Exact reduction for embedded Σ.** Extend the section s by −ΔF = 3F on both sides and remove from F its
projection to the ambient coordinate sections. Those satisfy ∇²x = −x g, so they contribute nothing to
Reilly's identity **[paper]**. The rest, G, obeys the gap: ∫|∇G|² ≥ 143 ∫|G|². With B = ∫|G|², D = ∫|∇G|²,
H = ∫|∇²G|² (off Σ):

    2(ν − 1)(D − 3B) = H − 3B.

| Statement [Lean, `HessianGap`; identity and gap are hypotheses] | |
| :-- | :-- |
| ν ≥ 4 ⇔ H ≥ 6D − 15B | `four_le_iff` |
| H ≥ 6D is enough | `four_le_of_hessian` |
| ν ≥ 4 forces H ≥ 5.89 D, so nothing much weaker works | `hessian_of_four_le` |
| a section without a kink along Σ would satisfy H ≥ 141 D | `smooth_hessian` |

Unlike in §1, no condition such as ∫f = 0 is needed: the coordinate part drops out by itself.

**Assumption.** The extension F exists if 3 is not a Dirichlet eigenvalue of either side of Σ for
coordinate-type sections. This holds on the three computed surfaces **[numerical]**: the lowest Dirichlet
eigenvalues are 112 to 964 (Section 6). In general it is not proved here.

**The open inequality.** H ≥ 6D for sections whose normal derivative jumps across Σ. The factor 141 against 6
looks generous, but the jump is where all the difficulty sits: the gap says nothing about it, and on each side
of Σ alone there is no gap of 143. Since the reduction is an equivalence, this inequality is as hard as
ν ≥ 4 itself. The identity gives only ν ≥ 1 for free.

**Check [numerical].** `numerics/poincare_hessian.py` tests the identity on the equator of S³ for ν = 6, 12, 20
and 56, with all Hessian terms integrated directly. Both sides agree to all printed digits.

## 6. H/D on the three surfaces [numerical]

**Result: H/D is about 160, 179 and 181. The target is 6.** For these ν-eigensections the kink does not bring H/D
anywhere near the target; it even lies above 141, the bound for sections without a kink.

| genus | ν | D/B (gap: ≥ 143) | H/D from the identity | H/D fitted directly | difference | lowest Dirichlet eigenvalue, two sides |
| --: | --: | --: | --: | --: | --: | --: |
| 6 | 82.25 | 192.2 | **160.0** | 159.9 | 0.1% | 133, 323 |
| 15 | 91.81 | 234.0 | **179.3** | 198.5 | 11% | 125, 964 |
| 20 | 92.93 | 172.2 | **180.7** | 190.4 | 5% | 112, 827 |

All values are from the 16 × 16 grid without extrapolation, for one eigensection of the lowest level per surface.

* **From the identity:** H/D = 2(ν − 1) − (6ν − 9) B/D. Since B/D ≤ 1/143, H/D is within about 2% of 2(ν − 1) as
  soon as ν is known. So this column carries almost the same information as ν.
* **Fitted directly:** a test of the identity that does not use it. F is computed with tetrahedral elements, fitted
  on each chamber and side by exact local solutions of −Δf = 3f (degree 12), and differentiated.
* **How good the test is.** It confirms the identity well for genus 6. For genus 15 and 20 it is not converged:
  degrees 8, 10, 12 give 222, 200, 198 and 199, 191, 190, all above the identity, and at n = 8 the fits of degree 10
  and 12 are dominated by noise. The best values there (245 and 248, degree 8) are much further off than at n = 16.
* Simpler methods failed. Averaged vertex gradients gave 174 to 197 at n = 16 for a smooth section whose exact value
  is 141, so they were dropped.

**What this does not show.** These are three surfaces with ν far above 4, and H/D is then large automatically. The
numbers show no obstruction, but they are not a step towards a proof for every embedded surface.

## 7. Search for surfaces with small ν

**Result.** No surface with ν < 4 was found. The smallest computed value is **ν ≈ 5.16**, on the Lawson surface of
genus 361. So the large values in S³/2I are not typical, but the target 4 survived every case tried here.

![Small ν](../visuals_poincare/preview/p8_small_nu.jpg)
*8K: [p8_small_nu.png](../visuals_poincare/p8_small_nu.png)*

**Shortcut [paper].** If −1 ∈ Γ, the components of a coordinate-type section are odd functions on the lift. Hence
ν ≥ ν_odd, the next odd eigenvalue after the four coordinates. For Γ = Q₈ the two are equal: the characters give one
section for each odd eigenfunction. Here Γ consists of left (or right) quaternions that span ℍ. Every such group
that acts freely has even order and so contains −1. The shortcut reproduces the three Q₈ values of Section 3
(8.49, 9.41, 8.96).

**Lawson surfaces ξ(p−1, p−1) [numerical].** For even p a group Q₈ preserves them; the code finds it.

| p | 2 | 4 | 6 | 8 | 12 | 16 | 20 |
| :-- | --: | --: | --: | --: | --: | --: | --: |
| genus | 1 | 9 | 25 | 49 | 121 | 225 | 361 |
| ν | 10.00 | 5.71 | 5.56 | 5.42 | 5.27 | 5.20 | 5.16 |

The grids are 6 × 6 and 12 × 12 per patch with h² extrapolation. For p = 12 the grids 12 and 24 give 5.25, so the
error there is about 0.02. It is larger for p = 16 and 20, where the coordinate eigenvalue 2 comes out as 1.994 and
1.986. The last values fit ν ≈ 5 + 3/p. That ν tends to 5 is an observed trend, not a theorem.

**Unions of Clifford tori [numerical, for the union itself].** Clifford tori that contain the Hopf fibres lie over
great circles in S², and a union of them is a natural limit of embedded surfaces with thin handles along the common
circles. On such a union ν = 1 + μ², with μ from a quantum graph on the great circles. The scan covers 325
Q₈-invariant unions of at most four tori. The minimum is **5**, attained for example by two tori that meet along two
circles. Not every union in the scan is known to be a limit of embedded minimal surfaces.

**Doublings [heuristic].** For two nearly touching copies of a minimal surface joined by many small necks, balancing
suggests that functions of opposite sign on the two sheets see −Δ + |A|² + 2 in the limit. For the Clifford torus this
gives ν → 2 + 4 = 6, so nearly touching sheets do not push ν below 4 there either. On the three Q₈ surfaces of
Section 3 the same operator gives 15.8 or more. No doubled surface was computed.

**What remains open.** These are families with a lot of symmetry. The search does not cover all embedded surfaces, and
ν ≥ 4 is still unproved. It does show how strong an estimate can be: by these numbers, a universal bound much above 5 is false, so
a proof cannot rely on the large values seen in the Poincaré sphere.

## 8. Reproduce

```bash
python3 numerics/poincare_gap.py            # about 1 minute, needs surfaces.json
python3 numerics/poincare_kink.py           # Section 6, several minutes
python3 numerics/poincare_small_nu.py       # Section 7, about 30 s
python3 numerics/poincare_figures.py gap small
python3 -m unittest tests.test_poincare
bash scripts/verify_headline.sh
```

Lean: [`GapTransfer`](../YauFirstEigenvalue/Inequalities/GapTransfer.lean),
[`HessianGap`](../YauFirstEigenvalue/Inequalities/HessianGap.lean).
