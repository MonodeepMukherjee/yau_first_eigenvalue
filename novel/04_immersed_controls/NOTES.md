# 04 Immersed controls: what must embeddedness be doing?

**Setup.** S¹-invariant minimal torus: orbit radius w(t), t = profile arclength, metric dt² + w² dα², c = Clairaut constant. From φ'² = 1 − 4c²/sin²2φ, w = cos φ: **w² = (1 + k cos 2t)/2, k = √(1−4c²)**, period exactly π, and θ' = c/(w(1−w²)). O_{p/q} (1/2 < p/q < 1/√2) closes after q periods (length qπ) and p turns. Coordinates: w cos α, w sin α, √(1−w²) cos θ, √(1−w²) sin θ, all with eigenvalue 2.

**Theorem A (PROVED).** For Σ = O_{p/q}, N(2) = #{eigenvalues < 2, counting 0}:
1. Its singular set is exactly q(p−1) circles of double points; no point has multiplicity > 2.
2. N(2) = 2p−1 and 2 has multiplicity 4. So #double circles = q·(N(2)−1)/2.
3. 4π²/(q²s²·max w²) ≤ λ₁ ≤ 4π²/(q² s a) < **4/q²**, with a = ∫₀^π w dt, s = ∫₀^π dt/w. So λ₁ < 4/q² < 2/p² = 8/(N(2)+1)², and λ₁ ≤ 4/9 on the whole family.

*Proof.* (1) θ is strictly monotone and w is even and strictly monotone on half periods. Points t ≠ t' coincide iff w(t)=w(t') and θ(t)−θ(t') ∈ 2πZ, so t' ≡ −t mod π (t' ≡ t would need p/q·j ∈ Z). Each offset 2πi, i=1..p−1, gives 2q ordered solutions; each double point is counted twice: q(p−1). A level of w is taken at only two phases, so multiplicity ≤ 2.
(2) In angular mode l the operator is −(wu')'/w + l²u/w². For l=1, w>0 solves it with eigenvalue 2, so it is the ground state: modes l≥1 give nothing below 2, l=1 gives 2 exactly twice, l≥2 lie above 2. For l=0, √(1−w²)cos θ and √(1−w²)sin θ have eigenvalue 2 and exactly 2p zeros; in a periodic Sturm–Liouville problem the functions with 2p zeros are exactly numbers 2p−1 and 2p. Hence N(2)=2p−1.
(3) Let σ = ∫dt/w, f = exp(2πiσ/(qs)). Shift by one period multiplies f by e^{2πi/q} ≠ 1, so ∫fw = 0, and ∫w|f'|²/∫w|f|² = (2π/qs)²·qs/(qa) = 4π²/(q²sa); Re f or Im f does at least as well. Cauchy–Schwarz: sa > π² since w is not constant. Lower bound: in σ the l=0 problem is −u'' = λw²u on a circle of length qs with w² ≤ max w²; l≥1 gives ≥ 2. ∎

**Theorem B (PROVED, given the cited theorems).** Let a closed orientable genus-γ surface be minimally immersed in S³ with a point of multiplicity m. Then λ₁ ≤ 2⌊(γ+3)/2⌋/m, and for tori λ₁ ≤ 2π/(√3 m). So **every minimal torus with a double point has λ₁ ≤ π/√3 = 1.8138 < 2**.
*Proof.* Li–Yau: ∫(1+H²) ≥ 4πm, so Area ≥ 4πm. Yang–Yau (with the El Soufi–Ilias constant): λ₁·Area ≤ 8π⌊(γ+3)/2⌋; Nadirashvili for tori: λ₁·Area ≤ 8π²/√3. Divide. ∎ (All three from memory.) The bound gives < 2 at double points for γ ≤ 1, only ≤ 2 for γ = 2, and nothing for γ ≥ 3.

**Lawson tori** τ_{m,k}, m,k odd coprime: (e^{imx}cos y, e^{ikx}sin y), (x,y)~(x+π,y+π). PROVED: the self-intersection set is just two great circles, of multiplicity m and k (elsewhere e^{imδ}=±1, e^{ikδ}=±1 force δ ∈ πZ, which is the quotient). |A|² max = 2 max(m,k)²/min(m,k)². Theorem B then gives λ₁ ≤ 2π/(√3 max(m,k)). Mixed-parity τ_{m,k} are Klein bottles and were not computed.

**Numbers (NUMERICAL).**
| torus | λ₁ | upper bound A3 / B | N(2) | area | double circles / multiplicity | max abs(A)² |
|---|---|---|---|---|---|---|
| Clifford | 2 | – | 1 | 19.739 | embedded | 2 |
| O_{2/3} | 0.364671 | 0.393698 | 3 | 39.957 | 3 circles | 16.20 |
| O_{3/5} | 0.106555 | 0.111672 | 5 | 63.834 | 10 circles | 121.9 |
| O_{5/8} | 0.047398 | 0.048044 | 9 | 103.35 | 32 circles | 55.61 |
| O_{7/10} | 0.039164 | 0.039196 | 13 | 138.23 | 60 circles | 4.514 |
| τ_{1,3} | 0.744106 | 1.2092 | 5 | 41.987 | mult. 3 | 18 |
| τ_{3,5} | 0.248172 | 0.7255 | 11 | 80.195 | mult. 5 | 5.556 |

All 100 Otsuki tori with q ≤ 40 give N(2) = 2p−1, and λ₁/(A3 upper bound) lies in [0.926, 0.99997]. q²λ₁ ranges up to about 4 and falls as p/q → 1/2 (1.575 at 20/39), since s diverges there. 14 Lawson tori: N(2) = 2⌊√(m²+k²)/2⌋+m+k−1 every time (Penskoi's formula, from memory). For (m,k) ≠ (1,1), λ₁ ≤ 4∫(1/P)/∫P with P² = m²cos²y+k²sin²y (PROVED: trial function cos 2x). max|A|² does not track λ₁: O_{7/10} has 4.5 and λ₁ = 0.039; O_{3/5} has 122 and λ₁ = 0.107.

**What this rules out.**
- A proof of λ₁ = 2 that uses only: minimality, coordinate functions as 2-eigenfunctions, genus 1, orientability or two-sidedness, Reilly/Bochner/Simons on Σ alone, or a cohomogeneity-one symmetry. All hold on O_{p/q}, where λ₁ ≤ 4/9.
- A proof using embeddedness only as "multiplicity ≤ 2", or as "singular set is a few smooth circles": O_{2/3} has three.
- A proof giving any universal bound λ₁ ≥ ε > 0 without embeddedness (λ₁ < 4/q² → 0). Choi–Wang's n/2 passes because it needs Σ to bound a domain.
- Nodal counting alone. The great sphere x₃=0 cuts O_{p/q} into 2p pieces, equal to N(2)+1 (Courant-sharp). Embedded surfaces have the two-piece property (Ros, from memory), but Courant only gives pieces ≤ N(2)+1, the wrong direction for Yau. On the Otsuki family the two are equal.
- Theorem B is a converse of Yau, not Yau: for tori, λ₁ = 2 forces embeddedness through area alone. For γ ≥ 3 this area argument says nothing about double points.

**Checks.** Clifford as k=0 (0,4,4 on one period) and τ_{1,1} (0,2,2,2,2,4,4) reproduced. The eigenvalue 2 is recovered to 3e-10, M=24 vs 48 modes agree to 7e-11, ODE shooting agrees to 6e-11 (8 tori), and brute-force profile crossings equal q(p−1) (8 tori). A first version using Fourier modes in t broke bound A3 by up to 0.05% near k = 1: an under-resolved discretisation, fixed by working in σ (w² is a dn² function). `run.py` takes ~110 s CPU on a loaded machine. Figure: surfaces are stereographic images with a wedge around the projection pole cut away (white edges).

**Not established.** Nothing about Yau for embedded surfaces. No immersed non-embedded surface of genus ≥ 2 was tested, and whether one can have λ₁ = 2 is left open here. Uniqueness of k for each p/q (Θ monotone) is only sampled; Theorem A holds for any solution.

**Prior art (from memory).** Otsuki 1970; Lawson 1970; Penskoi 2012–13 (extremal spectral properties of Lawson and Otsuki tori, including N(2)=2p−1, so A2 is a short re-proof); Montiel–Ros 1986 and El Soufi–Ilias: a minimal torus in S³ immersed by first eigenfunctions is Clifford, which already implies the qualitative part of B for tori; Brendle 2013. I have not searched the literature for the explicit 4/q² bound or the double-circle identity, so no novelty is claimed.
