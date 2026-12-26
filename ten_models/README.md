# Ten geometric models for Yau's first eigenvalue conjecture

Yau's conjecture says λ₁(Σ) = n for every closed embedded minimal hypersurface Σⁿ ⊂ Sⁿ⁺¹.
Each model here replaces the full problem by a geometric setting that can be solved or computed,
and asks one question: *what stops an eigenvalue from falling below n?*

**None of this proves the conjecture.** Each section says what is proved on paper, what is only
numerical, and where the model stops. Paper proofs here are short and complete up to the standard
facts they cite, but they are not kernel-checked and not refereed.

Run any model from this folder with `python3 mXX_name.py` (add `--plot` to redraw from the stored
data). Data is in [`data/`](data), figures in [`figures/`](figures). Tests:
`python3 -m pytest tests/test_ten_models.py`.

## 1 · Polytope nets: Yau's bound is the Alexandrov–Fenchel inequality

![Polytope nets](figures/m01_polytope_nets.png)

**Model.** Replace Σ by a *polyhedral* minimal hypersurface X ⊂ Sⁿ⁺¹: finitely many totally
geodesic convex pieces Xᵢ with weights wᵢ > 0, balanced along every codimension-one face. For
n = 1 these are weighted geodesic nets on S²; for n = 2 they include the soap-film skeleta of the
regular 4-polytopes. Functions are continuous across the junctions.

**Theorem.** λ₁(X) = n.

*Proof.* The cone over X is a balanced codimension-one fan with positive weights, so it is the
codimension-one skeleton of the normal fan of a convex polytope P ⊂ Rⁿ⁺², and wᵢ is the length of
the edge of P dual to Xᵢ. Hence ∇²h_P + h_P g = Σ wᵢ νᵢ⊗νᵢ dXᵢ on Sⁿ⁺¹. For f ∈ C²(Sⁿ⁺¹) the mixed
volume with n−1 copies of the unit ball B is then
V(f, f, B[n−1], P) = c Σ wᵢ ∫_{Xᵢ} f (Δf + n f), with c > 0. Integrate by parts on each piece. The
boundary terms add up to f⟨∇f, Σ wᵢηᵢ⟩, which vanishes by balancing, so
V(f, f, B[n−1], P) = −c Q(f), where Q(f) = Σ wᵢ ∫ |∇f|² − n f². If Σ wᵢ ∫ f = 0 then
V(f, B, B[n−1], P) = 0, and the Alexandrov–Fenchel inequality
V(f, B, …)² ≥ V(f, f, …) V(B, B, …) gives Q(f) ≥ 0. Linear functions give equality. ∎

**Numbers.** For n = 1, all 2,000 random nets have λ₁ = 1 to within 10⁻¹⁴, with exactly one
eigenvalue below 1. Scrambling the weights of the same graphs breaks the balance, and λ₁ drops below 1
in all 2,000 cases. For n = 2, finite elements give λ₁ = 2 with multiplicity 4 on the skeleta of
all six regular 4-polytopes, and λ₁ within 0.013 of 2 on 40 random ones.

**What it says about Yau.** The sharp constant n already holds in the singular, piecewise flat
world, for a convexity reason. What is missing for a smooth Σ is curvature: Alexandrov–Fenchel only
reaches stress tensors (tr H)g − H with H = ∇²h + hg for a single function h, and H = ν⊗ν dΣ has
that form only when Σ is a great sphere.

**Related work.** The n = 1 vertex matrix is of the type Izmestiev builds from the Hessian of the
volume ([arXiv:0704.0349](https://arxiv.org/abs/0704.0349)). For embedded networks in S² with triple
junctions, [arXiv:2110.12653](https://arxiv.org/abs/2110.12653) relates the Morse index to an
eigenvalue gap of the same kind. I did not find the general statement above in a short search, which
is not evidence that it is new.

## 2 · How much ambient curvature does Yau's bound need?

![Ricci threshold](figures/m02_ricci_threshold.png)

**Model.** Keep Σ symmetric and let the ambient metric vary: g = dt² + f² g(Sᵖ) + h² g(S^q) on Sⁿ⁺¹,
n = p + q, with Ric ≥ n. If Ric > 0 there is exactly one minimal orbit Σ = Sᵖ(f) × S^q(h), and
λ₁(Σ) = min(p/f², q/h²). The round metric gives λ₁ = n. Does Ric ≥ n already force λ₁ ≥ n?

**Theorem A (torus orbits, p = q = 1: yes).** If Ric ≥ 2 then λ₁(Σ) ≥ 2, and 1/h² = 2 on Σ only if the
side of Σ on which h vanishes is round.

*Proof.* Let y be the distance from the circle where h = 0, and u = −f′/f, v = h′/h, U = −f″/f,
W = −h″/h, K = uv. Then u′ = U + u², v′ = −W − v², and Ric ≥ 2 says ρ := U + W − 2 ≥ 0, U ≥ 2 − K,
W ≥ 2 − K. Σ is the first point with u = v, and u > 0 before it. Put

    G = h′² + h² + 2v/(u+v) · h² (1 − uv).

Then G(0) = 1, G = 2h² on Σ, and (u+v)² G′ / 2h² = (1−K)[v²(u+v) − Uv − uW] − ρv²(u+v) =: E.
- If K ≥ 1, then E = −(K−1)[v²(u+v) − 2v + W(v−u)] − ρv(1+v²). With W ≥ 2 − K the bracket is at
  least v³ − (2−K)u ≥ 0, because v² ≥ uv ≥ 1. So E ≤ 0.
- If K < 1, use W ≤ ρ + K (from U ≥ 2 − K) and then ρ ≥ 2 − 2K. This gives
  E ≤ −(1−K)[v³ + 2v + (2−K)u] < 0.

So 2h²(Σ) = G(Σ) ≤ G(0) = 1. Equality needs K ≡ 1 and ρ ≡ 0, hence U ≡ W ≡ 1, the round metric. The
other side of Σ bounds 1/f² in the same way. ∎

**Theorem B (S² × S¹ ⊂ S⁴: no).** With x = cos²t, take f = cos t · (1 − (20x − 16x² + 5x³)/25) and
h = sin t · (1 − sin⁶t/25), 0 ≤ t ≤ π/2. This is a smooth metric on the closed S⁴ with Ric ≥ 2.23, and
its embedded minimal S² × S¹ has λ₁ < 2.2. After scaling to Ric ≥ 3, λ₁ < 2.96 < 3.

*Proof.* After clearing denominators the three Ricci inequalities are polynomial inequalities in x on
[0, 1]. `certificate()` proves them in exact rational arithmetic from positive Bernstein coefficients,
and brackets the minimal orbit in 0.541 < x < 0.5415, where 1/h² < 2.2. ∎

**Numbers.** 400 random torus metrics with Ric ≥ 2: smallest λ₁ is 2.000002, and G never increases.
The formula for G′ and the Ricci formulas were also checked symbolically. Sequential linear
programming pushes λ₁/n down to 0.932 (S²×S¹), 0.921 (S³×S¹), 0.915 (S⁴×S¹) and 0.958 (S²×S²). These
are the lowest values found, not proven minima. For S¹×S¹ all six runs stop at 1.000.

**What it says about Yau.** For n ≥ 3 no proof can use only "Ric ≥ n and Σ minimal and embedded", even
when the ambient manifold is closed: it has to use the round sphere itself. For surfaces in S³ this
model gives no such obstruction, and torus symmetry even has a monotone quantity that proves the bound.

**Related work.** Theorem B answers a case of Conjecture 1.4 in Zhu
([arXiv:1512.00105](https://arxiv.org/abs/1512.00105)), who gave counterexamples with boundary and
wrote that a closed one was not available. Li–Zhao
([arXiv:2608.25391](https://arxiv.org/abs/2608.25391)) treat hemispheres with convex boundary. I found no
earlier closed example in a short search; this needs an expert check before calling it new.

## 3 · Stacks of sheets joined by many small necks

![Neck stacks](figures/m03_neck_stacks.png)

**Model.** Take k sheets close to a minimal Σ₀ with heights φ₁, …, φ_k, and join sheets i and i+1 by many
small catenoidal necks. A neck of waist τ carries force 2πτ and has conductance π / log(2R/τ), so in
the many-neck limit both balancing and the Laplace spectrum involve the *same* density C_i(x) ≥ 0:

    balancing:    −Δφᵢ + Cᵢ(φᵢ − φᵢ₊₁) − Cᵢ₋₁(φᵢ₋₁ − φᵢ) = (|A|² + n) φᵢ
    eigenvalues:  −Δfᵢ + Cᵢ(fᵢ − fᵢ₊₁) − Cᵢ₋₁(fᵢ₋₁ − fᵢ) = λ fᵢ

**Theorem.** If the sheets are ordered, φ₁ > … > φ_k (embedded stack), then every eigenvalue λ of the
stack is an eigenvalue of Σ₀ or satisfies λ ≥ n + min|A|². In particular λ₁(Σ₀) = n gives λ₁ = n for the stack.

*Proof.* The gaps d_i = φᵢ − φᵢ₊₁ > 0 and e_i = fᵢ − fᵢ₊₁ solve the same system
M w := −Δwᵢ + 2Cᵢwᵢ − Cᵢ₋₁wᵢ₋₁ − Cᵢ₊₁wᵢ₊₁, with M d = (|A|² + n) d and M e = λ e. If e ≢ 0, change its sign so
that t = max eᵢ/dᵢ > 0, reached at (i, x). Then w = t d − e ≥ 0 vanishes there, so (M w)ᵢ(x) ≤ 0. But
(M w)ᵢ(x) = t dᵢ (|A|² + n − λ), so λ ≥ |A|²(x) + n. If e ≡ 0, all fᵢ agree and λ is an eigenvalue of Σ₀. ∎

**Numbers.** Linearised doubling with actual neck positions (Green's functions, no averaging) gives
lowest exchange eigenvalue 2.000000 over the equator (2, 3 and 4 sheets, and no other mode below 2 in any
symmetry class), where the height is the coordinate x₄, and 4.000000 over the Clifford torus (2 to 6 sheets).
If the heights are not ordered, the sheets have to cross and the lowest mode drops to between 0.26 and 1.24.
Over Lawson surfaces, where |A|² varies, 80 runs with prescribed or random neck densities stay in the range of n + |A|².

**What it says about Yau.** Here embeddedness enters as a sign: the gaps between sheets are positive,
hence a ground state. Highly degenerate stacks, a natural place to look for a counterexample, are safe in this limit.
The limit is a model. It does not control surfaces with finitely many necks of moderate size.

**Related work.** For doublings of the equator and of the Clifford torus, Kapouleas–McGrath prove the
bound for the actual surfaces ([arXiv:2411.00613](https://arxiv.org/abs/2411.00613)). The model above adds
any number of sheets, any base, and the comparison with crossing sheets.

## 4 · Doublings of the Clifford torus, built numerically

![Clifford doublings](figures/m04_clifford_doublings.png)

**Model.** Two copies of the Clifford torus joined by k × m necks: closed embedded minimal surfaces of genus
km + 1. Existence is known for many necks. Here they are computed for few necks, where the necks are
large and no asymptotic theorem applies. Mirror symmetry reduces everything to one cell with a quarter
neck. The starting point is the linearised doubling solution, and Newton's method with the exact Hessian of the
triangulated area does the rest.

**Numbers** (numerical, not certified; two mesh sizes, extrapolated).
- For k × m = 4×4, 4×5, 4×6, 4×7, 5×5, 5×6 and 6×6, λ₁ = 2.000 with multiplicity exactly 4. The next
  eigenvalue is above 4. The sheet-exchange mode goes from 4.87 (4×4) down to 4.02 (6×6), towards the
  limit 4 of Model 3.
- With k = m treated as a real number, the family does not continue to few necks. It turns back at
  m ≈ 3.95. So this family has no surface with 3 × 3 necks and **two** with 4 × 4 necks: the expected one
  (neck radius 0.22) and one with fat necks (0.28). Both have genus 17 and the same symmetry group,
  with areas 0.951 and 0.953 times 4π². The fat one also has λ₁ = 2 (2.0003 ×4).
- The fold was located at mesh sizes 40 and 56 (3.937, 3.943) and extrapolated to 3.950. Coarser
  meshes put it as low as 3.89.

**What it says about Yau.** Surfaces with area close to 4π² and genus up to 37 pass, including one that is far
from the perturbative regime. In the Bloch decomposition the conjecture has a simple form here: the
coordinates sit in the sectors (±1, 0) and (0, ±1) with one function each, and nothing else falls below 2.

**Related work.** Kapouleas–Yang and Wiygul construct these doublings for many necks. Kapouleas–McGrath
([arXiv:2411.00613](https://arxiv.org/abs/2411.00613)) prove the bound in that regime, with an
eigenvalue close to 4. I have not found the fold or the fat 4 × 4 surface in the literature, but I only
did a short search. It may coincide with a known surface with more symmetry or another construction.

## 5 · Rotational hypersurfaces: winding number counts the eigenvalues below n

![Otsuki tori](figures/m05_otsuki_winding.png)

**Model.** Minimal hypersurfaces X(s, ω) = (sin r e^{iθ}, cos r ω), ω ∈ Sⁿ⁻¹ (Otsuki tori for n = 2). The radius
r oscillates and θ advances by Ω per oscillation. The hypersurface closes after q oscillations if qΩ = 2πp,
where p is the winding number of the profile curve.

**Theorem 1.** Exactly 2p − 1 eigenvalues, with multiplicity, are smaller than n. So λ₁ = n ⇔ p = 1 ⇔ embedded.

*Proof.* Separate variables, f = u(s) Y_l(ω). For l = 1 the positive function cos r is an eigenfunction with
eigenvalue n (a coordinate), so it is the ground state, and l ≥ 2 lies higher. For l = 0 the equation is
(w u′)′ + λ w u = 0 with w = cosⁿ⁻¹ r. At λ = n its solutions are sin r cos θ and sin r sin θ, so the solution
vector turns by 2πp along the closed curve. The total turning increases strictly with λ. There is one
eigenvalue with turning 0 (λ = 0) and there are two with turning 2πj for each j ≥ 1. Those below n are j = 0, …, p − 1. ∎

**Theorem 2.** Give the axis {r = 0} a cone angle α, so θ has period α. An embedded rotational minimal
hypersurface in this cone sphere has λ₁ = n if and only if α ≤ 2π.

*Proof.* Now the total turning at λ = n is α, and the first non-constant l = 0 eigenvalue has turning 2π. By
monotonicity it is ≥ n exactly when α ≤ 2π. The value n is always attained by the coordinates cos r ωⱼ. ∎

**Numbers.** 36 closed examples (n = 2, 3, 5; p up to 9) all give 2p − 1, by a spectrally accurate solver.
108 embedded tori in cone spheres all follow Theorem 2. Just above α = 2π there are tori with two bulges
and λ₁ near 0.15, while just below only λ₁ = 2 occurs.

**What it says about Yau.** In this symmetric class embeddedness is exactly "the angle turns once", and the
sharp threshold is a total angle of 2π. A cone angle above 2π is negative curvature concentrated on a circle,
so an argument that does not see the total angle around each great circle cannot prove Yau's bound.

**Related work.** For n = 2, Theorem 1 matches Penskoi's result that O_{p/q} is extremal for the
eigenvalue number 2p − 1 ([arXiv:1108.5160](https://arxiv.org/abs/1108.5160)). The extension to all n and to cone angles
uses the same Sturm argument; I have not searched for it systematically.

## 6 · Lawson-type surfaces in cone spheres: a sharp curvature threshold

![Cone spheres](figures/m06_cone_spheres.png)

**Model.** S³(α, β) is the spherical join of two circles of lengths α and β: a round metric with cone angles α, β
along two linked great circles. It has curvature ≥ 1 (in the sense of Alexandrov) exactly when α, β ≤ 2π. Place
N₁ and N₂ equally spaced points Pᵢ, Q_j on the two circles (N₁, N₂ ≥ 4 even) and span the quadrilaterals
PᵢQ_jPᵢ₊₁Q_j₊₁, i + j even, by Plateau discs. They form a closed embedded minimal surface Σ(α, β). For
α = β = 2π this is a Lawson surface.

**Theorem.** λ₁(Σ(α, β)) ≥ 2 if and only if α ≤ 2π and β ≤ 2π.

*Proof, "only if".* Let α > 2π. The function sin r · e^{2πiθ/α} is single valued, and it is orthogonal to constants
because the rotation Pᵢ → Pᵢ₊₂ multiplies it by e^{4πi/N₁} ≠ 1. Integrating Δ sin²r = 2(|∇ sin r|² + sin²r |∇θ|²) − 4 sin²r
shows that its Rayleigh quotient is 2 − (1 − (2π/α)²) ∫sin²r |∇θ|² / ∫sin²r < 2.

*"If".* Let α, β ≤ 2π and let f be an eigenfunction with 0 < λ < 2. Σ is symmetric in the mirrors θ = θᵢ (midway
between Pᵢ and Pᵢ₊₁) and φ = φ_j.
1. *f is even in every mirror.* Its odd part vanishes on the mirror. On the half θᵢ < θ < θᵢ + α/2 the function
   sin r sin(θ − θᵢ) is positive, because α/2 ≤ π, and satisfies −Δu = 2u. By Barta's inequality a
   non-zero odd part would have λ ≥ 2.
2. *One chamber.* So f solves the Neumann problem on the piece S₀ of Σ between neighbouring mirrors. S₀ is two quarter
   discs glued along an edge PᵢQ_j: a disc with exactly one boundary arc on each of the four mirrors. Its
   first non-constant Neumann function has eigenvalue μ₁ ≤ λ < 2 and two nodal domains. They cannot both touch all
   four arcs, since a path in one of them between opposite arcs separates the other two arcs. Say D misses θ = θᵢ. The
   function sin r cos(θ − θᵢ₋₁) is positive on D, because the mirrors are α/N₁ ≤ π/2 apart, satisfies
   −Δu = 2u, and has zero normal derivative on the other three mirrors. Barta gives μ₁ ≥ 2, a contradiction. ∎

**Numbers.** 365 cone surfaces of genus 1, 2, 4 and 6: no contradiction. On the edge of the quadrant |λ₁ − 2| ≤ 0.003.
At the nearest grid points λ₁ ≥ 2.06 inside and ≤ 1.95 outside.

**What it says about Yau.** Round S³ sits exactly at the corner where the bound is lost: curvature ≥ 1 is not just
sufficient in this family but necessary. The proof also shows its own limit. It needs a chamber piece with one
arc per mirror. For the doublings of Model 4 the piece has two arcs on two mirrors, and the sheet-exchange
mode is exactly the case it cannot exclude.

**Related work.** For the round sphere the "if" part is a theorem of Choe and Soret, and the proof above follows the same
strategy (odd part, then nodal domains in one chamber). The cone-angle version and its converse I have not
seen; I did only a short search.

## 7 · Growing a ball: from the Fraser–Li conjecture to Yau's

![Growing balls](figures/m07_growing_balls.png)

**Model.** B_R ⊂ S³ is the geodesic ball of radius R ≤ π/2 about c, and S ⊂ B_R an embedded minimal surface meeting ∂B_R
orthogonally. Put κ = cot R and let 0 = τ₀ < τ₁ ≤ … be the critical values of

∫_S |∇f|² / (2∫_S f² + κ∫_∂S f²), so that −Δf = 2τf on S and ∂_ηf = τκf on ∂S.

The three coordinates orthogonal to c have τ = 1. The statement **C(R): τ₁ = 1** joins two conjectures.
- *R = π/2.* Reflect S in the great sphere ∂B_R to get a closed embedded surface Σ. Its even eigenfunctions are Neumann
  functions on S, and its odd ones have λ ≥ 2 because ⟨x, c⟩ > 0 is one of them. So C(π/2) is Yau's conjecture for Σ.
- *R → 0.* After rescaling, only the boundary term survives, and C is the Fraser–Li conjecture σ₁ = 1 in the unit ball.

**Theorem A.** τ₁ > 1/2 for every embedded S and every R < π/2.

*Proof.* Let f belong to τ = τ₁. S cuts B_R into two domains; let Ω be the one with ∫_S II(∇f, ∇f) ≥ 0 and Γ = ∂Ω ∩ ∂B_R.
Solve −Δ_Γw = αw on Γ with w = f on ∂Γ, and let u be harmonic in Ω with u = f on S and u = w on Γ. S meets Γ at right
angles, so Reilly's formula has an edge term:

∫_Ω (Δu)² − |∇²u|² − 2|∇u|² = ∫_S (2u_νΔ_Sf + II(∇f, ∇f)) + ∫_Γ (2u_νΔ_Γu + 2κu_ν² + κ|∇_Γu|²) − 2∫_∂S u_{ν_S} u_{ν_Γ}.

Insert the equations for f and w together with ∫_S f u_ν = ∫_Ω|∇u|² − ∫_Γ u u_ν and
∫_∂S f u_{ν_S} = ∫_Γ|∇_Γu|² − α∫_Γu²:

0 ≥ −∫_Ω|∇²u|² = (1 − 2τ)(2∫_Ω|∇u|² + κ∫_Γ|∇_Γu|²) + ∫_S II(∇f, ∇f) + ∫_Γ [2τακ u² + 2(2τ − α) u u_ν + 2κ u_ν²].

The last bracket is positive definite for α near 2τ. Pick such an α that is not a Dirichlet eigenvalue of Γ, so that w
exists. If τ ≤ 1/2, all terms are ≥ 0, hence u = u_ν = 0 on Γ, so u ≡ 0 and f ≡ 0, a contradiction. ∎
(At the edge u is in W^{2,p} for all p, which is enough for Reilly's formula, as in Fraser and Li's proof for R = 0.)

**Theorem B.** Let S be invariant under a reflection group fixing c, and suppose S meets a chamber with three walls in a disc
that has exactly one boundary arc on each wall and one on ∂B_R. Then τ₁ = 1.

*Proof.* As in Model 6. An eigenfunction with 0 < τ < 1 is even in every wall, by comparison with ⟨x, e⟩, where e is
normal to the wall. In the chamber the first non-constant mode has two nodal domains, and they cannot both touch all four
arcs. One that misses ∂B_R is compared with ⟨x, c⟩, one that misses a wall with ⟨x, v⟩, where v spans the edge
between the other two walls. Each comparison gives τ ≥ 1. ∎

**Numbers.** Half of the Lawson surface ξ_{m,1} has genus 0 and m + 1 boundary curves. I followed it from R = 90° to R ≈ 1°
for m = 1, …, 4. Along the way τ₁ = τ₂ = τ₃ = 1 (largest error 0.0017, for m = 4 where the ribs get thin), and
the next value τ₄ never falls below 1.43. In the flat limit the boundary lengths are 10.4747 and 12.0119 for two and three curves; Kao,
Osting and Oudet published 10.4748 and 12.0120. Reilly's formula with the edge term was checked numerically to ten decimals.

**What it says about Yau.** The two conjectures are the two ends of one family. Along a smooth path of surfaces τ₁ is
continuous, so it can only drop below 1 if a fourth function reaches τ = 1 on the way, and in these examples none
comes near. Choi–Wang's bound λ₁ ≥ n/2 and Fraser–Li's σ₁ ≥ 1/2 also become one theorem. Two limits: only closed surfaces with a
mirror sphere can be cut this way, and Theorem A does not improve on 1/2.

**Related work.** Lima and Menezes ([arXiv:2307.13556](https://arxiv.org/abs/2307.13556)) study this eigenvalue problem in spherical
caps. The reflection argument goes back to Choe–Soret (closed surfaces) and McGrath (flat ball); Seo
([arXiv:2409.14718](https://arxiv.org/abs/2409.14718)) has a recent flat version. The comparison values are from
[arXiv:2007.15033](https://arxiv.org/abs/2007.15033). I found neither C(R) nor Theorem A stated in the literature, but the search was short.

## 8 · Reilly's argument with a Helmholtz equation: a bound between n/2 and n

![Helmholtz–Reilly](figures/m08_helmholtz_reilly.png)

**Model.** Σⁿ ⊂ Sⁿ⁺¹ is closed, embedded and minimal, and f an eigenfunction on it, −Δf = λf with λ > 0. For 0 ≤ μ < n + 1 extend f to both
sides of Σ by ΔU = −μU, U = f on Σ, and put D(μ) = ∫|∇U|² − μU² and M(μ) = ∫U². Choi and Wang's proof is the case μ = 0.

**Identity.** (2λ − n) D(μ) = nμ(1 − μ/(n+1)) M(μ) + ∫ |∇̊²U|², where ∇̊² is the traceless Hessian.

*Proof.* Write Reilly's formula on the two sides of Σ and add. The curvature terms cancel, H = 0, and the boundary terms
give −2λD. Then use |∇²U|² = |∇̊²U|² + μ²U²/(n+1). The extension exists because every side of Σ has first Dirichlet
eigenvalue ≥ n + 1 (Reilly's formula with f = 0). ∎

**Theorem.** Let U be the harmonic extension (μ = 0) and x = (n+1) ∫U² / ∫|∇U|². Then x < 1 and

λ ≥ n / (1 + √(1 − x)).

So the bound is n/2 at x = 0 and tends to Yau's n as x → 1.

*Proof.* D(μ) is a minimum over all extensions of expressions affine in μ, so it is concave with D′ = −M. Hence M(μ) ≥ M(0) and
D(μ) ≤ D(0) − μM(0). The identity gives λ > n/2 and D(μ) > 0 for 0 < μ < n + 1. With r = D(0)/M(0) it follows that r ≥ n + 1 and
(2λ − n)/n ≥ μ(1 − μ/(n+1))/(r − μ). The best choice is μ = r(1 − √(1 − (n+1)/r)), which gives the claim. ∎

**Corollary.** Let Λ be the largest principal curvature of Σ in absolute value, n ≥ 2. Then

λ₁(Σ) ≥ n/2 + n / (256 (n+1)(1 + Λ²)).

*Proof.* Let f be a first eigenfunction with ∫f² = 1; recall λ₁ ≤ n. Put L = √(1 + Λ²) and δ = arccot Λ, so that sin δ = 1/L.
1. *Tube.* (p, t) ↦ cos t · p + sin t · ν(p) is injective for |t| < δ. At a first self-contact before the focal distance δ two sheets would be
   joined by a locally shortest segment orthogonal to both. Its second variation, summed over n parallel fields, is −∫Ric < 0 because H = 0: a contradiction.
   The volume factor J = Π(cos t − κᵢ sin t) satisfies (1 − L² sin²t)^{n/2} ≤ J ≤ 1, since Σκᵢ = 0.
2. *Energy.* Test with f(p)(1 − L|t|)₊: since cos t − Λ sin|t| ≥ 1 − L|t|, we get ∫|∇U|² ≤ 2(L + λ₁/L) ≤ 2(n+1)L.
3. *Mass.* For sin t ≤ 1/(√n L) we have J ≥ (1 − 1/n)^{n/2} ≥ 1/2. Integrate f(p)² ≤ 2U(p, t)² + 2t∫₀ᵗ|∂ₛU|²ds over Σ and over 0 ≤ t ≤ b with
   b = 1/(4(n+1)L), and add the two sides. This gives ∫U² ≥ 1/(16(n+1)L).

So x ≥ 1/(32(n+1)L²), and n/(1 + √(1 − x)) ≥ (n/2)(1 + x/4). ∎

**Numbers.** The identity holds to 12 decimals on the Clifford torus. For 303 eigenfunctions (great spheres, products of spheres, Lawson surfaces of
genus 1 to 4 with a boundary element method, error 0.1 %) the theorem and the bound at every μ hold. For coordinate functions x lies between 0.66 and 0.87, so the
theorem alone gives up to about 0.73 n; the full bound rises to n as μ → n + 1.

**What it says about Yau.** Choi–Wang's n/2 is not a wall: the loss is measured exactly by the traceless Hessian of the extension, and by x.
A counterexample would need an eigenfunction whose harmonic extension has x ≤ 1 − (n/λ₁ − 1)². But x is well below 1 even for coordinate functions,
so this argument alone cannot reach n.

**Related work.** Duncan, Sire and Spruck ([arXiv:2308.12235](https://arxiv.org/abs/2308.12235)) proved the first explicit improvement,
n/2 + aₙ/(Λ⁶ + bₙ); see also Yu ([arXiv:2606.10962](https://arxiv.org/abs/2606.10962)) and, for constant |A|, Zhao
([arXiv:2603.20890](https://arxiv.org/abs/2603.20890)). Here the gain decays only like 1/(1 + Λ²). For n = 2 a better constant,
1/6 in place of 1/384, is in [THICKNESS.md](../results_hessian/THICKNESS.md). I compared with the abstracts of these papers, not
their full texts, and nobody else has checked the proof yet.
