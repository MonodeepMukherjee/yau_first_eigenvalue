# Yau's first-eigenvalue conjecture: literature check and Lawson-surface numerics (2026-12-12)

Conjecture: closed embedded minimal Σⁿ ⊂ Sⁿ⁺¹ has λ₁ = n (λ₁ ≤ n is free: coordinates).

## Literature status (constants NOT verified from primary sources)
- Choi–Wang (1983): λ₁ ≥ n/2 via Reilly's formula.
- Genus 0, 1 in S³ settled: equator (Calabi) and Clifford torus (Brendle's proof of Lawson's conjecture).
- Choe–Soret (2009): λ₁ = 2 for reflection-invariant surfaces (Lawson, Karcher–Pinkall–Sterling).
  Key lemma: for a tetrahedral reflection fundamental domain, a λ₁=2 eigenfunction ⟂ coordinates is G-invariant.
- Saavedra–Castrillón Vásquez (2026 preprint, arXiv:2604.17731) revisit ξ_{m,k} with m,k even, which suggests
  the Choe–Soret coverage is not complete for every ξ_{m,k}. Read that paper before relying on either claim.
- Tang–Yan (2013): λ₁ = n for isoparametric hypersurfaces.
- Duncan–Sire–Spruck (IMRN 2024, arXiv:2308.12235): first explicit improvement of n/2, constant depends on max|A|.
  Further improvements: Jiménez–Tapia–Zhou; Yu (2026, arXiv:2603.20890 / 2606.10962). All depend on |A|.
  A uniform (|A|-free) improvement of n/2 is still open → that is the meaningful target of roadmap Step 1.4.

## Numerics (numerics/yau_lawson_lambda1.py, results in benchmarks/yau_lawson_lambda1.jsonl)
Discrete Plateau piece + Schwarz reflection, P1 FEM. n = mesh points per piece edge.

| surface | genus | area (n=32) | λ₁ n=16 | λ₁ n=32 | mult ≈2 | next eigenvalue (n=32) |
|---|---|---|---|---|---|---|
| ξ₁,₁ (Clifford) | 1 | 19.728 (2π²=19.739) | 2.0119 | 2.0026 | 4 | 4.008 |
| ξ₂,₁ | 2 | 21.896 | 2.0123 | 2.0027 | 4 | 3.028 |
| ξ₃,₁ | 3 | 22.806 | 2.0118 | 2.0021 | 4 | 2.682 |
| ξ₄,₁ | 4 | 23.315 | 2.0183 | 2.0012 | 4 | 2.510 |
| ξ₂,₂ | 4 | 26.951 | 2.0084 | 2.0016 | 4 | 4.310 |
| ξ₃,₂ | 6 | 29.701 | 2.0022 | 2.0011 | 4 | 3.573 |
| ξ₃,₃ | 9 | 34.221 | 2.0071 | 2.0015 | 4 | 4.210 |

Findings:
1. On every surface, λ₁ → 2 from above under refinement, with multiplicity exactly 4 (the coordinate functions).
   No eigenvalue lies below 2, consistent with Yau's conjecture.
2. The Choi–Wang bound (1) is off by a factor of exactly 2 here, so the n/2 bound has a lot of slack on these examples.
3. **The spectral gap above the coordinate eigenspace shrinks along ξ_{m,1}**: 4.01, 3.03, 2.68, 2.51, roughly 2 + c/m.
   (ξ_{m,1} degenerates to two great spheres.) This family is the near-extremal case: any uniform argument must
   handle a second eigenvalue approaching n. That makes ξ_{m,1} for large m the natural stress test for Step 1.4.
   The ξ_{m,k} with both m and k ≥ 2 have large gaps.

Caveats: chordal (flat-triangle) discretisation; vertex merging by rounding to 1e-7 misreported the Euler
characteristic in 2 runs (ξ₁,₁ at n=32, ξ₃,₂ at n=16), but the spectra are consistent with neighbouring runs.
Not an independent check of embeddedness.

## Next
- Extend ξ_{m,1} to m = 5…12 and fit the gap λ₅ − 2 ~ c/m.
- Run KPS surfaces and Kapouleas doublings (no reflection-group shortcut for some of these).
- Compute DSS-type bounds with the measured max|A| to quantify their slack against λ₁ = 2.

## ξ_{m,1} sweep, m = 1…12 (benchmarks/yau_lawson_m1_sweep.jsonl, n = 24 and 32)

Gap above the coordinate eigenspace, n=32: δ_m = λ₅ − 2

| m | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| δ_m | 2.008 | 1.028 | 0.682 | 0.510 | 0.409 | 0.342 | 0.294 | 0.258 | 0.231 | 0.208 | 0.190 | 0.176 |
| m·δ_m | 2.01 | 2.06 | 2.05 | 2.04 | 2.05 | 2.05 | 2.06 | 2.07 | 2.08 | 2.08 | 2.10 | 2.11 |

- Empirically **λ₅(ξ_{m,1}) ≈ 2 + 2/m**, exact at m=1 (Clifford torus: λ = 4). The slow upward drift of m·δ_m
  tracks mesh error, which grows as the pieces get thinner (the corner angle is π/(m+1)).
- The limit is consistent with ξ_{m,1} → two great spheres. On S² ⊔ S², the eigenvalue 2 has multiplicity 6
  (the 4 coordinates plus 2 more), and the next eigenvalue is 6 = ℓ(ℓ+1) for ℓ=2. The computed cluster near 5.9–6.03 matches.
- λ₁ stays at 2 with multiplicity 4 for every m. At m ≥ 7, n=32 gives λ₁ ∈ [1.9985, 2.0000]: within discretisation
  error (|λ₁−2| ≤ 0.0015, comparable to the ~0.002 refinement shifts), **not** a counterexample signal.
- Implication for roadmap Step 1.4: a proof of λ₁ ≥ n/2 + c with c independent of |A| cannot go through
  a uniform spectral gap above the coordinate eigenspace, because that gap → 0 (like 2/m) inside the Lawson family.
  Conjecture to test: δ ≥ C/genus for embedded minimal surfaces in S³.

## Solver fix (same day)
The original L-BFGS area minimiser let interior vertices slide tangentially and collapse onto each other. Rounding-based
vertex merging then produced wrong Euler characteristics. Replaced with:
(a) a Pinkall–Polthier-type fixed point K_ff X_f = 2(M X)_f − K_fb X_b (discrete ΔX = −2X) + renormalisation,
which keeps the mesh regular, and (b) KD-tree merging with tolerance 1e-6. All surfaces now have the correct genus.
Rerun: benchmarks/yau_lambda1_pp.jsonl (n = 16, 24). The old gap values agree with the new ones to ≈0.01, so the
ξ_{m,1} conclusions above stand.
Minimality diagnostic: on a minimal surface the coordinate Rayleigh quotients are exactly 2. For thin ξ_{m,1} pieces
(m ≥ 4) they split to ≈2.02 / 1.996 (not fully converged after 3000 iterations), which explains λ₁ ≈ 1.986–1.996 there.
That is a solver artifact, not a counterexample.

## Karcher–Pinkall–Sterling genus 6 (5-cell symmetry)
Construction used: Plateau solution in a geodesic quadrilateral with all edges π/4 (Schulz–Wiygul arXiv:2507.22531,
Prop. 5.16 proof) and corner angles π/3, π/2, π/3, π/2. I derived the angles; the paper does not state them:
20 umbilics = triple points, 3 great circles through each ⇒ 15 circles; the all-π/3 alternative would give 7.5
circles and generates an infinite group. Gram matrix of corners: off-diagonal C,½,C / C,¾ / C (C = cos π/4), unique
up to isometry. The reflection group closes up with 60 pieces, mesh genus 6, area ≈ 28.62.
Area is not cross-checked against a published value.

| n | λ₁ | mult | coord Rayleigh | λ₅ (mult) | area |
|---|---|---|---|---|---|
| 12 | 2.0023 | 4 | — | 4.6783 (5) | 28.642 |
| 16 | 2.0011 | 4 | 2.0014 | 4.6739 (5) | 28.633 |
| 24 | 2.0005 | 4 | 2.0006 | 4.6717 (5) | 28.624 |

- λ₁ = 2 (Yau holds numerically; Choe–Soret proved it). Multiplicity 5 of λ₅ matches the 5-dim irreps of S₅.
- **Gap above the coordinate eigenspace ≈ 2.67** (n=24), vs genus-6 Lawson surfaces ξ_{3,2}: 1.57 and ξ_{6,1}: 0.35.
  At fixed genus the gap varies by ~8×. The large-symmetry KPS surface is far from the extremal regime.
  Gap × genus: KPS6 ≈ 16, ξ_{m,1} ≈ 2. So ξ_{m,1} remain the extremal family among those tested,
  consistent with the C/genus conjecture (C ≈ 2).

## Still to do
- Other KPS surfaces (odd genus 17, 73, 601 and the Platonic family 3, 5, 7, 11, 19, 29). Their generating polygons need
  the KPS paper figures (Project Euclid returned an empty body; not obtained).
- Converge thin ξ_{m,1} pieces properly (better initial mesh grading or more iterations) before quoting λ₁ to 1e-3.
- Clifford torus doublings (gluing constructions, no simple Plateau polygon).

## Münzner focal-distance attack (2026-12-12)

Idea: Tang–Yan prove λ₁ = n for isoparametric hypersurfaces using the Münzner tube structure. The focal sets
sit at depth π/(2g) on each side, and the focal radius arccot κ equals that depth. For a general embedded
minimal Σ ⊂ S³, measure the analogues: ρ = arctan(1/κ_max) and the side depths W± (cut-locus depth).

**Lean (PASS, 0 warnings): `YauFirstEigenvalue/Inequalities/HeintzeKarcherFocal.lean`.** The Jacobian
cos²t − κ²sin²t ≤ cos²t, which is positive before arctan(1/κ). In addition ∫₀^W cos² = hk W = W/2 + sin2W/4, and
2π² ≤ |Σ|(hk W₊ + hk W₋), with the corollary |Σ| ≥ 4π. The tube covering |Ω±| ≤ |Σ| hk W± is a hypothesis.

Numerics (`numerics/yau_focal_width.py`, `benchmarks/yau_focal_width.jsonl`, n=32):
- Curvature via log-coordinate quadratic fits. The discrete Plateau grid coalesces interior points, so grid
  differences are unusable. Validated on the exact Clifford torus: κ = 1.005.
- ξ₁,₁: κ_max = 1.03, ρ = 0.771, W± = 0.785 (π/4). This matches Münzner (ρ = W = π/4) to within mesh error.
- Sweep DONE (2026-12-13, n=32): ξ_{m,1}, m=1..8: κ_max = 1.03, 2.29, 3.61, 4.97, 6.47, 8.11, 9.98, 12.21;
  ρ/W = 0.98, 0.52, 0.34, 0.25, 0.20, 0.16, 0.13, 0.10 (W ≡ π/4). So ρ/W ~ 1/m → 0, confirming the necks.
  ξ₂,₂: ρ/W = 0.79 (W=π/6); ξ₃,₂: 0.62 (W=π/6); ξ₃,₃: 0.67 (W=π/8). In all cases W = π/(2(k+1)).
- Original question: Test whether ρ/W → 0 along ξ_{m,1}
  (necks force κ_max ~ m) while δ_m ~ 2/m: that would make the focal ratio the obstruction to a uniform gap.

Caveat: this does not bear on λ₁ directly yet. No width-dependent improvement of Choi–Wang (n/2) is proved.
The candidate is Reilly on Ω± combined with a Hardy inequality with constant depending on W± and ρ.

## Literature check (agent, 2026-12-12)

Sources actually read: arXiv:2604.17731 (full PDF text), Brendle survey arXiv:1307.6938 §5 (Thm 5.5,
Lemma 5.6, proof), abstracts of arXiv:2308.12235, 2603.20890, 2606.10962. **Not read:** Choe–Soret,
Indiana Univ. Math. J. 58(1) (2009) 269–282 (no arXiv copy found; journal not fetched). Everything about
Choe–Soret below is via Brendle's survey and is [UNVERIFIED vs primary source].

### (1) Coverage
- Brendle Thm 5.5 (attributing to Choe–Soret): for **every** Lawson surface ξ_{m,k} and **every**
  Karcher–Pinkall–Sterling surface, λ₁ = 2. No parity restriction on m, k is stated.
- Argument (Brendle's rendering): (a) if λ₁ < 2, a first eigenfunction φ is invariant under each
  reflection symmetry of Σ (Cor. 5.4: φ − φ∘σ is odd, sign-matched with the coordinate function ⟨x,a⟩
  that is also a λ=2 eigenfunction, orthogonality forces φ = φ∘σ). (b) Σ is invariant under the group Γ
  generated by reflections in the 4 faces of a geodesic tetrahedron T (Lemma 5.6 proves the Plateau disk
  is symmetric under the needed reflections via a stability/least-area cut-and-paste argument).
  S = Σ ∩ T̄ is a simply connected fundamental patch. (c) Take a nodal arc C ⊂ S with endpoints on ∂S
  so that one side D avoids a face F of T. Pick x ∈ D, y on the other side, z = σ_F(x). Courant (≤ 2
  nodal domains) puts two of x, y, z in one nodal domain. Push the joining path back into S by
  group elements. Cases x~y and y~z contradict C separating. Case x~z: the group word carrying the path
  must lie in the parabolic subgroup Γ_F := ⟨σ_G : G ≠ F⟩, but it must equal σ_F mod stabilisers.
  Contradiction. Hence λ₁ ≥ 2.

### (2) Is there a gap (m, k both even)?
- Saavedra–Castrillón Vásquez (2604.17731) do **not** claim a gap in Choe–Soret. Their intro says
  Choe–Soret proved λ₁ = 2 "for a large class" of reflection-symmetric surfaces including ξ_{m,k}.
- Their "m, k even" restriction is internal to *their* method. They use the Schwarz half-turn group
  G_Γ ≅ (Z_{k+1}×Z_{m+1}) ⋊ Z₂ of order 2(m+1)(k+1) acting on the cell decomposition C_{i,j}.
  Lemma 5 (trivial stabiliser of C_{1,1}) uses "both moduli 2m+2, 2k+2 even forces ε = 0".
- Their main Theorem 3 is **conditional**: hypothesis (3) says every nontrivial G-invariant nodal set
  meeting int Σ_{m,k} has a component satisfying Lemma 7 (embedded arc, splits Σ into U,V, U misses a
  reflecting edge, U and σ(U) in different nodal domains). Hypothesis (4) of Lemma 7 is essentially the
  conclusion. They do not verify it (Remark 2). So the paper proves nothing new unconditionally.
- Conclusion: no gap identified. The parity condition is an artefact of 2604.17731, not a failure in
  Choe–Soret. Caveat: I could not check the original paper for whether its tetrahedral reflection group
  is exactly the Coxeter group of the Lawson tetrahedron for all (m,k) [UNVERIFIED].

### (3) Choe–Soret invariance lemma as a finite statement (formalization target)
Data: Coxeter tetrahedron T = P₁P₂Q₁Q₂ ⊂ S³ (Lawson: dihedral angle π/(k+1) along edge P₁P₂, π/(m+1)
along Q₁Q₂, π/2 along the other four edges). Γ = ⟨s₁,…,s₄⟩ ⊂ O(4), sᵢ reflection in face Fᵢ, with
Coxeter relations sᵢ² = 1, (s₁s₂)^{k+1} = (s₃s₄)^{m+1} = 1, (sᵢsⱼ)² = 1 otherwise. That is
Γ ≅ I₂(k+1) × I₂(m+1), |Γ| = 4(k+1)(m+1).
- (L1, combinatorial) For each face F: s_F ∉ Γ_F := ⟨s_G : G ≠ F⟩. Finite form: enumerate Γ as 4×4
  matrices (or words mod relations), compute the subgroup Γ_F, check s_F ∉ Γ_F.
  CORRECTION (2026-12-12): the parity homomorphism Γ → Z₂ counting s_F-letters is NOT well
  defined in general: when k is even, (s₁s₂)^{k+1} uses s₁ an odd number of times, and s₁, s₂ are
  conjugate in I₂(k+1) (same for m and s₃, s₄). L1 still holds for all k, m ≥ 1: the closure of the
  other three reflections lies in {1, s} × I₂(m+1) (or I₂(k+1) × {1, s}), which misses s_F.
  L1 is false for k = 0 or m = 0 (two faces give the same reflection).
  Proved in Lean: YauFirstEigenvalue/Inequalities/FaceReflection.lean,
  `ChoeSoret.faceRefl_not_mem_closure_others` (hk : 1 ≤ k) (hm : 1 ≤ m).
- (L2, linear algebra) T is a strict fundamental domain: for g ∈ Γ, g(int T) ∩ int T ≠ ∅ ⇒ g = 1, and
  g fixes a point of face F pointwise-generically only if g ∈ {1, s_F}.
- (L3, eigenfunction symmetry, analytic) λ₁ < 2 and σ a reflection symmetry of Σ ⇒ φ∘σ = φ.
  (Already in 2604.17731 Lemma 4 and Brendle Cor. 5.4.)
- Path-pushing step: a path in Σ \ N(φ) from x ∈ S to s_F(x) ∈ s_F(S) crosses tiles g(S). The sequence of
  crossed faces gives a word w with w = s_F (L2). If the path never crosses C it never crosses F-copies
  adjacent to D, so w ∈ Γ_F, contradicting L1.

### Constants (abstracts only; explicit values [UNVERIFIED])
- Duncan–Sire–Spruck 2308.12235: λ₁ ≥ n/2 + a_n/(Λ⁶ + b_n), Λ ≥ |A|. a_n, b_n "explicit", not in abstract.
- 2603.20890 is by **Yuhang Zhao** (not Yu): λ₁ ≥ n/2 + G(n, |A|_max, |A|_min), and (1/2 + c)n for
  constant |A|, c an absolute constant. No value in abstract.
- Jinhong Yu 2606.10962: "slightly better than Duncan–Sire–Spruck". No constant in abstract.


## Yang–Yau (Ann. SNS Pisa 1980, 55–63), read from the primary source (2026-12-12)
- Thm 1: λ₁·A ≤ 8π(g+1) for any metric on a genus-g orientable surface. Proof: a degree-d ≤ g+1 meromorphic map to S²
  (Riemann–Roch), Hersch-balanced by a conformal map of S², and the conformal invariance of the Dirichlet energy
  (∫|∇(x∘π)|² = d·8π/3). `UpperBounds.hersch_yang_yau_genus_bound` already uses the sharper ⌊(g+3)/2⌋ constant.
- Thm 2 (minimal Mᵐ ⊂ Sᴺ, Λₖ = Σλᵢ): λₖ₊₁ − λₖ ≤ m + (√(Λₖ² + 2m²Λₖ(k+1)) + Λₖ)/(m(k+1)). Trial functions are
  x_α uᵢ − projections (Payne–Pólya–Weinberger).
- Both results are UPPER bounds. Neither gives λ₁ ≥ n. What they do give:
  * Yau ⇒ |Σ| ≤ 4π(g+1); Choi–Wang ⇒ |Σ| ≤ 8π(g+1). All Lawson/KPS meshes satisfy A/(4π(g+1)) ≤ 0.79 (Clifford max).
  * In S³ (k=4, Λ₄=8): λ₅ ≤ 4 + (8+8√6)/10 ≈ 6.76. Observed values are 2 + 2/m (ξ_{m,1}) and 4.67 (KPS6).
    This is no lower bound on the gap δ, so it does not decide the δ ≥ C/genus question.
- Lean (builds, no sorry): `YauFirstEigenvalue/Inequalities/YangYauGap.lean`. It proves `min_le_yangYau`, `gap_le`,
  `area_le_of_lambda_ge`, `area_le_of_yau` and `gapValue_coord_S3`. The analytic estimates are hypotheses.
- Untried route: PPW trial functions x_α·u with u a hypothetical eigenfunction for λ < 2. Identity (3.7) evaluates
  ∑∫u x_α⟨∇x_α,∇u⟩ exactly, which might give a contradiction.

## Next literature-to-Lean targets (added 2026-12-12)
- `UpperBounds` / `CoordinateIntegral`: read Hersch (1970) [3] beside Yang–Yau (1980). Formalizing the
  Möbius/Brouwer balancing argument (a conformal map of Sⁿ that makes ∫xᵢ = 0) would remove the explicit
  zero-mean hypothesis on the coordinate test functions in the λ₁ ≤ n bound.
  Caveat: for a minimal M ⊂ Sⁿ⁺¹ the coordinates already have mean zero (Δxᵢ = n·xᵢ, integrate), so
  balancing is needed only for non-minimal or conformally changed metrics (the Yang–Yau genus bound).
  It is not needed for the minimal case.
- `CheegerNodal` (lower bounds): use Yau (1975) [8], the isoperimetric constant bound on λ₁, to tie the
  volumes of the two nodal domains of a first eigenfunction to a lower bound on λ₁. Pair it with
  Choi–Wang (λ₁ ≥ n/2) and compare the two constants on the Lawson/KPS meshes.

## Heat-equation cross-check (numerics/heat_kernel.py, benchmarks/yau_heat_kernel.jsonl, n=12)

Solved M u' = −K u with backward Euler (dt = 0.01, T = 6) from random data. λ is read off the late-time
decay rate, first with u ⟂ constants (gives λ₁), then with u ⟂ constants and coordinates (gives λ₅).
The rates are independent of eigsh.

| surface | heat λ₁ | heat λ₅ | dense λ₅ | gap λ₅−2 |
|---|---|---|---|---|
| ξ₁,₁ | 2.016 | 4.048 | 4.047 | 2.05 |
| ξ₂,₁ | 2.023 | 3.057 | 3.057 | 1.06 |
| ξ₃,₁ | 2.029 | 2.712 | 2.712 | 0.71 |
| ξ₄,₁ | 2.031 | 2.541 | 2.541 | 0.54 |
| ξ₂,₂ | 2.009 | 4.346 | 4.345 | 2.35 |

- The heat flow orthogonal to constants never decays slower than e^{−2t}, so no mode lies below 2.
  The gap from the PDE matches the eigensolver and the ≈2/m law for ξ_{m,1}.
- Crank–Nicolson failed here: it does not damp stiff modes, and the fitted rates came out spurious (≈0.03).
  Use an L-stable scheme.
- Heat-trace (Minakshisundaram–Pleijel) fit is NOT reliable at this resolution. Fitting t ∈ [0.05, 0.4]
  gives area ≈ 0.88·A and χ way off: the mesh spectrum does not resolve the small-t regime.
  To recover A and χ from Z(t), use a finer mesh plus Richardson extrapolation.

## Willmore / Marques–Neves attack (2026-12-12)

**What MN actually give.** Two results usable here, for Σ ⊂ S³ closed, embedded, minimal, and not totally geodesic.
- (MN-A) |Σ| = W(Σ) ≥ 2π², with equality only for the Clifford torus. This is the area/Willmore lower bound.
- (MN-I) The Urbano step MN rely on: index(Σ) ≥ 5, with equality only for Clifford.

**Direction problem.** Yau needs a LOWER bound on λ₁. Every area/conformal-volume inequality in the
Willmore circle points the other way. Li–Yau gives λ₁|Σ| ≤ 2V_c(Σ) = 2|Σ| (minimal ⇒ V_c = |Σ|), which
is λ₁ ≤ 2 again. Cheeger gets worse as the area grows. So (MN-A) alone cannot prove λ₁ ≥ 2. Do not spend
time on "area ≥ 2π² ⇒ spectral bound" routes.

**The usable bridge is through the index.** Let Q(u) = ∫|∇u|² − (|A|²+2)u² be the Jacobi form.
Take V = span{1, eigenfunctions with eigenvalue ≤ 2} (the coordinates x₁..x₄ are among them). Then for u ∈ V,
  Q(u) ≤ ∫(2−2)u² − ∫|A|²u² = −∫|A|²u² < 0  for u ≠ 0,
because |A|² vanishes only on a null set (analyticity, non-totally-geodesic). So Q is negative definite on V, and
  **index(Σ) ≥ dim V ≥ 5 + N₍<2₎,   N₍<2₎ := #{eigenvalues in (0,2)} counted with multiplicity.**
The 5 here is {1, x₁..x₄}. Urbano's bound is the case N = 0.

Consequences:
1. Yau holds whenever index(Σ) ≤ 5. With MN-I that is only Clifford, so this adds nothing new on its own.
2. A Yau counterexample has index ≥ 6. It is not the MN width surface, and it is not produced by any min-max
   family with ≤ 5 parameters. This is the precise sense in which "Marques–Neves cannot see a counterexample".
3. A quantitative bound: N₍<2₎ ≤ index − 5. For Lawson ξ_{g,1} (index 2g+3, Kapouleas–Wiygul [UNVERIFIED]) it
   gives N ≤ 2g − 2. That is weak, but it is finite and explicit.
4. A real route forward would be a sharper count: show that the 5 + N directions, together with the
   (index − 5 − N) directions MN's sweepout does not use, are incompatible. Concretely, compare against
   the Savo-type bound index ≥ c·(g+1) via harmonic 1-forms. The rotations' Killing fields lie in the
   NULLITY, so they do not interfere with this count.

**Next steps**
- DONE (builds, no sorry): `Inequalities/JacobiIndexCount.lean`. A finite-dim lemma: if a quadratic form is negative definite
  on a subspace V, then index ≥ dim V. Specialise it with the analytic Q(u) ≤ −∫|A|²u² as a hypothesis.
- Numerics DONE (`numerics/yau_jacobi_index.py`, 2026-12-13). The angle-defect |A|² = 2(1−K) overcounted
  (index 9 on the Clifford torus). Replaced by a 2-ring least-squares shape-operator fit with per-vertex
  sign-aligned normals (reflected pieces flip orientation). Clifford torus: |A|² ∈ [1.5, 2.3],
  μ = −3.97, −1.98×4 at n=16 (exact −4, −2×4). Index = #{μ < −0.3}, so that Killing-field nullity (μ≈0) is excluded:
  | surface | n=12 | n=16 | KW 2g+3 |
  |---|---|---|---|
  | ξ₁,₁ | 5 | 5 | 5 |
  | ξ₂,₁ | 7 | 7 | 7 |
  | ξ₃,₁ | 7 | 7 | 9 |
  | ξ₄,₁ | 9 | 9 | 11 |
  | ξ₂,₂ | 13 | 13 | — |
  | ξ₃,₂ | 15 | 19 | — |
  ξ₃,₁ and ξ₄,₁ are each missing one pair. That pair sits near 0 (−0.07 for ξ₃,₁ at n=16) and drifts negative as the
  mesh is refined, so it is probably a resolution effect. The slack index − 5 is then at least 2g − 2 for ξ_{g,1},
  against N₍<2₎ = 0. Route 4 has plenty of room, but the count alone cannot force λ₁ = 2. The size of the slack shows how much room route 4 has.

### Finer meshes (n = 16, 24) and h² Richardson extrapolation

| surface | λ₁ n=12/16/24 | λ₅ n=16 | λ₅ n=24 | λ₅ extrap. | m·(λ₅−2) |
|---|---|---|---|---|---|
| ξ₁,₁ | 2.016 / 2.007 / 2.003 | 4.020 | 4.007 | 3.997 | 2.00 |
| ξ₂,₁ | 2.023 / 2.010 / 2.003 | 3.039 | 3.028 | 3.019 | 2.04 |
| ξ₃,₁ | 2.029 / 2.013 / 2.004 | 2.694 | 2.682 | 2.673 | 2.02 |
| ξ₄,₁ | 2.031 / 2.019 / 2.006 | 2.524 | 2.513 | 2.505 | 2.02 |
| ξ₂,₂ | 2.009 / 2.005 / 2.002 | 4.327 | 4.311 | 4.298 | — |

- λ₁ − 2 drops about 4× as h halves (O(h²)) toward 0 from above. That fits λ₁ = 2 exactly.
- Extrapolated, λ₅(ξ_{m,1}) = 2 + 2/m to within about 2%. The earlier drift in m·δ_m was mesh error.
- Heat-trace fit at n=16 (dense eigh up to 6000 vertices; skipped at n=24): the fitted area improves slowly
  (Clifford torus: 17.3 → 18.4 → 19.2 against 19.73), but the fitted χ is still wrong (≈6 against 0).
  The constant term in Z(t) is not identifiable from a truncated mesh spectrum, so drop this diagnostic.

## 2026-12-13: Hersch / coordinate benchmarks, offline AIDE² run

- `benchmarks/yau_hersch_coordinate.json`: 8 sub-goals (Möbius denominator and sphere identity,
  1-D Brouwer via IVT, coordinate gradient sum via Bochner and via Parseval, g=3 product identity,
  g=6 reflection, Tang–Yan ∫F u = 0). All initial codes compile.
- Fixed the `--dry-run` path in `src/run_aide.py` (missing `extract_lean_block` import, prompt marker).
- Run `hersch_coord_20261213` (mock LLMs, 1 outer × 1 inner, log `plans/agents/hersch_coord_run.log`):
  Gen 0 valid_rate 0.0, meta −1.31. Gen 1 (UCB c 1.4 → 1.1) ACCEPTED: valid_rate 0.875, meta 3.35.
  gain 0.0. The mock only echoes code, so this checks the harness, not proof search. The verifier
  rejected a harness-reported gain of 15 on `hersch_mobius_sphere`. A real solve-rate number needs a
  live-model run.

## Symmetry-sector spectral gap (2026-12-13, `numerics/yau_sector_gap.py`, n=12)

Find commuting involutive isometries g of the mesh (signed permutations × rotations of the C1, C2 planes) and
generate (Z2)^r with them. Restrict Δ and the Jacobi form L to each character sector. The sector J-index totals reproduce
Kapouleas–Wiygul on ξ₁,₁ (5) and ξ₂,₁ (7). They undercount by the same pair as before on ξ₃,₁ and ξ₄,₁ (7, 9 vs 9, 11).
That this survives the sector splitting means it is a mesh effect, not an eigensolver artefact.

| surface | r | min over sectors of λ ≠ 2, minus 2 | m·gap |
|---|---|---|---|
| ξ₁,₁ | 4 | 2.040 | 2.04 |
| ξ₂,₁ | 3 | 1.054 | 2.11 |
| ξ₃,₁ | 4 | 0.710 | 2.13 |
| ξ₄,₁ | 3 | 0.540 | 2.16 |
| ξ₅,₁ | 4 | 0.435 | 2.18 |
| ξ₂,₂ | 3 | 2.344 | — |
| ξ₃,₂ | 3 | 1.607 | — |

- **Answer to option 1: the gap is not uniform.** gap ≈ 2/m along ξ_{m,1}, the same 2/m as λ₅ − 2 found earlier.
  The low mode sits in a sector with no coordinate functions; for even m it is the fully-even sector.
- So a Yau proof cannot run on "every non-coordinate sector has λ ≥ 2 + c" with c independent of the genus.
  It has to be a non-strict argument at λ = 2 (as in Choe–Soret's nodal argument), or c must depend on
  the focal ratio (ρ/W ~ 1/m, also matching 2/m). **Lead:** test gap·W/ρ ≈ const. Measured: ξ_{m,1}
  gap/(ρ/W) = 2.08, 2.01, 2.06, 2.13, 2.23 for m = 1..5. Roughly 2, but drifting up with m, so the focal ratio roughly
  predicts the gap. Conjecture to examine: λ_{next} − 2 ≳ 2ρ/W for embedded minimal Σ ⊂ S³.
- Caveats: n=12 only. The ξ₃,₂ sector bookkeeping flagged a λ ≈ 2.016 in the even sector without coordinate
  overlap (the projection test may miss rotated coordinates). Not Richardson-extrapolated.

### Finer meshes (n = 16, 24; h² Richardson extrapolation), ξ_{m,1}

| m | gap n=12/16/24 | extrap. | m·gap | gap/(ρ/W) |
|---|---|---|---|---|
| 1 | 2.040 / 2.015 / 2.006 | 1.998 | 2.00 | 2.03 |
| 2 | 1.054 / 1.038 / 1.027 | 1.019 | 2.04 | 1.94 |
| 3 | 0.710 / 0.693 / 0.682 | 0.673 | 2.02 | 1.95 |
| 4 | 0.540 / 0.523 / 0.513 | 0.506 | 2.02 | 2.00 |
| 5 | 0.435 / 0.425 / 0.414 | 0.405 | 2.02 | 2.07 |
| 6 | — / 0.357 / 0.348 | 0.341 | 2.04 | 2.18 |

- **m·gap = 2.02 ± 0.02 is stable.** Numerical conjecture: the smallest eigenvalue of ξ_{m,1} other than 2 is 2 + 2/m + O(1/m²)
  (exactly 4 on the Clifford torus). That is the clean law.
- gap/(ρ/W) drifts (1.94 to 2.18). ρ comes from n=32 focal runs that under-resolve the necks for large m, so the
  focal-ratio form of the conjecture is not confirmed; only "gap ~ ρ/W up to a bounded factor" is supported.
- Jacobi index at n=24 (sector totals): ξ₃,₁ = 9 and ξ₅,₁ = 11 now match KW 2g+3. ξ₄,₁ = 9 and ξ₆,₁ = 11
  are still short (KW 11, 15): the near-zero pairs resolve slowly with n.
- Next: identify the 2 + 2/m mode (which sector and what shape: a neck mode?), and check whether a
  catenoidal-neck model reproduces the 2/m rate.

### The 2 + 2/m mode (2026-12-13, `numerics/yau_gap_mode.py`, n=16; multiplicities from sector runs, n=24)

- **Simple and isolated:** across all sectors, m(λ−2) = 2.05, 2.05, 2.05, 2.07, 2.09 for m = 2..6 has multiplicity 1.
  The next eigenvalues above 2 have m(λ−2) ≈ 4m, i.e. λ ≈ 6. So the low spectrum is 0, 2 (×4, coordinates), 2 + 2/m (×1), then ≈ 6.
  For m = 1 it merges into the 4-fold λ = 4 of the Clifford torus.
- **Sector:** fully invariant for even m; for odd m it is odd under exactly one generator.
- **Not a neck mode:** the share of its L² mass in the top-10% |A|² region is 0.04–0.07%. It lives on the sheets,
  ~77% of the mass in {r₁ > r₂} (the side of C1 = {x₃ = x₄ = 0}). Its Fourier content in arg(x₁+ix₂) sits only at
  frequencies ≡ 2 mod 4 (2, 6, 10, with weights ≈ 0.36–0.47, 0.30–0.33, 0.22–0.31). So a catenoidal-neck model is the wrong
  model for the 2/m rate; drop that next step.
- Interpretation (hypothesis, untested): as m → ∞, ξ_{m,1} converges as varifolds to two great spheres. Each sphere
  carries its own 3-dimensional λ = 2 space. The 4 global coordinates use up 4 of those 6, and the 2 + 2/m mode is a surviving
  "relative" combination, split from 2 at rate 1/m by the m+1 necks coupling the sheets. One of the two
  expected extra modes is missing: it must have moved away from 2, which still needs explaining.
- Consequence for Yau: on this family the nearest threat to λ₁ = 2 approaches 2 from **above** at rate 2/m, through a
  sheet mode. A proof has to show that the necks' coupling pushes the relative modes up, never down.

### Limit model test (2026-12-13): the "open book" of 4 hemispheres

The naive two-separate-spheres picture predicts 6 modes at λ = 2 (4 coordinates + 2 extra). We see 5. **Corrected model:**
as m → ∞ the Q's on C2 are dense, so ξ_{m,1} is a Scherk-type desingularization of two great spheres crossing along
**C2**. Its limit is a book of 4 hemispherical pages H₁..H₄ (cyclic in arg(x₁+ix₂), spaced π/2) glued along C2. Conditions
on the spine: continuity, and the 4 normal derivatives summing to 0 (Kirchhoff). Eigenfunctions are either
(D) a hemisphere Dirichlet eigenfunction on each page with weights c, Σc = 0 (multiplicity 3 × Dirichlet mult.), or
(N) the same Neumann eigenfunction on every page.

| λ (limit) | (D): hemisphere Dirichlet, ×3 | (N): Neumann | predicted mult. | observed ξ₆,₁, n=24 |
|---|---|---|---|---|
| 0 | — | 1 | 1 | 1 |
| 2 | 1 (height fn) → 3 | 2 | **5** | **5**: 2.0×4, 2.35 |
| 6 | 2 → 6 | 3 | **9** | **9**: 5.76×2, 5.96×4, 6.47, 6.87×2 |
| 12 | 3 → 9 | 4 | 13 | ≥ 8 found below 12 (list incomplete above 12) |

- The 2 + 2/m mode is the (D) mode with alternating weights c = (1, −1, 1, −1): the height function over C2 with sign
  flipping page to page. This predicts both earlier observations. It vanishes on C2 = {r₁ = 0}, so its mass sits in
  {r₁ > r₂} (observed 77%). It is π-periodic and π/2-antiperiodic in arg(x₁+ix₂), so only frequencies ≡ 2 mod 4 appear (observed).
  The c = (1, 0, −1, 0) and (0, 1, 0, −1) weights are exactly x₃, x₄; the 2 (N) modes are x₁, x₂.
- **Status: the limit spectrum (multiplicities at 0, 2, 6) is confirmed.** Not explained yet: the sign and rate of the
  splitting. The alternating mode goes UP by 2/m, while the coordinates stay at exactly 2.
- **Next (where Yau lives on this family):** a matched-asymptotics / Scherk-cell computation of the first-order shift of
  the alternating mode. On each Scherk cell (period π/(m+1)) the alternating mode is odd across the cell's "wings". Expect
  δλ = (Dirichlet-to-Neumann defect of a Scherk cell) × (spine length 2π) / (page area), ∝ 1/m. A positive sign
  there is exactly the statement "neck coupling pushes relative modes up". Proving it in general = a
  desingularization-stable version of Yau.

### Scherk-cell shift of the alternating mode (2026-12-13, analytic + check against sector data)

**Cell problem.** Near C2 the surface is a Scherk tower sin z = sinh x sinh y, rescaled to period P = 2π/(m+1). Cross points
are spaced P/2 = π/(m+1), the Q-spacing. Its quotient by the period is the sphere minus the 4 points w ∈ {1, i, −1, −i},
with Gauss map g = w. Harmonic functions there with linear growth on the wings are Σ aᵢ log|w − wᵢ| (Σ aᵢ = 0).
The coordinates are x = α log|(w+1)/(w−1)| and y = α log|(w+i)/(w−i)|, with α = P/2π. On a flat wing, x has conjugate z, and
its period fixes α. The wings are asymptotic to y = 0 and x = 0 exactly (sinh y ~ sin z / sinh x), so the distance to the spine is t = x.

- **The alternating mode** (weights c = (1, −1, 1, −1)) is U = −α log|(w²−1)/(w²+1)|. On the wing at w → 1 it is
  U = t − α log 2 + o(1). By symmetry the same holds on each page with its sign: **U ≈ cᵢ (t − δ), δ = (P/2π) log 2 > 0.**
  So the Scherk core moves the effective Dirichlet spine outward by δ on every page.
- **The coordinates** x₃, x₄ (weights (1, 0, −1, 0), …) are U = −x exactly, so their shift is 0. That matches "they stay at 2".
- **Hadamard on a page:** h = sin(dist to C2) on a hemisphere, ∫h² = 2π/3, ∫_{C2} (∂ₙh)² = 2π. Shrinking the page by δ gives
  δλ = 2π·δ/(2π/3) = 3δ. **Prediction: λ − 2 = 3 ln 2 / (m+1) + O((m+1)⁻²), with 3 ln 2 = 2.079. The sign is positive.**

| m | λ−2 (extrap.) | 3 ln2/(m+1) | (m+1)(λ−2) |
|---|---|---|---|
| 3 | 0.673 | 0.520 | 2.69 |
| 4 | 0.506 | 0.416 | 2.53 |
| 5 | 0.405 | 0.347 | 2.43 |
| 6 | 0.341 | 0.297 | 2.39 |

Fit (m+1)(λ−2) = A + B/(m+1) on m = 3..6: A = 1.96, B = 2.9, against the predicted A = 3 ln 2 = 2.08 (6% off). The
second-order term is large, so the earlier "m·gap ≈ 2.02" flatness was partly coincidental. **Status: the leading
coefficient is consistent within the fit error, but m ≤ 6 cannot pin A to better than ~10%.** Needs m = 8–12, or the
O(1/m²) term computed.

**What this gives for Yau.** On Scherk desingularizations of two great spheres, the only near-2 relative mode
is shifted by +3δ, with δ = (P/2π) log 2 > 0. The positivity comes from the Scherk core's offset constant
(log-distance combinations), a property of the cell, not of the global surface. A general statement would be:
for any Scherk-type desingularization along a great circle, the alternating-sheet modes shift up by
(offset constant of the cell) × (period) × 3. That would give λ₁ = 2 for all large-m desingularizations, an
asymptotic version of Choe–Soret that does not use the reflection group. A rigorous proof needs the
matched-asymptotic error control (Kapouleas–Wiygul style), not just this formal expansion.

### Large-m check, m = 8, 10, 12 (n = 16, 24, h² extrapolated)

| m | λ−2 n=16 / 24 | extrap. | (m+1)(λ−2) | 3 ln2/(m+1) |
|---|---|---|---|---|
| 8 | 0.273 / 0.264 | 0.257 | 2.31 | 0.231 |
| 10 | 0.222 / 0.212 | 0.205 | 2.25 | 0.189 |
| 12 | 0.189 / 0.175 | 0.164 | 2.13 | 0.160 |

- Fits of (m+1)(λ−2) = A + B/(m+1): linear on m ≥ 3, 5, 6 gives A = 1.95, 1.94, 1.89. Quadratic fits are unstable
  (A = 1.9 → 1.2), so not usable. **A ≈ 1.9–1.95 against the predicted 3 ln 2 = 2.08: 6–9% low, and not converging toward it.**
- **The large-m data are under-resolved.** The n=16 → 24 change grows with m (0.009 at m=8, 0.014 at m=12), so the h²
  extrapolation is unreliable there. The sector Jacobi index at n=24 is 13, 15, 17 against KW 19, 23, 27. Fixed n per Lawson
  piece means fewer points per Scherk cell as m grows. The m=12 point (2.13) is the least trustworthy, and it drives A down.
- **Verdict:** the sign (+) and the 1/(m+1) rate are confirmed. The coefficient 3 ln 2 is neither confirmed nor refuted:
  the data favour about 1.9–2.0, and the resolution error at large m is the same size as the discrepancy. To settle it: refine
  near the necks (adaptive or n ∝ m), or compute the O(1/m²) term analytically. A missing piece of the cell
  computation (e.g. the curvature of the pages near the spine) could also account for ~7%.

### Refined rerun, n ∝ m (n = 3m, 4m; iters 6000; `benchmarks/yau_sector_gap_refined.jsonl`)

| m | λ−2 n=3m / 4m | extrap. | (m+1)(λ−2) | Jacobi idx (n=4m) vs KW |
|---|---|---|---|---|
| 6 | 0.354 / 0.346 | 0.337 | 2.36 | 11 / 15 |
| 8 | 0.262 / 0.258 | 0.253 | 2.28 | 15 / 19 |
| 10 | 0.207 / 0.210 | 0.213 | 2.35 | 17 / 23 |
| 12 | 0.175 / 0.177 | 0.179 | 2.33 | 21 / 27 |

- The earlier m=12 value (0.164 at fixed n) was a resolution artefact. With n ∝ m, (m+1)(λ−2) is flat at ≈ 2.33 for m = 6..12.
  A linear fit gives A = 2.31, B = 0.2, i.e. **11% above** 3 ln 2 = 2.08 (the fixed-n data were 6–9% below).
- **Still not converged:** for m = 10 and 12 the gap rises with n, the opposite of m ≤ 8, so the h² extrapolation is not in its
  asymptotic regime. The Jacobi index is still short of KW by 4–6. A likely cause is an unconverged discrete
  Plateau solve at large n (6000 iterations for up to 48² points per piece); plateau convergence was not logged in this run.
- **Verdict:** the sign (+) and the 1/(m+1) scaling are robust across all meshes. The constant lies in about [1.9, 2.35] depending on
  discretisation, which brackets 3 ln 2 = 2.08 but does not confirm it. Numerics with this mesh family cannot pin it down. Next options:
  (a) log/force Plateau convergence (Newton or more iterations) and recheck the index against KW; (b) compute the O(1/m) correction
  to the cell calculation analytically.

### Hand calculation: is the leading constant exactly 3 ln 2? Next correction (2026-12-13)

**Leading order: an audit of every O(P) source** (P = 2π/(m+1)):
1. Cell identification. The Q_j are the crossing points of the arcs P_iQ_j, i.e. the line crossings of
   sin z = sinh x sinh y at z ∈ πℤ. Q-spacing π/(m+1) ↔ Scherk spacing π gives scale s = 1/(m+1) and translation period
   P = 2π/(m+1) (z → z+π alone is a screw symmetry, not a translation). The wing angle is π/2, since the P_i are spaced π/2 on C1. ✓
2. Offset. With the 4 ends at the 4th roots of unity in cyclic order, the alternating mode is −α log|(w²−1)/(w²+1)|. Near end 1,
   c₁ log|w−w₁| + c₃ log 2 + (c₂+c₄) log √2 = c₁ log|w−w₁|, and t = α(log 2 − log|w−w₁|), so U = c₁(t − α ln 2). Here α = s,
   δ = P ln2 / 2π = ln 2/(m+1). ✓ The wing distance from the spine is √(x²+y²) = x + O(e^{−x/α}). ✓
3. Hadamard on a hemisphere: λ' = 3 per unit of inward displacement of the Dirichlet line (computed: 2π/(2π/3)). ✓
4. Other O(P) effects: none. Curvature of S³ and the λU source in the cell enter at O(P²). Page deviation from a great
   hemisphere decays like e^{−t/α}, so it is supported in an O(P) collar with O(P) amplitude, which gives O(P²) in λ.
**So formally A = 3 ln 2 exactly.** A value of A ≠ 2.08 would mean the matched expansion fails, not that a constant is missing.

**Next order, partial.** The exact Dirichlet eigenvalue of a spherical cap of radius π/2 − δ (ODE shooting) gives
λ = 2 + 3δ + c δ² with c = 2.843 (δ = 10⁻³; 2.848 at 3·10⁻³, 2.866 at 10⁻²). Hadamard alone contributes
B_H = c (ln 2)² = 1.37 to (m+1)(λ−2) = A + B/(m+1).

| m | 3ln2 + B_H/(m+1) | fixed n (extrap.) | n ∝ m (extrap.) |
|---|---|---|---|
| 6 | 2.27 | 2.38 | 2.36 |
| 8 | 2.23 | 2.31 | 2.28 |
| 10 | 2.20 | 2.25 | 2.35 |
| 12 | 2.18 | 2.13 | 2.33 |

- Agreement is within the spread between the two mesh families (≤ 0.15). The prediction sits between them at m = 10–12 and
  just below both at m = 6–8. That is consistent with a further positive B contribution of about 0.5–1.
- **Not computed:** the O(P²) cell terms, i.e. the S³-curvature correction to the Scherk cell and the inner λU source. Their
  effect on the offset needs a second-order inner problem on the Scherk quotient (Poisson equation with source ∝ U,
  solvable with the same log-potential basis). This is the remaining piece of B.
- **For Yau:** the leading coefficient is a formal identity, not a fit. The proof-relevant fact is δ = α ln 2 > 0, an
  exact property of the 90° Scherk cell. The rigorous content needed is the error control of the matched expansion.

### Remaining cell terms: order counting (2026-12-13)

Inner expansion u = s U₁ + s² U₂ + s³ U₃ (s = 1/(m+1), inner length t = θ/s, θ = distance to C2). Outer per page:
g'' − tanθ g' + λg = 0, g(δ) = 0, near the spine g = g₀ + g₁θ + g₂θ² + g₃θ³ with g₀ = −g₁δ = O(s),
g₂ = −λg₀/2 = O(s), g₃ = g₁(1−λ)/6. In inner variables this is s[g₀/s + g₁t] + O(s³t²) + O(s³t³).

- **Sources at relative order s in the cell: none.** The S³ curvature (the metric and the tanθ ≈ θ drift term) is relative O(s²).
  The λU term is relative O(s²). Scherk wings approach their planes like e^{−t}, and the pages differ from great hemispheres
  only in an e^{−t}-collar. So U₂ ≡ 0 (no growing harmonic is forced), and the first correction is U₃, which solves
  Δ_Scherk U₃ = −λU₁ + (curvature terms, linear in U₁).
- On the wings U₃ ~ cᵢ(−λt³/6 + … + e₁t + e₀) (possibly with log t). Its constant e₀ corrects the outer Dirichlet line by
  s³e₀/g₁. So **δ = s ln 2 + O(s³ log s)**, and the cell terms do not enter B.
- **Prediction to second order:** (m+1)(λ − 2) = 3 ln 2 + 2.843 (ln 2)²/(m+1) + O((m+1)⁻² log m) = 2.079 + 1.366/(m+1) + …
  This replaces the earlier guess of "a further +0.5–1 in B": by this counting there is none at that order.
- **Against the data:** prediction − data = −0.11, −0.08, −0.05, +0.05 (fixed n, m = 6, 8, 10, 12) and −0.09, −0.05, −0.15, −0.15
  (n ∝ m). The fixed-n residual crosses zero with no 1/m² pattern, and the refined residual does not shrink. Both are
  dominated by discretisation error (the Jacobi index is still 4–6 short of KW). **The analytic prediction is now
  complete to O(1/m²). The numerics are the weak link, not the expansion.**
- Status of rigour: formal matched asymptotics. Order counting assumes the inner problem has no growing homogeneous
  solutions beyond those used (true for the 4-ended Scherk quotient: the harmonic functions with at most linear growth are spanned
  by 1 and the 3 independent log-combinations Σaᵢ log|w−wᵢ|, Σaᵢ = 0).

### Error control of the Lawson data (2026-12-22)

- **Richardson on `lawson_convergence.json`** (`numerics/lawson_richardson.py`): observed order p ≈ 2.0 for
  ξ(1,1), ξ(1,2), ξ(2,2); 1.76–2.2 for ξ(3,3), ξ(1,4). Fitted limits L = λ∞ match Choe–Soret's exact 2 to
  1e-6…5e-5. ξ(1,8)'s error changes sign (pre-asymptotic), so the finest value is not error-controlled.
  Figure `visuals_lawson/lawson_richardson.png`.
- **Coordinate-sector gauge** (`numerics/lawson_sector_error_control.py`): in each ξ(m,1) sector-gap run the
  coordinate sector has exact eigenvalue 2. Its computed value is off by +0.003…+0.012 at coarse meshes and by
  −0.007…−0.018 at the finest (m ≥ 8). That error grows with n, so the finest meshes are the least accurate:
  direct evidence of an unconverged discrete Plateau solve, not FEM error. (m+1)·|coord error| = 0.1–0.24, the
  same size as the prediction–data gap. **The current data cannot test 3 ln 2 + 1.366/(m+1) at the ±0.2 level.**
  Subtracting the coordinate error (gauged gap) widens the scatter, so the error is not a uniform shift.
- **Next:** log the Plateau residual and run to a tolerance (not a fixed 6000 iterations) before any further
  extrapolation. Use the coordinate eigenvalue = 2 as the acceptance test (|λ_coord − 2| < 1e-3).
- **Lean:** `Takahashi.lambda1_le_of_rayleigh` (averaging step of λ₁ ≤ n). This is an upper bound only and
  makes no progress on the lower bound λ₁ ≥ n.
