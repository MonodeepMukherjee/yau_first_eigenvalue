# Carlotto–Schulz hypertori: large-n limit, and a barrier proof of λ₁ = 2n−1 for every n ≥ 2
## Setup
M = S^{n-1}×S^{n-1}×S¹ ⊂ S^{2n}, profile (r,θ,α)(t), weight w = (sin²r sin2θ)^{n-1}, Lu = (wu')'/w.
Input from Carlotto–Schulz (arXiv:2109.11768). Their Lemma 3.1 (statement checked in the arXiv
HTML, all n≥2) gives the signs in (H). Their Thm 1.1 gives an arc reaching r=π/2 and α=0 together
(its proof was not readable to us in full). The reflections then follow from ODE uniqueness: the
system is invariant under both reflections and the arc meets both mirrors orthogonally. So the profile is a quarter arc t∈[0,Q], Q = T/4, reflected in {θ=π/4}
and {r=π/2}. It has r(0)=r₀, θ(0)=π/4, α(0)=−π/2, r(Q)=π/2, α(Q)=0, and on it
(H) 0<r≤π/2, 0<θ≤π/4, −π/2≤α≤0, with r increasing and θ decreasing.
## Theorem (PROVED given (H)). λ₁(M) = 2n−1 for all n ≥ 2, with multiplicity exactly 2n+1
1. **Barrier.** Put ψ = π/4−θ. The profile ODE gives the identities (checked in sympy by run.py)
   −L cos r = (2n−1)cos r,   −Lψ = [(2n−2)tan2ψ − sin2α cos r]/sin²r.
   By (H), −sin2α cos r ≥ 0 and tan2ψ ≥ 2ψ, so **−Lψ ≥ (4n−4)ψ**, and 4n−4 > 2n−1 for n ≥ 2.
2. **Harmonic blocks.** On f(t)Y_i(y)Z_j(z), −Δ_M acts as L_ij = −L + i(i+n−2)/(sin²r cos²θ)
   + j(j+n−2)/(sin²r sin²θ). The coordinate functions give L₁₀(sin r cosθ) = (2n−1) sin r cosθ.
   This function is positive, so it is the ground state. Same for L₀₁. Every other (i,j)≠(0,0)
   has a strictly larger potential, so its spectrum is > 2n−1.
3. **Block (0,0).** L commutes with both reflections, so split by parity into problems on [0,Q],
   with D/N = Dirichlet/Neumann at (t=0, t=Q):
   - ND: cos r > 0 on [0,Q) is the ground state, so the lowest eigenvalue is 2n−1 (simple).
   - DN: ψ>0 on (0,Q], ψ(0)=0, ψ'(Q)=0. Let u>0 be the ground state, with eigenvalue μ. Then
     0 = ∫w(uLψ−ψLu) gives ∫wu(−Lψ−μψ)=0, so μ ≥ 4n−4 > 2n−1 (Barta).
   - DD: lowest eigenvalue > that of DN.
   - NN: the lowest is 0 (constants). The next eigenfunction has one zero t₀∈(0,Q), so its
     eigenvalue is the ND value on [0,t₀], which is > 2n−1 by domain monotonicity.
4. So the nonzero spectrum starts at 2n−1, attained once in (0,0) and n times each in (1,0),(0,1). ∎

**Corollary (PROVED given (H)).** Perdomo's z (z(Q)=1, z'(Q)=0, run over one period) satisfies
z'(Q+T) = 4A/cos r₀, A = z one quarter period away from Q. A>0: a zero in [0,Q) would give a DN
eigenvalue 2n−1 on a subinterval, against step 3. The formula is the product of quarter-period maps.
## Large-n limit
With r=π/2+ρ/√n, θ=π/4+φ/√n, t=s/√n, w → exp(−f), f = ρ²+2φ². Formal limits of the ODEs:
ρ'=cosα, φ'=sinα, α'=−4φcosα+2ρ sinα; and z''−f'z'+2z=0.
- The limit profile is a closed geodesic of the weight e^{−f}: a soliton for an ANISOTROPIC Gaussian,
  not an Angenent curve (weight r^{k}e^{−|x|²/4}) and not an Abresch–Langer curve (isotropic).
- PROVED for any such curve with the (H) signs: −L_f ρ = 2ρ and −L_f φ = 4φ exactly, so the same
  parity argument gives first drift eigenvalue 2 and competing θ-odd eigenvalue 4.
- NUMERICAL: ρ₀=0.4841537, scaled T/4=0.9268454, **z'(T)/√n → 3.500797**. A cubic fit to n=20…1000
  gives 3.5007973 − 0.0726/n + 0.753/n² (direct limit ODE: 3.5007973).
- HEURISTIC: convergence of the profiles as n→∞ is seen numerically, not proved. The theorem
  above does not use it; it replaces "asymptotics for large n + computation for small n".
## Checks (run.py → results.json)
- NUMERICAL z'(T) = 5.81879 (n=2), 6.30013 (n=3), 35.0015 (n=100): matches Perdomo's table.
- 4A/cos r₀ agrees with direct integration to about 1e-10 relative; profile closure error < 5e-12.
- min of −Lψ/((2n−1)ψ) on the arc: 1.747 (n=2), rising to 2. Lowest θ-odd eigenvalue: 6.847 (n=2)
  against the proved bound 4 and the Yau value 3. The computed r-odd one is 2n−1 to 1e-9.
- Full-circle blocks, no parity used: (0,0),(1,0),(0,1) give 2n−1; (1,1),(2,0) exceed 2(2n−1).
- Known case: the solver gives 20.000000 for the degree-2 mode on the equator of S^10 (exact 4n=20).
- Convergence, n=2, N=150/300/600: 3.423316, 3.423338, 3.423344 (second order).
- One shooting root on a 25-point scan ρ₀∈[.05,2] for n=2, 10, ∞.
## Not established / caveats
- This is Yau's conjecture for ONE explicit family only. It says nothing about general embedded M.
- The proof is new to this session and has had no outside review. No Lean formalization yet.
- It needs (H). For a hypothetical O(n)×O(n) example without both reflections it does not apply.
- Uniqueness of r₀(n) is not proved; the theorem holds for every solution satisfying (H).
## Prior art
Perdomo 2508.09104 (criterion z'(T)>0) and 2606.16980 (floating point, 2≤n≤260): the sources found
leave all n open. Cheng–Lai–Wei 2612.33112 (20 Dec 2026) prove uniqueness of the embedded
O(p)×O(q)-invariant S^{p-1}×S^{q-1}×S¹; the part we could read has no eigenvalue statement. Choe–Soret use reflection symmetry for Lawson-type surfaces (from memory). One web
search found no all-n proof. Zeng 2508.06123 claims the full conjecture; not checked here.
Table mismatch: Part II lists 11.6129 at n=10 and 54.5678 at n=200. We get 11.0755 and 49.5039, and
find those printed values at n=11 and n=243, so its rows look mislabelled (signs unaffected). Our
r₀(2)=1.2321505 agrees with its §5.1 (1.2321501), not its Table 1 (1.2320725).
