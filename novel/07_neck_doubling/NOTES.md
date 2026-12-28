# 07 Neck doublings: can thin necks push lambda_1 below 2?
**Setup.** Doubling of the equator S^2: sheets at height ±φ joined by necks of waist τ_i at p_i. A catenoid end is
τ arccosh(r/τ) ~ τ log(2r/τ), so (Δ+2)φ=0 off the p_i with φ = τ_i log(2r/τ_i)+o(1) ("matching"). This forces
φ = 2πΣτ_jG_2(·,p_j)+ℓ, ℓ linear, Στ_ip_i=0. A sheet-antisymmetric mode is odd across each catenoid, so (Δ+μ)u=0,
u = c_i log(2r/τ_i)+o(1): the same condition. So u=φ, μ=2 is always a solution (it is x_4).
With 2πG_μ ~ log r + R_μ, modes are the kernel of M(μ)_ij = 2πG_μ(p_i,p_j) (i≠j), M_ii = R_μ - log(2/τ_i).

**Theorem A (PROVED, model).** If matching holds, all τ_i>0, and the caps D_i about p_i of angular radius
θ_i=2arctan(τ_i/4) are disjoint, there is no antisymmetric mode with μ in (0,2). No symmetry, equal necks, force
balance or positivity of φ is assumed. *Proof.* (1) If c=0, u is a smooth eigenfunction, impossible for μ in (0,2).
(2) M' = -(2π) x Gram matrix of the G_μ(·,p_i) < 0, so N(μ), the number of positive eigenvalues of M, is nonincreasing, and
modes in (0,2) number N(0+)-N(2-). (3) N(0+)=1: M = J/(2μ)+A_0+O(μ), J all ones. For Σc=0, c·A_0c =
Σ_{i≠j}c_ic_j log|p_i-p_j| + Σc_i^2 log(τ_i/2). Put mass c_i uniformly on ∂D_i. As Δlog|x-p|=-1/2 off p, the mean over ∂D_i
is the centre value + f_i, f=log cos(θ/2). The energy ∬log|x-y| is then Σ_{i≠j}c_ic_j(log|p_i-p_j|+f_i+f_j)+
Σc_i^2(log(2sin(θ_i/2))+f_i), and Σc=0 turns it into c·A_0c since 2tan(θ_i/2)=τ_i/2. Zero-mass log energy is <0.
(4) N(2-)>=1: Στ_ip_i=0 removes the pole at 2, so τ·M(2)τ = -Στ_iℓ(p_i) = 0, hence τ·M(μ)τ>0 for μ<2. So N(0+)-N(2-)<=0. ∎
Same count: if the p_i span R^3, μ=2 is simple. If all p_i lie on a great circle, the linear function vanishing there
is a second antisymmetric mode at 2.

**Theorem B (PROVED, any base surface S).** If φ>0 on Ω⊂S, (Δ+|A|^2+2)φ=0, then for f in C_c(Ω) smooth
∫|∇f|^2 = ∫(|A|^2+2)f^2+∫φ^2|∇(f/φ)|^2 >= 2∫f^2. So φ>0 (embeddedness) keeps the Dirichlet sheet mode >=2 for every base.

**Theorem C (PROVED, exact surfaces, any n).** M^n in S^{n+1} closed embedded minimal, not totally geodesic, invariant under
reflection in {x=0}: each odd f has ∫|∇f|^2 >= n∫f^2. *Proof.* f vanishes on M∩{x=0}, whose points are fixed, so f is in
H^1_0 of {x>0}; there x>0 and Δx=-nx; use the identity in B. ∎ Overlaps Choe-Soret's argument and does not need Ros's
two-piece property (both from memory); probably known. Hence λ_1<n can only occur in the EVEN sector.

**Lemma D (PROVED).** M^2 in S^3 as in C but without symmetry: x_1..x_4 are independent with eigenvalue 2. If at most 4 nonconstant
eigenvalues (with multiplicity) lie below 2+ε, then λ_1=2. In C it suffices that at most 3 nonconstant EVEN ones do.
HEURISTIC use: in the limit the even spectrum is that of S^2 (0,2,2,2,6..), the cluster at 2 is filled by x_1,x_2,x_3, and so
λ_1=2 for thin-necked reflection-symmetric doublings. Spectral convergence is NOT proved here.

**Symmetric sector, asymmetric sheets.** (φ_+ + φ_-)/2 has no log poles, so it is linear, a rotation: at this order the
doubling is reflection symmetric for any neck set. Even modes have no log term, so they stay at 0,2,2,2,6.

**Numbers (NUMERICAL, results.json).**
- 8 arrangements (platonic 4-20, ring, poles+ring, poles+2 force-balanced rings): μ=2 to 2e-7, N=1 on all of (0,2).
- 159 of 160 random neck sets could be matched (τ ratio up to 11, force not balanced): none has a mode in (0,2).
- Detuning τ->sτ: dμ/dlog s = 2πΣτ^2/∫φ^2 at s=1. Octahedron μ = 0.80, 1.39, 2, 3.35 at s = 0.1, 0.5, 1, 2;
  icosahedron 1.14, 1.63, 2, 2.58. With arbitrary sizes, 113 of 160 random sets fall below 2, exactly when M(2) is
  negative on {Σc_ip_i=0}. So the model does go below 2, but only by breaking matching, i.e. minimality.
- Clifford torus, k x k necks, k=3..8: φ solves (Δ+4)φ=0 and the lowest antisymmetric mode is 4, not 2 (consistent with B).
- FAILED SHORTCUT: flat sheets with free (Neumann) holes of radius τ give even eigenvalues 1.877 (6 necks), 1.996 (12), below 2.
  This is an O(τ^2) artefact of dropping the catenoid and sheet metric: on an exact surface x_1..x_3 have eigenvalue 2.

**Checks.** G_μ against its l-series 1e-12; P1 finite elements on S^2: 2.0047, 2.0012 (4x points); elements on {φ>0}, no point
model: 2.0256, 2.0067, 2.0017 (6 necks); elements with Dirichlet discs match the detuned curve (error O(τ^2): 0.006 at s=1).
In 5 of the 159 random sets φ<0 somewhere beyond 1.3θ_i; every such grid point joins to a neck along φ<0 (up to 2.1θ_i):
nodal ovals stretched by large unbalanced force, so those five are poor models of embedded surfaces.

**Not established.** Existence of the surfaces: the smallest neck counts (τ=0.44, 0.20) are not in the thin-neck regime. The point
model also has m modes at μ ~ -1/τ^2, outside its range of validity, so "lowest" means lowest positive. Nothing excludes an
even mode below 2 when necks are not thin; this does not prove Yau for any new surface.
**Prior art (from memory).** Kapouleas, Kapouleas-McGrath (linearised doubling, sphere/torus); Choe-Soret; Ros.
