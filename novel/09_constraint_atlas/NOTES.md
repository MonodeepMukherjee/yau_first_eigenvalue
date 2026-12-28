# 09 Constraint atlas: where a counterexample could live
Setup. Σ ⊂ S³ closed embedded minimal, genus g, area A, unit normal N, not an equator, and
λ₁ = 2−δ, δ > 0. J = −Δ−|A|²−2 (the symbol |A|² is the second fundamental form). Eigenvalues of J: μ₁<μ₂≤…
## Ingredients
| | statement | status |
|---|---|---|
| CW/DSS | λ₁ ≥ 1 + a/(Λ⁶+b), Λ = max\|A\| (Duncan–Sire–Spruck, arXiv 2308.12235) | confirmed online |
| YY | λ₁A ≤ 8π⌊(g+3)/2⌋ | confirmed (quoted in arXiv 2106.00627) |
| Ros | g = 3: λ₁A ≤ 16(4−√7)π | confirmed (same) |
| KV | λ₁A ≤ 2π/(13−√15)·(g+(33−4√15)⌈5g/6⌉+4(41−5√15)) (Thm 1.2) | confirmed (same) |
| Savo | index ≥ g/3 + 4 (b₁ = 2g; Thm 5 of arXiv 1601.08152) | confirmed (quoted there) |
| Sévennec | mult(λ₁) ≤ 2g+3, g ≥ 2 | confirmed in search snippet only |
| MN | A ≥ 2π² for g ≥ 1 | from memory |
| Almgren, Brendle | g = 0 equator; g = 1 embedded: Clifford | from memory |
| Ros two-piece | {x·a>0}∩Σ is connected, Σ embedded | from memory |
B(g) = least of YY, Ros, KV. (KV's per-genus optimised table is sharper for some g; not used.)
## Results (PROVED, given the ingredients)
1. **Genus ≥ 2** (Almgren, Brendle: λ₁ = 2 for the equator and Clifford torus).
2. **Window.** 2π² ≤ A < B(g), since λ₁ > 1 and λ₁A ≤ B. Also δ ≥ 2 − B(g)/A, so A > B(g)/2
   *forces* λ₁ < 2; Yau implies A ≤ B(g)/2. B/π: 16 (g=2), 21.668 (3), 24 (4), 32 (5).
   Area gives a lower bound on δ, never an upper one. The only upper bound is DSS.
3. **Curvature.** Gauss: K = 1−|A|²/2, so ∫|A|² = 2A − 2·2π(2−2g) = 2A + 8π(g−1). With A ≤ B/λ₁,
   mean|A|² ≥ 2 + 8π(g−1)λ₁/B(g). As g→∞ the floor tends to 2 + 2.3418λ₁: at least 4.342 for
   any surface, at least 6.684 if Yau holds. So mean|A|² < 2+16π(g−1)/B(g) forces λ₁ < 2.
4. **Second Jacobi eigenvalue.** μ₂ ≤ −mean|A|² = −2 − 8π(g−1)/A. Proof: let ψ>0 be the ground
   state. By Hersch's degree argument some Möbius F of S³ has ∫ψ F_i(x) = 0 for i = 1..4. Then
   μ₂A ≤ ΣQ(F_i) = 2 Area(F(Σ)) − ∫(|A|²+2), and Area(F(Σ)) ≤ ∫(1+H²) = A by conformal
   invariance of ∫(1+H²). Equality for equator and Clifford. (The method is El Soufi–Ilias, from memory.)
   With 3: μ₂ ≤ −2 − 8π(g−1)λ₁/B(g).
5. **Index ≥ max(6, 5+m₁, ⌈g/3+4⌉)**, m₁ = mult(λ₁).
   6: for g ≥ 2, μ₁<μ₂<−2 by 4, and J⟨N,a⟩ = −2⟨N,a⟩ adds 4 dimensions (⟨N,a⟩≡0 gives
   A(aᵀ)=0, so aᵀ=0 on an open set, impossible). This holds without assuming a counterexample.
   5+m₁: on span{1, E_{λ₁}, x₁..x₄}, dimension 5+m₁, Q(u) ≤ −∫|A|²u² < 0. Counting all of the
   spectrum: a counterexample has at most index−5 eigenvalues in (0,2).
6. **Nodal domains are spread out.** If λ < 2 is an eigenvalue, no nodal domain U of f lies in a
   closed hemisphere. Proof: if x·a ≥ 0 on U then x·a > 0 there (superharmonic, not ≡0), and
   Barta with −Δ(x·a) = 2x·a gives λ₁ᴰ(U) ≥ 2 > λ. Equivalently 0 ∈ int conv(U). By two-piece,
   for every a both signs of f occur in the connected set {x·a>0}, so the nodal set of f also
   meets every open hemisphere.
7. **Reflections.** If Σ is invariant under reflection in {x·a=0}, every eigenfunction with λ<2
   is even: an odd one vanishes on x·a=0, so 6's Barta step on {x·a>0} gives λ ≥ 2. So E_{λ₁} is
   fixed by the whole reflection group of Σ. (This is the first step of Choe–Soret, from memory.)
## Checks (NUMERICAL, stored Lawson spectra in results_lawson/)
Finite-element, uncertified. Gauss–Bonnet holds to 5e-11 on 80
surfaces (it is built into the mesh, so this only checks the formula). Item 4: the stored window
reaches μ₂ on two surfaces only: Clifford −2.0006 against −2 (equality case), ξ_{2,1} (genus 2)
−4.6086 against −3.1473. Exact check on equator and Clifford: equality. Computed index exceeds
the floor by at least 1 everywhere (7 against 6 at genus 2). No convergence study was run here.
From about genus 16 the stored index of ξ_{g,1} falls below the known 2g+3 (Kapouleas–Wiygul, from
memory): those stored indices are under-resolved.
## Vacuous or weak
- MN's 2π² is below B(g) for every g ≥ 2, so **no genus is excluded**, and any δ in (0,1) up to the
  DSS term survives. DSS moves the floor off 1 by about 1.6e-5 at best (Λ²=2).
- 2 is closest to biting at genus 2: ξ_{2,1} has A = 21.906 against B(2)/2 = 8π = 25.133 (87%), so a
  genus-2 embedded example with A > 8π would disprove Yau. Higher-genus Lawson: ≤ 72%.
- Embedded Gauss map test: x∧N has mean zero (flux of Killing fields) and energy ∫(|A|²+2),
  giving λ₁ ≤ 4 + 8π(g−1)/A. Weaker than λ₁ ≤ 2, so vacuous.
- 5+m₁ beats 6 only if m₁ ≥ 2. Courant's two nodal domains add nothing alone.
## NOT established
Yau's conjecture, any genus, or an upper bound on δ from area. Novelty of 4–6 was not searched for.
