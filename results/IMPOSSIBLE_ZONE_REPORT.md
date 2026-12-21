# Impossible-zone search: embedded minimal Σⁿ ⊂ Sⁿ⁺¹ with n/2 < λ₁ < n

Pipeline: `scripts/impossible_zone.py`; tests: `tests/test_impossible_zone.py` (5 tests, all pass).
Data: `impossible_zone_sweep.csv`, `summary_metrics.json`. Figures: `visuals/spectral_gap_landscape.png`,
`visuals/eigenfunction_nodal_3d.png`, `visuals/mesh_convergence_and_reilly_defect.png` (300 DPI).
Runtime ≈ 262 s on a laptop.

## Bottom line

**No candidate entered the zone (n/2, n).** Every minimal surface tested has λ₁ = 2 within its
discretization error (smallest value found: 1.9986). That was expected: the
families this search could target are already **proven** to have λ₁ = n, so the numerics confirm
known theorems and cannot produce counterexamples:

* Lawson ξ_(m,k) and Karcher–Pinkall–Sterling surfaces: λ₁ = 2 (Choe–Soret 2009).
* Clifford / isoparametric hypersurfaces, e.g. S¹(√⅓)×S²(√⅔) ⊂ S⁴: λ₁ = n (Tang–Yan 2013).
* Upper bound λ₁ ≤ n always holds, because the coordinate functions satisfy Δx = −n x.
  The lower bound λ₁ ≥ n/2 is Choi–Wang (1983).

The only surfaces that entered (1, 2) were the **non-minimal** necked proxies. When the optimizer
paid a penalty for mean curvature, it was driven back to the Clifford torus.

## 1. Calibration (cotangent DEC + shift-invert Lanczos, `eigsh`)

| mesh | vertices | abs. error vs λ₁ = 2 |
|---|---|---|
| icosphere | 162 | 9.2e-05 |
| icosphere | 642 | 8.1e-06 |
| icosphere | 2562 | 6.4e-07 |
| icosphere | 10242 | 4.9e-08 |
| Clifford torus | 256 | 3.6e-15 |
| Clifford torus | 1024 | 1.1e-14 |
| Clifford torus | 4096 | 5.4e-14 |
| Clifford torus | 16384 | 2.5e-13 |

The sphere error falls with slope ≈ 3.7 in h. The Clifford result is exact at every resolution:
on the uniform chordal grid the cotangent stencil is the 5-point stencil, and its eigenvalue for
cos u is exactly (2 − 2cos Δ)/(2 sin²(Δ/2)) = 2. So that check tests the matrix assembly, not
the convergence rate.

## 2. Lawson surfaces ξ_(m,k), genus 1–10 (closed surfaces, not symmetry sectors)

Method:
1. Solve the Plateau problem for Lawson's geodesic quadrilateral P₁Q₁P₂Q₂ (boundary fixed). The
   solver is an implicit fixed-point iteration for ΔX = −2X on S³, keeping the iterate with the
   smallest |H|.
2. Close the surface by Schwarz 180° rotations about the boundary geodesics. This gives
   2(m+1)(k+1) copies, and the Euler characteristic of the resulting mesh reproduces genus mk
   in every case.
3. Solve the full spectrum at two resolutions and apply Richardson extrapolation. The error
   column is |λ_extrap − λ_coarse|, a conservative estimate.

| surface | genus | copies | mesh genus | vertices | area | λ₁ | err | next λ | u₁ non-linear residual | patch sup\|H\| | Morse index (literature) |
|---|---|---|---|---|---|---|---|---|---|---|---|
| ξ_{1,1} | 1 | 8 | 1 | 6728 | 19.734 | 2.0000 | 6.1e-04 | 3.993 | 2.6e-04 | 0.005 | 5 |
| ξ_{2,1} | 2 | 12 | 2 | 10090 | 21.913 | 2.0001 | 4.5e-03 | 3.018 | 3.2e-04 | 0.011 | 7 |
| ξ_{3,1} | 3 | 16 | 3 | 13452 | 22.840 | 1.9997 | 1.1e-02 | 2.673 | 4.5e-04 | 0.021 | 9 |
| ξ_{4,1} | 4 | 20 | 4 | 16814 | 23.364 | 1.9988 | 1.9e-02 | 2.505 | 5.8e-04 | 0.060 | 11 |
| ξ_{5,1} | 5 | 24 | 5 | 20176 | 23.711 | 1.9986 | 3.1e-02 | 2.405 | 7.8e-04 | 0.110 | 13 |
| ξ_{6,1} | 6 | 28 | 6 | 23538 | 23.967 | 1.9990 | 5.1e-02 | 2.341 | 9.4e-04 | 0.162 | 15 |
| ξ_{2,2} | 4 | 18 | 4 | 15132 | 26.959 | 2.0000 | 7.5e-04 | 4.300 | 2.3e-04 | 0.011 | — |
| ξ_{3,2} | 6 | 24 | 6 | 20174 | 29.720 | 1.9995 | 4.7e-03 | 3.565 | 2.7e-04 | 0.025 | — |
| ξ_{4,2} | 8 | 30 | 8 | 25216 | 31.388 | 1.9992 | 1.1e-02 | 3.154 | 3.5e-04 | 0.046 | — |
| ξ_{3,3} | 9 | 32 | 9 | 26896 | 34.239 | 2.0000 | 1.2e-03 | 4.202 | 3.5e-04 | 0.042 | — |
| ξ_{5,2} | 10 | 36 | 10 | 30258 | 32.501 | 1.9992 | 2.0e-02 | 2.909 | 5.0e-04 | 0.066 | — |

* For every surface, u₁ is a restriction of a linear function to within 10⁻³: the first
  eigenspace is spanned by the coordinate functions, and λ₁ has multiplicity 4.
* For ξ_(g,1), the area rises toward 8π (the limit of two orthogonal great spheres).
* For ξ_(g,1), the next eigenvalue above the coordinate cluster falls from 3.99 (g=1) to 2.34
  (g=6) but stays above 2.
* Morse indices are quoted, not computed: 2g+3 for ξ_(g,1) (Kapouleas–Wiygul), and n+3 for the
  Clifford hypersurfaces. "—" means the index is unknown.
* Patch sup|H| is concentrated at the corners of the quadrilateral and decreases under
  refinement.

An earlier attempt used independent Dirichlet/Neumann conditions on the four edges of a single
patch. It produced spurious eigenvalues ≈ 1: those reflection characters don't descend to the
closed surface. This is why the pipeline unfolds the full surface.

## 3. Adversarial search: necked Clifford tori

The family puts 1–3 Gaussian pinches of radius ratio ε on the Clifford torus and projects the
result to S³. It is **not minimal** for ε < 1.

* Without any constraint, λ₁ drops through the zone and below the floor n/2. The minimum found
  was λ₁ = 0.343 at ε = 0.05 (2neck),
  where sup|H| = 7.25. Narrow necks give a small Cheeger constant, so λ₁ → 0.
* Differential evolution (288 evaluations) minimized λ₁ + 10·sup|H| over (ε, width, number of
  necks). It converged to ε = 0.99996, which is the Clifford torus, with objective
  2.0011. Inside this family, the neck mechanism lowers λ₁ only by leaving
  minimality.

## 4. n = 3 in S⁴

These are analytic only:
* Equator S³: λ₁ = 3.
* Minimal Clifford hypersurface S¹(√⅓)×S²(√⅔): λ₁ = min(1/r₁², 2/r₂²) = 3, volume ≈ 30.39.

No 3-dimensional meshes were built.

## 5. Not done (scope limits, stated plainly)

* **Steklov / Dirichlet-to-Neumann and Bochner–Reilly defect on Ω₁, Ω₂:** not computed. These
  need volume meshes of the two regions of S³. The right panel of Figure 3 shows the Choi–Wang
  slack λ₁ − n/2 instead; it equals 1 everywhere to 4 decimals.
* **Numerical Jacobi operator / Morse index:** not computed. The index values are quoted from
  the literature.
* **Karcher–Pinkall–Sterling surfaces and genuine minimal Clifford-torus doublings**
  (Kapouleas–Yang, Wiygul): not built.
  * The KPS surfaces are covered by Choe–Soret.
  * The doublings are among the families where λ₁ is, to our knowledge, less settled, so they
    are the natural next target.
* **n = 3 numerics:** none.

## 6. Why entry into (n/2, n) is obstructed for what was tested

* **Symmetry (Choe–Soret):** for surfaces built by reflecting a fundamental polygon, a first
  eigenfunction can be chosen to respect the reflections. The nodal-domain arguments then force
  λ₁ = 2. The linear-fit residuals above show this numerically: u₁ is linear.
* **Minimality vs. necks:** small λ₁ needs a small Cheeger constant, which means thin necks
  separating large area. Catenoidal necks in S³ are not compatible with the |H| = 0 constraint
  in the crude family tested (§3). Sufficiently many symmetric necks, as in Lawson, keep
  λ₁ = 2.
* **Choi–Wang's ½:** the floor comes from applying Reilly's formula on the side Ω of Σ with
  Ric = 2 > 0, using one domain only. Closing the gap requires using both Ω₁ and Ω₂, or the
  structure of the coordinate eigenspace. That is the open part of Yau's conjecture, and this
  numerical run does not address it.
