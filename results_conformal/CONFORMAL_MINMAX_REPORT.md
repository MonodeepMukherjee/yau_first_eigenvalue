# Conformal Willmore–Hersch, min-max sweepouts and inequality search for Yau's first-eigenvalue conjecture (n = 2)

> **Status: numerical experiment. Nothing here proves Yau's conjecture.** For the Lawson ξ_{m,k} and Karcher–Pinkall–Sterling surfaces, λ₁ = 2 is already a theorem (Choe–Soret 2009), so the minimal-surface rows re-test known cases. They do not explore new territory.

Reproduce: `.venv/bin/python scripts/attacks/conformal_minmax_attack.py` (runtime 121.9 s). Tests: `.venv/bin/python -m pytest tests/test_conformal_minmax.py`.

![landscape](../visuals_conformal/conformal_hersch_flow_landscape.png)

## 1. Mobius-balanced eigenvalues at the critical points

| surface | g | vertices | Area | λ₁ (FEM) | λ₁ (Richardson) | mult | Morse index | near-null | nodal dom. | \|ξ*\| | Hersch bound | max A(φΣ)/A | Yang–Yau λ₁A/8π⌊(g+3)/2⌋ |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| equator | 0 | 1500 | 12.5402 | 2.0052 | 2.0052 | 3 | 1 | 3 | 2 | 2.7e-08 | 2.0053 | 1.00000 | 1.000 |
| Clifford | 1 | 3249 | 19.7192 | 2.0041 | 2.0041 | 4 | 5 | 4 | 2 | 1.1e-15 | 2.0041 | 1.00000 | 0.786 |
| xi_2,1 | 2 | 1198 | 21.8348 | 2.0159 | 2.0159 | 4 | 7 | 6 | 2 | 1.8e-16 | 2.0230 | 1.00000 | 0.876 |
| xi_3,1 | 3 | 1596 | 22.7325 | 2.0158 | 2.0158 | 4 | 9 | 6 | 2 | 5.8e-16 | 2.0262 | 1.00000 | 0.608 |
| xi_4,1 | 4 | 1994 | 23.2355 | 2.0161 | 2.0161 | 4 | 11 | 5 | 2 | 3.7e-16 | 2.0280 | 1.00000 | 0.621 |
| xi_5,1 | 5 | 2392 | 23.5731 | 2.0147 | 2.0147 | 4 | 13 | 5 | 2 | 2.0e-15 | 2.0284 | 1.00000 | 0.472 |
| xi_6,1 | 6 | 2790 | 23.8239 | 2.0121 | 2.0121 | 4 | 15 | 2 | 2 | 9.3e-15 | 2.0282 | 1.00000 | 0.477 |

**Observations.**

* Minimal surfaces with FEM λ₁ in the strip (1, 2 − 0.05): **none**. Every critical point sits at λ₁ = 2 to within discretisation error. Its multiplicity is at least 4, which is the span of the coordinate functions.
* By symmetry the Hersch balancing point is ξ* = 0 for all of them, so the discrete Hersch Rayleigh quotient reproduces λ₁ ≤ 2. Maximising the area over the Möbius orbit returns the surface itself, consistent with Li–Yau: a minimal surface realises its conformal volume.
* The Yang–Yau ceiling exceeds the computed λ₁A by a growing factor. Hersch, Li–Yau and Yang–Yau are all **upper** bounds on λ₁, obtained by feeding test functions into the Rayleigh quotient. Any λ₁ ≤ 2 satisfies them, including λ₁ ∈ (1, 2), so on their own they cannot exclude the strip.
* The Morse index agrees with Kapouleas–Wiygul, ind(ξ_{g,1}) = 2g + 3, wherever the mesh resolves it (fit below). Clifford gives 5 (Urbano; Marques–Neves) and the equator gives 1. The first eigenfunctions have exactly 2 nodal domains, as Courant requires.

## 2. Conformal energy does not pin λ₁

On a Möbius orbit, W is invariant to 3 digits but the metric changes. λ₁(φ_ξΣ) moves freely, and some orbit points fall below 2 (figure 1d). The table below lists the non-minimal samples whose λ₁ falls in the strip. The exact family T_r also enters it, and λ₁ → 1 = n/2 as r → 0. **Willmore energy alone therefore cannot give λ₁ ≥ n.** Minimality (W = A) must be used, and so must embeddedness: for immersed minimal tori such as the Otsuki tori, 2 is not the first eigenvalue (Penskoi).

Non-minimal samples in the strip: Clifford+0.1, Clifford+0.2, Clifford@t=0.2, Clifford@t=0.4, T_r=0.120, T_r=0.171, T_r=0.221, T_r=0.272, T_r=0.322, T_r=0.373, T_r=0.424, T_r=0.474, T_r=0.525, T_r=0.575, T_r=0.626, T_r=0.676, T_r=0.727, T_r=0.778, T_r=0.828, T_r=0.879, T_r=0.929, T_r=0.980, dumbbell_delta=0.35, dumbbell_delta=0.6, xi_2,1@it=0 …

## 3. Min-max sweepouts and spectral flow

![minmax](../visuals_conformal/minmax_spectral_flow_3d.png)

* **Latitude spheres** (the optimal 1-parameter sweepout, width 4π): λ₁ = 2/(1−t²) ≥ 2, with equality only at the equator (index 1). λ₁A = 8π along the whole family (Hersch equality).
* **Parallel tori T_r:** λ₁ = 1/max(r,s)². The family crosses the strip for every r ≠ 1/√2 near the Clifford saddle and equals 2 only at the minimal member. The 2-parameter Möbius × T_r sheet behaves the same way.
* **Exact MCF of T_r** (d(r²)/dt = −2(1−2r²)): every flow line leaves the Clifford saddle, sweeps λ₁ through (1, 2) and collapses with λ₁ → 1.
* **Discrete Plateau/Schwarz flow to ξ_{2,1}, ξ_{3,1}, ξ_{2,2} and KPS₆:** λ₁ of the closed piecewise surface along the iteration is shown in figure 2, top right. At the limit, λ₁ = 2 to within FEM error.

Along every family we tracked, λ₁ is pinned at 2 exactly at the minimal critical points and is free elsewhere. That matches the conjecture but proves nothing about minimal surfaces outside these symmetric families.

## 4. Symbolic and logic-based inequality discovery

![pareto](../visuals_conformal/symbolic_invariant_pareto.png)

**SymPy identities (exact):**

* `W(T_r)`: pi**2/(r*sqrt(1 - r**2))
* `W(T_r) == pi^2/(r s)`: True
* `1 - A/W == (1-2r^2)^2`: True
* `2 - lam1 == |H| r/s  (r<=1/sqrt2)`: True
* `lam1 == 2/(1+sqrt(1-A/W))  (r<=1/sqrt2)`: True
* `lam1*A/(2W) == 2 r^2  (r<=1/sqrt2)`: True
* `latitude: lam1*A == 8 pi (Hersch equality)`: True
* `latitude: W == 4 pi`: True
* `Steklov l=1 on S^3 balls: f=(x - sin x cos x)/sin^2 x solves (sin^2 f')' = 2f`: True
* `  => sigma_1(hemisphere) = f'(pi/2)/f(pi/2) = 4/pi`: True

**Interval-arithmetic certificates (mpmath.iv branch-and-bound, rigorous for the closed-form T_r family):**

* T_r: lambda_1 A - 2W <= 0 (Li-Yau/Hersch) on r ∈ [0.01, 0.707]: **certified** (27 boxes)
* T_r: 2 - lambda_1 - |H| <= 0 (mean-curvature deficit bound) on r ∈ [0.02, 0.707]: **certified** (9631 boxes)
* T_r: 1 - lambda_1 <= 0 (Choi-Wang level n/2) on r ∈ [0.001, 0.707]: **certified** (1 boxes)
* T_r: 2 - lambda_1 - 2 sqrt(1 - A/W) <= 0 (Willmore deficit bound; uses the SymPy identity sqrt(1 - A/W) = 1 - 2r^2 on r <= 1/sqrt2) on r ∈ [0.02, 0.707]: **certified** (9631 boxes)

**Morse-index regression** (ξ_{g,1}, g ≥ 1): slope 2.000, intercept 3.000 → `2 g + 3`, max integer residual 0. Literature: Kapouleas-Wiygul: ind(xi_{g,1}) = 2g+3, nullity 6.

**Area asymptotics:** A(xi_{g,1}) = 8 pi (1 - c1/(g+1) - c2/(g+1)^2): c₁ = 0.3362, c₂ = 0.1871 (rms 8.5e-04). For comparison, ln 2/2 = 0.3466. FEM areas (Richardson in mesh size); identification is suggestive.

**PSLQ / `mpmath.identify`:**

* sigma1(hemisphere of S^3) = 1.27323954474 → ((69/62) + (29/62)*pi + (3/31)*log(2) + (-181/186)*sqrt(2))
* sigma1(Clifford solid torus) = 0.627266074116 → (1 + (1/30)*pi + (13/30)*log(2) + (-11/20)*sqrt(2))
* area-fit c1 = 0.336168829995 → ((38/39) + (6/13)*pi + (-14/13)*log(2) + (-37/39)*sqrt(2))

**Candidate lower bounds λ₁ ≥ 2 − c·φ** (φ = 0 on minimal surfaces). c* is the smallest constant consistent with every sample that has λ₁ < 2 − 0.05:

| φ | complexity | c* (rotational families) | c* (all samples) | worst sample | mean slack |
|---|---|---|---|---|---|
| 1 - A/W | 2 | 33.06 | 33.06 | T_r=0.727 | 6.816247286836371 |
| sqrt(1 - A/W) | 3 | 1.892 | 1.892 | T_r=0.727 | 0.7091462407149612 |
| 2 sqrt(1-A/W)/(1+sqrt(1-A/W)) | 6 | 1 | 1.516 | dumbbell_delta=0.12 | 0.7305223935773727 |
| ||H||_L2 | 1 | 0.9443 | 0.9443 | T_r=0.727 | 1.0696554608826419 |
| ||H||_p99 | 1 | 0.9443 | 0.9443 | T_r=0.727 | 1.5524357023911295 |
| sqrt(||H||_L2) | 2 | 0.6188 | 0.7619 | dumbbell_delta=0.12 | 0.7156286827737744 |
| ||H||_L2 sqrt(A/8pi) | 4 | 1.066 | 1.066 | T_r=0.727 | 0.7906722768494199 |
| (W - A)/(8 pi) | 3 | 42.02 | 42.02 | T_r=0.727 | 10.227587608688646 |

**How to read this.** Every bound of the form λ₁ ≥ 2 − c·φ with φ vanishing on minimal surfaces *implies* Yau's conjecture for embedded minimal surfaces. So it cannot be proved from these data. It also has to fail for immersed minimal surfaces with λ₁ < 2, so any proof must use embeddedness. What the search does show is the scaling. Along T_r the deficit is exactly 2 − λ₁ = |H|·r/s = 2√(1−A/W)/(1+√(1−A/W)). Near a minimal surface, 1 − A/W is O(ε²) while λ₁ splits at O(ε). The natural control quantity is therefore √(1 − A/W) or ‖H‖, not the raw Willmore deficit, which is why `1 − A/W` needs the largest constant.

## 5. Verified obstructions (summary)

1. Choi–Wang, λ₁ ≥ 1, holds on every minimal surface, as it must. It is the only proven lower bound, and nothing conformal improves it.
2. Hersch, Li–Yau and Yang–Yau hold with positive slack (heatmap). The slack grows with genus, so these bounds are not near-extremal.
3. On the rotational families, the strip is entered only with nonzero mean curvature. This is interval-certified: 2 − λ₁ ≤ |H| and 2 − λ₁ ≤ 2√(1 − A/W).
4. Willmore energy alone is not an obstruction. The counterexamples are the Möbius orbits, the perturbations, the tori T_r and the dumbbells, all non-minimal.

## 6. Limitations

* FEM on inscribed polyhedral meshes. λ₁ carries O(h²) error, and Richardson extrapolation from two meshes estimates the limit. The Plateau iteration stops at step ~1e−4, not at machine precision.
* Jacobi index: |A|² comes from angle defects via the Gauss equation. Near-null counts are reliable only for moderate genus, because the thin fundamental pieces at large g blur the nullity.
* Steklov σ₁ is computed only for rotational domains (ODE reduction), not for the Lawson handlebodies.
* The interval certificates cover closed-form families only. FEM numbers are not rigorous enclosures.
* Only highly symmetric examples are sampled. That is exactly where λ₁ = 2 is already known.
