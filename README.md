<div align="center">

# Yau's First Eigenvalue Conjecture in Lean 4

**An LLM prover in a loop with the Lean kernel, applied to a 40-year-old open problem in spectral geometry.**

`81 core Lean modules` · `17,500+ lines` · `850+ theorems` · `0 sorry` · `0 axiom` ·
`99 headline theorems axiom-audited in CI` · `273 commits in 12 days`

[![CI](https://github.com/MonodeepMukherjee/yau_first_eigenvalue/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/MonodeepMukherjee/yau_first_eigenvalue/actions/workflows/lean_action_ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

![Status ladder](docs/readme/status_ladder.png)

</div>

> **In 60 seconds**
> - **What:** Lean 4 / Mathlib formalization of the known reductions around Yau's conjecture.
>   An LLM agent (AIDE²) and an LLM coding assistant drafted proofs, and the Lean kernel was
>   the only judge.
> - **Result:** a formal audit that **refutes the decisive step of a 2025 claimed proof**
>   (Zeng, arXiv:2508.06123); $\lambda_1 = n$ **proved for every Clifford hypersurface** and for
>   [two families with $O(k_1)\times O(k_2)$ symmetry](#cohomogeneity-one-attack-one-section-decides);
>   both ends of the window $n/2 \le \lambda_1 \le n$; and a Morse-index bound of at least 6 for any
>   counterexample. A three-factor family with no invariant coordinate gives $\lambda_1 = n$ under two
>   mirror symmetries, checked numerically for small $p$. On
>   [Lawson's surfaces $\tau_{m,k}$](#ruled-surface-attack-lawsons-minimal-tori-and-klein-bottles),
>   $\lambda_1 = 2$ exactly for the embedded member. For
>   [glued half-tori](#gluing-attack-desingularized-clifford-tori), $\lambda_1 = 2$ exactly when the forces
>   balance. The conjecture itself remains open.
> - **Trust:** every headline theorem is restated in full in [`verify/Headline.lean`](verify/Headline.lean)
>   and `#print axioms`-audited in CI. Its dependencies are only `propext`,
>   `Classical.choice` and `Quot.sound`.
> - **Agent data:** every outer-loop strategy proposal is logged, accepted or rejected, with
>   its diagnosis. The write-up also covers a no-LLM baseline that beat the agent on one slice.
>   See [§4](#4-how-the-prover-fails-and-recovers).
> - **Write-up:** [**docs/WRITEUP.md**](docs/WRITEUP.md) covers the engineering, the agent data,
>   the routes I killed and why, and next steps.

## Start here: a 30-minute reading path

You don't need to read all 81 modules. These files carry the main results, about 500 lines in all:

| # | File | Why read it |
| :-: | :--- | :--- |
| 1 | [`verify/Headline.lean`](verify/Headline.lean) | Every headline theorem restated with all hypotheses visible, plus the `#print axioms` audit. Start here. |
| 2 | [`ZengAudit`](YauFirstEigenvalue/Inequalities/ZengAudit.lean) (96 lines) | **The audit.** The claimed proof concludes $\lambda_1 = n$ from "$R[u_\beta]\to n$ and $u_\beta\to x_i$". A two-point counterexample refutes that inference. Run on the equator, the same steps would "prove" $\lambda_1 = 2(n+1)$. |
| 3 | [`CliffordSpectrum`](YauFirstEigenvalue/CliffordSpectrum.lean) | **Yau for Clifford hypersurfaces.** Exact minimization (`IsLeast`) of $\tfrac nk j(j+k-1)+\tfrac n{n-k}\ell(\ell+n-k-1)$ over all $(j,\ell)\ne(0,0)$. |
| 4 | [`CoordinateIntegral`](YauFirstEigenvalue/Inequalities/CoordinateIntegral.lean) → [`ChoiWang`](YauFirstEigenvalue/ChoiWang.lean) | **Both ends of the window.** $\lambda_1 \le n$ with Mathlib integrals, and $\lambda_1 \ge n/2$ with the Reilly inequality as a named field. |
| 5 | [`JacobiIndexCount`](YauFirstEigenvalue/Inequalities/JacobiIndexCount.lean) | **Structure of a counterexample.** It must have Morse index of at least 6. |

Then read [docs/WRITEUP.md](docs/WRITEUP.md) for the engineering side and the agent data.

---

## 1. The problem

> **Conjecture (Yau, 1982).** Let $\Sigma^n \subset \mathbb{S}^{n+1}$ be a closed, embedded minimal
> hypersurface. Then the first nonzero eigenvalue of its Laplacian is
> $$\lambda_1(\Sigma) = n.$$

The coordinate functions satisfy $\Delta x_i = -n x_i$, so $\lambda_1 \le n$ always holds. The
question is: **can an embedded minimal hypersurface carry a vibration mode lower than that of
its own coordinates?**

| Class of $\Sigma$ | Status |
| :--- | :--- |
| Totally geodesic $S^n$, Clifford $S^k\times S^{n-k}$ | True (classical; formalized here) |
| Isoparametric | True: Tang–Yan (2013) |
| Embedded, $O(k_1)\times O(k_2)$-invariant with $k_1+k_2=n+1$, profile curve an arc | True: argued here, ODE part in Lean ([report](results_cohom1/COHOMOGENEITY_ONE_REPORT.md)) |
| Carlotto–Schulz hypertori $S^{k-1}\times S^{k-1}\times S^1$, all $k$ | True: argued here, ODE part in Lean |
| General: lower bound | $\lambda_1 \ge n/2$: Choi–Wang (1983) |
| General | **Open.** The window $[n/2, n]$ has not closed in 40 years. |

A 2025 preprint claims to close it. Section 3 shows, in Lean, why its key step does not.

<p align="center">
<img src="docs/figures/clifford_torus.png" width="46%">
<img src="docs/figures/roadmap.png" width="46%">
<br><sub>Left: the Clifford torus coloured by its first eigenfunctions, the coordinates, with
λ₁ = 2 = n. Right: the window n/2 ≤ λ₁ ≤ n and what is formalized.</sub>
</p>

## 2. Approach: neuro-symbolic, with the kernel as the only judge

```mermaid
flowchart LR
    A[Numerics<br/>FEM / DEC meshes,<br/>SDP / SOS, Lanczos] -->|candidate routes<br/>& falsified premises| B[LLM prover<br/>AIDE² + coding assistant]
    B -->|edit .lean| C[scripts/verify_and_log.py<br/>lake build module]
    C -->|PASS / FAIL + first error| B
    C -->|append| D[(benchmarks/results.jsonl)]
    B -->|state as named hypothesis| E[Reilly, Stokes, Frankel,<br/>Tang–Yan: visible inputs]
    E --> B
```

1. **Numerics propose and falsify.** Discrete Laplacians on Lawson and Karcher–Pinkall–Sterling
   surfaces, SDP and sum-of-squares bounds, and Lanczos sweeps. A route whose premise fails
   numerically is dropped *before* it is formalized.
2. **The LLM proves.** AIDE² is a two-loop agent: an outer LLM rewrites the strategy, and an
   inner bandit drafts, compiles and repairs. An LLM coding assistant works under
   [`CLAUDE.md`](CLAUDE.md).
3. **The kernel decides.** After *every* edit, [`scripts/verify_and_log.py`](scripts/verify_and_log.py)
   builds the module and logs the result. Hard rules: no `sorry`, no `admit`, no custom `axiom`.
4. **Inputs stay visible.** Classical results that Mathlib cannot yet express (Reilly's formula,
   Stokes on submanifolds, Frankel) are *named hypotheses or structure fields*, never axioms.

## 3. Milestones

| # | Kernel-checked theorem | Result | Hypotheses | Lean |
| :-: | :--- | :-: | :--- | :--- |
| M1 | **Zeng §8.2 inference is false** | ¬ `ZengInference` | **none** | [`ZengAudit`](YauFirstEigenvalue/Inequalities/ZengAudit.lean) `not_zengInference` |
| M2 | The argument over-claims on the equator | would "prove" $2(n+1)$, truth is $n$ | none | [`ZengAudit`](YauFirstEigenvalue/Inequalities/ZengAudit.lean) `zeng_argument_overclaims_on_equator` |
| M3 | **Yau for Clifford hypersurfaces** | $\lambda_1 = n$ (sharp) | classical sphere spectrum formula | [`CliffordSpectrum`](YauFirstEigenvalue/CliffordSpectrum.lean) `yau_clifford` |
| M4 | Coordinate upper bound | $\lambda_1 \le n$ | per-coordinate Rayleigh + integrability | [`CoordinateIntegral`](YauFirstEigenvalue/Inequalities/CoordinateIntegral.lean) `coordinate_upper_bound_integral` |
| M5 | Choi–Wang lower bound | $\lambda_1 \ge n/2$ | integrated Reilly on the Frankel-selected side (named field) | [`ChoiWang`](YauFirstEigenvalue/ChoiWang.lean) `choi_wang_lower_bound` |
| M6 | Index of a counterexample | Morse index $\ge 6$ | abstract Jacobi form | [`JacobiIndexCount`](YauFirstEigenvalue/Inequalities/JacobiIndexCount.lean) `six_le_index_of_counterexample` |
| M7 | Simons gap | $\lvert A\rvert^2 \in \{0, n\}$ | integrated Simons identity | [`SimonsIdentity`](YauFirstEigenvalue/Inequalities/SimonsIdentity.lean) `simons_gap_dichotomy` |
| M8 | Isoparametric reduction, $g\in\{1,2,3,4,6\}$ | Cartan–Münzner algebra; $\lambda_1=n$ conditional | Tang–Yan bound (a witness shows it can't be dropped) | [`Isoparametric`](YauFirstEigenvalue/Inequalities/Isoparametric.lean) |
| M9 | **$O(k_1)\times O(k_2)$-invariant hypersurfaces** | $\lambda_1 = n$ (sharp) | equations on the profile curve; the curve crosses the equator once, or has the symmetries of the Carlotto–Schulz hypertori | [`CohomogeneityOne`](YauFirstEigenvalue/Inequalities/CohomogeneityOne.lean) `isLeast_dim_of_arc`, `isLeast_dim_of_exchange` |
| M10 | **$O(k)\times O(k)\times O(k)$-invariant hypersurfaces, $S_3$ symmetry** | $\lambda_1 = n$ (conditional) | embedded closed profile curve with two mirror symmetries; existence checked numerically for $p \le 4$ | [`ThreeFactor`](YauFirstEigenvalue/Inequalities/ThreeFactor.lean) `ClosedProfile.isLeast_dim_of_permutations` |
| M11 | **Pinching and two convex shadows** | $-c_2\le\kappa\le c_1$; both radii are concave in the height | $O(k_1)\times O(k_2)$-invariant arc that crosses the equator once | [`PinchedProfile`](YauFirstEigenvalue/Inequalities/PinchedProfile.lean) `pinched_of_arc`, [`PolarBody`](YauFirstEigenvalue/Inequalities/PolarBody.lean) `convex_shadows` |
| M12 | **Polyhedral Clifford tori** | discrete $\lambda_1 = 1$ for every $N\times M$ grid | none ($N, M\ge 3$) | [`PolyhedralNets`](YauFirstEigenvalue/Inequalities/PolyhedralNets.lean) `duoprismNet_gap` |
| M13 | **Balancing = optimization on the Poincaré ball** | barycentre $0$ iff the centre maximizes $\int\log\frac{1-\lvert a\rvert^2}{\lvert x-a\rvert^2}$ | probability measure on the unit sphere | [`PoincareBall`](YauFirstEigenvalue/Inequalities/PoincareBall.lean) `balanced_iff_isMax` |
| M14 | **Perfect symmetry groups** | multiplicity $\ge 3$ or invariant functions; $SL(2,5)$ is perfect | orthogonal representation | [`PerfectSymmetry`](YauFirstEigenvalue/Inequalities/PerfectSymmetry.lean) `three_le_finrank_of_no_invariant` |
| M15 | **Gap transfer** | $\lambda_1(\Sigma/\Gamma)\ge\nu-n$; Reilly's formula cannot use the gap 168 | gap $\nu$ of the coordinate-type sections | [`GapTransfer`](YauFirstEigenvalue/Inequalities/GapTransfer.lean) `transfer`, `reilly_poincare` |
| M16 | **What $\nu\ge 4$ needs** | $\nu\ge4\iff\int\lvert\nabla^2G\rvert^2\ge 6\int\lvert\nabla G\rvert^2-15\int\lvert G\rvert^2$ | Reilly's identity, ambient gap 143 | [`HessianGap`](YauFirstEigenvalue/Inequalities/HessianGap.lean) `four_le_iff` |

**How to read the ladder at the top.** Each bar is what is known about $\lambda_1/n$ for a
class of hypersurfaces. Blue is unconditional, amber depends on named hypotheses, and green is
numerical. Only the general class sits at ½, and closing that gap is the open problem itself.

```lean
theorem not_zengInference : ¬ ZengInference
theorem yau_clifford (n k : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    IsLeast {E | ∃ j l : ℕ, (j, l) ≠ (0, 0) ∧ E = cliffordEigenvalue n k j l} (n : ℝ)
```

<p align="center"><img src="docs/figures/clifford_spectrum.png" width="860"><br>
<sub>M3: the Clifford spectrum. The minimum over (j, ℓ) ≠ (0, 0) is exactly n, attained at the
degree-one modes.</sub></p>

### What the numerics found

- **No counterexample.** On 52 meshes of Lawson surfaces $\xi_{m,k}$ and the KPS genus-6
  surface, discrete $\lambda_1$ stays within **≈0.15% of $n = 2$**. The error decays roughly like
  $1/V$, and no eigenvalue lands in $(0, 2)$.
- **Multiplicity matches the coordinates.** The eigenvalue 2 has multiplicity exactly 4, the
  coordinate functions of $\mathbb{R}^4$. In $S^7$, the $Sp(1)$-invariant sector, where any
  counterexample must live, starts at $\lambda = 12$.
- **One premise falsified and recorded.** The Verdier-coercivity hypothesis of the sheaf route
  **fails** on Lawson meshes (flux-pairing rank 2, not 4). The route was dropped instead of
  being formalized on a false premise.

<p align="center">
<img src="docs/figures/lawson_lambda1.png" width="46%">
<img src="docs/figures/convergence.png" width="46%">
</p>

### Hessian attack: a two-sided Reilly identity

Choi–Wang use Reilly's formula on one side of $\Sigma$ and drop the Hessian. Using both sides with
$-\Delta f=(n+1)f$ leaves an exact identity,
$(2\lambda-n)\,W=\int|\nabla^2 f+f g|^2$, so $\lambda_1=n$ follows whenever the Hessian quotient
$\kappa_{res}$ exceeds $n$ off the coordinates. Numerically this holds on low-genus Lawson surfaces
and **fails** on $\xi_{1,k}$ from about $k\approx 16$, so it is not a proof of the conjecture.
Details: [results_hessian/HESSIAN_ATTACK_REPORT.md](results_hessian/HESSIAN_ATTACK_REPORT.md) ·
Lean: [`HessianResonance`](YauFirstEigenvalue/Inequalities/HessianResonance.lean).

<p align="center">
<img src="visuals_hessian/critical_densities_3d.png" width="820"><br>
<img src="visuals_hessian/resonant_criterion.png" width="820">
</p>

### Dirichlet-to-Neumann attack: a bulk version of the conjecture

Let $M$ be the sum of the two Dirichlet-to-Neumann maps of $\Sigma$ for $-\Delta f=(n+1)f$. A
Hessian identity shows that $M$ has the picture Yau predicts for $-\Delta_\Sigma-n$: nonnegative on
mean-zero functions, zero on the coordinates. Equivalently, $\int_\Sigma F=0$ implies
$\int|\nabla F|^2\ge(n+1)\int F^2$ on $S^{n+1}$. Passing from this bulk inequality to
$\lambda_1(\Sigma)=n$ is still open. Details:
[results_dtn/DTN_ATTACK_REPORT.md](results_dtn/DTN_ATTACK_REPORT.md) · Lean:
[`ResonantDtN`](YauFirstEigenvalue/Inequalities/ResonantDtN.lean).

<p align="center">
<img src="visuals_dtn/dtn_modes_3d.png" width="820"><br>
<img src="visuals_dtn/unit_jump_potential.png" width="820">
</p>

### Nodal balancing attack: a counterexample must surround the origin

If $-\Delta u=\lambda u$ with $\lambda<n$, Green's identity with the coordinates puts a positive
measure with barycentre $0$ on each nodal domain. So no nodal domain lies in a hemisphere, and every
such $u$ is even under each reflection symmetry of an embedded $\Sigma$. If $\Sigma$ is embedded,
Ros' two-piece property forces the nodal *set* to surround the origin as well. This last conclusion
fails on immersed tori with $\lambda_1<2$, so it does use embeddedness. These are necessary
conditions, not a proof of the conjecture. Details:
[results_nodal/NODAL_BALANCE_REPORT.md](results_nodal/NODAL_BALANCE_REPORT.md) · Lean:
[`NodalBalance`](YauFirstEigenvalue/Inequalities/NodalBalance.lean).

### Cohomogeneity-one attack: one section decides

If $\lambda<n$, an eigenfunction takes both signs on *every* section $\Sigma\cap v^\perp$, and it is
even under all reflection symmetries. So $\lambda_1=n$ as soon as one section is a single orbit. For
$O(k_1)\times O(k_2)$-invariant $\Sigma$ this says that the profile curve crosses the equator once,
which holds for every embedded arc. For closed curves, $r_1-r_2$ is a supersolution that settles the
Carlotto–Schulz hypertori for every $k$. Earlier work that I found has numerics for $k\le 260$ and a
computer-assisted proof stated as conditional. Immersed curves have $\lambda_1$ down to $10^{-5}n$,
so embeddedness is used. Separation of variables (standard) and the two-piece property (Ros,
Choe–Soret) are used but not formalized, and nothing here applies to a $\Sigma$ without symmetry.
Details:
[results_cohom1/COHOMOGENEITY_ONE_REPORT.md](results_cohom1/COHOMOGENEITY_ONE_REPORT.md) · Lean:
[`CohomogeneityOne`](YauFirstEigenvalue/Inequalities/CohomogeneityOne.lean),
[`SectionCriterion`](YauFirstEigenvalue/Inequalities/SectionCriterion.lean).

<p align="center">
<img src="visuals_cohom1/profile_curves.png" width="820">
</p>

### Three-factor attack: symmetric curves with no invariant coordinate

With three factors no coordinate is invariant, so the argument of the previous section does not
apply. For $m=(p,p,p)$ the profile curve can instead be closed, with two mirror symmetries. Its
cone barriers between mirror points force $\lambda_1 = n$ (Lean `isLeast_dim_of_permutations`). For
$p=1,\dots,4$ the curves exist numerically, with mirror residuals of order $10^{-11}$ and
$\lambda_1^{\mathrm{inv}}/n$ between $2.02$ and $2.07$. Existence for every $p$ is not proved, and
I have not established that the result is new.
Details: [results_three/THREE_FACTOR_REPORT.md](results_three/THREE_FACTOR_REPORT.md) · Lean:
[`ThreeFactor`](YauFirstEigenvalue/Inequalities/ThreeFactor.lean).

### Polyhedral attack: Yau's bound as an Alexandrov–Fenchel inequality

If a convex body has its mixed area measure on $\Sigma$ proportional to the metric, the
Alexandrov–Fenchel inequality is exactly $\lambda_1(\Sigma)\ge n$. For $O(k_1)\times O(k_2)$-invariant
arcs I construct that body. It is convex because of a pinching theorem, proved in Lean: the profile
curvature stays between the two orbit curvatures. Reflection groups give balanced polyhedral surfaces of
genus 6 to 601 whose edge nets satisfy the equality exactly. The method also has a proven limit (on
paper): in $S^3$ a uniformly positive stress on $\Sigma$ exists only for the great sphere and the
Clifford torus. So this does not prove the conjecture.
Details: [results_polyhedral/POLYHEDRAL_REPORT.md](results_polyhedral/POLYHEDRAL_REPORT.md) ·
[interactive explorer](visuals_polyhedral/explorer.html) (download and open) ·
[3D models](models_polyhedral).

<p align="center">
<img src="visuals_polyhedral/v1_skew_polyhedra.png" width="820">
</p>
<p align="center">
<img src="visuals_polyhedral/v3_polar_bodies.png" width="410"> <img src="visuals_polyhedral/v2_duoprism_tori.png" width="410">
</p>

### Poincaré attack: minimal surfaces in the Poincaré homology sphere

Riemannian optimization finds minimal surfaces of genus 6, 15 and 20 in the Poincaré sphere $S^3/2I$. Their
first eigenvalues are about 92.5, 97.7 and 104.1, while Yau's conjecture for the lifts (genus 601, 1681, 2281
in $S^3$) needs only 2. In Lean: a measure on the sphere is balanced exactly when the centre of the Poincaré
ball maximizes a conformal functional, and perfect groups such as $2I$ act trivially on eigenspaces of
dimension at most 2. The surfaces are numerical and very symmetric, so this **does not prove the
conjecture**. A follow-up proves $\lambda_1\ge\nu-2$, with $\nu$ the next eigenvalue of the coordinate sector:
computed values give 80 to 91 on these three surfaces ([gap report](results_poincare/GAP_REPORT.md)).
Details: [results_poincare/POINCARE_REPORT.md](results_poincare/POINCARE_REPORT.md) ·
8K figures: [`visuals_poincare/`](visuals_poincare) · 3D models: [`models_poincare/`](models_poincare).

<p align="center">
<a href="visuals_poincare/p1_poincare_cells.jpg"><img src="visuals_poincare/preview/p1_poincare_cells.jpg" width="820"></a><br>
<a href="visuals_poincare/p2_genus_601.jpg"><img src="visuals_poincare/preview/p2_genus_601.jpg" width="410"></a>
<a href="visuals_poincare/p4_poincare_ball.jpg"><img src="visuals_poincare/preview/p4_poincare_ball.jpg" width="410"></a>
</p>

### Dip hunt: does the lowest symmetric eigenvalue ever fall below n?

An embedded symmetric hypersurface with an invariant eigenvalue below $n$ would disprove Yau's
conjecture. A search over 244 symmetry groups (every type of polar action with a two-dimensional orbit
space) found **no such dip** on 1380 embedded profile curves. Dips are common on immersed ones, including
"doublings" with ratios below $10^{-9}$, and every curve that dips crosses itself.
Interval arithmetic certifies 40 closed curves: existence and a two-sided bound on the lowest
invariant eigenvalue, and embeddedness for the 34 embedded ones. This is numerical evidence plus
computer-assisted facts about single curves, not a Lean theorem. Only invariant eigenfunctions are
tested. Details: [results_dip/DIP_HUNT_REPORT.md](results_dip/DIP_HUNT_REPORT.md) · 3D models:
[`visuals_dip/explorer.html`](visuals_dip/explorer.html) (download and open in a browser).

<p align="center">
<img src="visuals_dip/kaleidoscope_spheres.png" width="900"><br>
<img src="visuals_dip/hypersurfaces.png" width="900"><br>
<img src="visuals_dip/verdict.png" width="49%">
<img src="visuals_dip/doublings.png" width="49%">
</p>

### Categorical attack: the gap as right orthogonality

Model a Laplacian as an object of the category of endomorphisms. Eigenfunctions are then arrows out
of one-dimensional objects, and "no eigenvalue below $n$" is right orthogonality to them. For a
$\Sigma$ with reflection symmetries the gap is equivalent to the gap on invariant functions, given
Green's identity on nodal domains. This repackages the nodal balancing result and **does not prove
the conjecture**. Details: [results_categorical/CATEGORICAL_REPORT.md](results_categorical/CATEGORICAL_REPORT.md) ·
Lean: [`SymmetryReduction`](YauFirstEigenvalue/Categorical/SymmetryReduction.lean).

<p align="center">
<img src="visuals_categorical/category_map.png" width="820"><br>
<img src="visuals_categorical/sector_gallery.png" width="820">
</p>

### Ruled-surface attack: Lawson's minimal tori and Klein bottles

Lawson's surfaces $\tau_{m,k}(x,y) = (e^{imx}\cos y,\ e^{ikx}\sin y)$ are swept out by great circles of
$\mathbb{S}^3$. Their coordinates always have eigenvalue 2, so the question is whether 2 comes first.
Proved in Lean, for $\lambda_1$ of the closed surface:

- **Yau's equality holds exactly for the embedded member.** The Clifford torus has $\lambda_1 = 2$. Every
  other $\tau_{m,k}$ crosses itself and has $\lambda_1 < 1$, less than the Choi–Wang bound $n/2$ for
  embedded surfaces.
- **What decides is a cone angle.** Unrolled in a branched cover, the immersed tori become embedded, but
  the total angle around a circle grows beyond $2\pi$. For the embedded minimal tori $T_{\alpha,\beta}$ in
  the sphere with cone angles $2\pi\alpha$ and $2\pi\beta$, $\lambda_1 \ge 2$ holds **if and only if**
  both angles are at most $2\pi$. In other words: as long as neither side of the torus has a reentrant
  edge.
- **Bounds and symmetry.** Upper and lower bounds with the common leading term $4K/(m^2E)$; and on the
  immersed tori every eigenvalue between 0 and 2 breaks the rotational symmetry.

This **does not prove the conjecture**: only one member of the family is embedded. It shows that a proof
must see the total angle around every curve. The statements about $\lambda_1$ are in Lean; the geometry
of the cone spheres is argued on paper. Details:
[results_lawson_tau/LAWSON_TAU_REPORT.md](results_lawson_tau/LAWSON_TAU_REPORT.md) · Lean:
[`LawsonTauSpectrum`](YauFirstEigenvalue/Inequalities/LawsonTauSpectrum.lean) and five more modules ·
3D: [`visuals_lawson_tau/explorer.html`](visuals_lawson_tau/explorer.html) (download and open in a browser)
and [27 models](models_lawson_tau), nine of them printable.

<p align="center">
<a href="visuals_lawson_tau/t1_gallery.jpg"><img src="visuals_lawson_tau/preview/t1_gallery.jpg" width="820"></a><br>
<img src="visuals_lawson_tau/unroll.gif" width="400">
<a href="visuals_lawson_tau/t6_cone_angle_threshold.png"><img src="visuals_lawson_tau/preview/t6_cone_angle_threshold.jpg" width="412"></a><br>
<a href="visuals_lawson_tau/t3_inside_the_sphere.jpg"><img src="visuals_lawson_tau/preview/t3_inside_the_sphere.jpg" width="820"></a>
</p>

### Gluing attack: desingularized Clifford tori

Gluing constructions turn crossing minimal surfaces into embedded ones of high genus. Those of Choe–Soret and
Kapouleas–Wiygul start from $k$ Clifford tori through two common great circles. In general they do not come with the
reflections that the usual proof of $\lambda_1 = 2$ needs. If the crossing tori had $\lambda_1 < 2$, the glued
surfaces would be candidates for counterexamples.

- **Force balance is Yau's equality (Lean).** Half-tori glued along both circles, with mean force $S$, have
  $\lambda_1 = 1 + \left(\tfrac{2}{\pi}\arccos|S|\right)^2$. This fills the whole window $[1, 2]$, and it equals 2
  **if and only if** $S = 0$. But $S = 0$ is what a gluing construction needs. The unions that violate Yau's equality
  are exactly those that cannot be glued.
- **Sixteen embedded surfaces, genus 9 to 81 (numerics).** Each has $\lambda_1 = 2$ with multiplicity 4, and the
  next eigenvalue is above 4.
- **High genus is safe (limit in Lean, passage to the limit on paper).** The crossing tori have no eigenvalue between 2 and 4.
  So glued surfaces with enough tunnels have $\lambda_1 = 2$, under stated assumptions on how they converge:
  [HIGH_GENUS.md](results_gluing/HIGH_GENUS.md).
- **Stacked sheets are safe because they are ordered (limit in Lean).** For any number of stacked Clifford tori, balance and
  the order of the sheets exclude eigenvalues in $(0, 2)$. Without the order there is a counterexample in the limit, with
  $4/3 < 2$: [STACKS.md](results_gluing/STACKS.md).
- **Out of order, the bound breaks (numerics).** Computed immersed minimal surfaces of genus 25 to 101 with three sheets out of
  order have $\lambda_1$ between 0.90 and 1.23. They are not embedded, so they do not contradict the conjecture; they show
  that minimality and balance alone cannot prove it: [UNORDERED.md](results_gluing/UNORDERED.md).
- **The two-piece property is not enough (numerics).** The same surfaces stay in two pieces for all 984 great spheres tried, like
  embedded ones. If that holds for all, no proof can use embeddedness only through Ros' two-piece property. For stacks, a single
  sign change of the height suffices (Lean): [ORDER.md](results_gluing/ORDER.md).
- **Where embeddedness enters Reilly's formula (derived on paper, algebra in Lean).** A crossing adds one explicit term. For an
  eigenfunction $u$ of an immersed minimal surface, $\lambda \ge 1 + X/W$ with $X = \int_\gamma u_A u_B \sin\theta$ along the crossing
  curve. On the surfaces out of order this term alone pushes $\lambda_1$ below 2: [CROSSING.md](results_gluing/CROSSING.md).
- **One mirror repairs the Hessian criterion (numerics; reduction in Lean).** Below $\lambda = 2$ an eigenfunction of an embedded
  surface is even in every mirror, so the Hessian gap is needed for even densities only. All its known failures disappear:
  on $\xi_{1,24}$ the constant rises from 1.87 to 9.68 with a single mirror. Surfaces without mirrors stay open:
  [EVEN_GAP.md](results_hessian/EVEN_GAP.md).
- **Surfaces without mirrors (numerics; mirror test in Lean).** The Hessian criterion holds on 15 embedded surfaces of genus 9 to 81
  that have no mirror. It fails only where the next eigenvalue is close to 2:
  [CHIRAL_GAP.md](results_hessian/CHIRAL_GAP.md).
- **A geometric bound (core in Lean, geometry on paper).** For embedded minimal surfaces in $S^3$ with principal curvatures at most
  $\Lambda$: $\lambda_1 \ge 1 + \frac{1}{6(1+\Lambda^2)}$. No argument that treats one side at a time can reach 2:
  [THICKNESS.md](results_hessian/THICKNESS.md).
- **No universal constant on one side (Lean, surfaces from the literature).** Between the sheets of a doubled great sphere the
  harmonic function $\tan s$ has $T/W \to 0$. A bound $\lambda_1 \ge 1 + c$ for all embedded surfaces has to use both sides together:
  [ONE_SIDED.md](results_hessian/ONE_SIDED.md).
- **Thin necks are safe too (matched asymptotics).** Balance gives a doubled Clifford torus necks of radius
  $\tau \approx e^{-m^2/4\pi}/m$, far above the size at which $\lambda_1$ would drop below 2.

This **neither proves nor disproves the conjecture**. Separation of variables and the passage to the limit are not
formalized. Details: [results_gluing/GLUING_REPORT.md](results_gluing/GLUING_REPORT.md) · Lean:
[`HalfTorusPencil`](YauFirstEigenvalue/Inequalities/HalfTorusPencil.lean) · 3D:
[`visuals_gluing/explorer.html`](visuals_gluing/explorer.html) (download and open in a browser) and
[16 models](models_gluing). Click a picture for 8K.

<p align="center">
<a href="visuals_gluing/01_genus81_8k.jpg"><img src="visuals_gluing/previews/01_genus81.jpg" width="820"></a><br>
<a href="visuals_gluing/04_tori_to_surfaces_8k.jpg"><img src="visuals_gluing/previews/04_tori_to_surfaces.jpg" width="820"></a><br>
<img src="visuals_gluing/gluing.gif" width="380">
<a href="visuals_gluing/07_force_balance_8k.png"><img src="visuals_gluing/previews/07_force_balance.jpg" width="432"></a>
</p>

### Index attack: Morse index and nullity

- **Exact formula (Lean).** Move from the Laplacian to the Jacobi operator along $-\Delta - 2 - s|A|^2$. Then
  index $= 5 + N + F$, where $N$ counts the eigenvalues of $-\Delta$ in $(0, 2)$ and $F$ the zero crossings. Yau's
  conjecture holds for a surface **if and only if** its index is $5 + F$.
- **Symmetry types (Lean, numerics).** The same count holds in every symmetry type. On Lawson's genus-2 surface the index
  leaves 1 of 15 types in which a low eigenvalue could hide; the Laplacian then clears it.
- **Limits.** That surface has index 7 and nullity 6, the least values possible for a counterexample, yet $\lambda_1 = 2$.
  So lower bounds for index and nullity cannot settle the conjecture; embeddedness has to enter elsewhere.

This **neither proves nor disproves the conjecture**. Details: [results_index/INDEX_REPORT.md](results_index/INDEX_REPORT.md) ·
Lean: [`JacobiIndexFlow`](YauFirstEigenvalue/Inequalities/JacobiIndexFlow.lean). Click a picture for 8K.

<p align="center">
<a href="visuals_index/01_spectral_flow_8k.png"><img src="visuals_index/previews/01_spectral_flow.jpg" width="820"></a><br>
<a href="visuals_index/02_index_budget_8k.png"><img src="visuals_index/previews/02_index_budget.jpg" width="408"></a>
<a href="visuals_index/03_jacobi_modes_8k.jpg"><img src="visuals_index/previews/03_jacobi_modes.jpg" width="408"></a>
</p>

### Killing-field attack: rotations of the sphere

Every rotation of $S^{n+1}$ gives a Jacobi function $u$ on $\Sigma$. I tested three routes from there to $\lambda_1 = n$.

- **Plane rotations protect every mode $k\ge1$ (Lean).** If $\Sigma$ is invariant under the rotation of one plane, mode $k$ has
  $\lambda\ge n+k^2-1$. Only invariant functions can lie below $n$. Helical symmetries give no such protection.
- **Slow nodal domains surround the centre under both Gauss maps (Lean).** If $\lambda<n$, every rotation pushes every nodal
  domain to both sides.
- **The orthogonality relations are not an obstruction (Lean).** They hold for every eigenvalue. On the double cover of the Clifford
  torus they all hold with $\lambda=\tfrac12<2$. A proof has to use embeddedness.
- **Approximate symmetry does not help (numerics).** On $\xi_{g,1}$ one rotation of six becomes tangent as $g$ grows, but its
  commutator with the Laplacian grows too.
- **Combined with Ros' two-piece property: still not enough.** If $\lambda<n$, an eigenfunction takes both signs on the zero set of every
  rotation (Lean). But the analogue of Ros' theorem for rotations fails on embedded surfaces, and surfaces with $\lambda_1\approx 0.94$ to
  $1.23$ pass the whole combined test (numerics): [TWO_PIECE.md](results_killing/TWO_PIECE.md).

This **does not prove the conjecture**. Green's identity is a named hypothesis in Lean. Details:
[results_killing/KILLING_REPORT.md](results_killing/KILLING_REPORT.md) · Lean:
[`KillingBalance`](YauFirstEigenvalue/Inequalities/KillingBalance.lean) · 3D:
[`visuals_killing/explorer.html`](visuals_killing/explorer.html) (download and open in a browser) and
[12 models](models_killing). Click a picture for 8K.

<p align="center">
<a href="visuals_killing/01_rotation_genus3_8k.jpg"><img src="visuals_killing/previews/01_rotation_genus3.jpg" width="820"></a><br>
<a href="visuals_killing/04_gauss_images_8k.jpg"><img src="visuals_killing/previews/04_gauss_images.jpg" width="820"></a><br>
<img src="visuals_killing/rotation.gif" width="400">
<a href="visuals_killing/07_sectors_8k.png"><img src="visuals_killing/previews/07_sectors.jpg" width="412"></a>
</p>

### Statement fidelity

A proof is only as good as its statement. [`verify/Headline.lean`](verify/Headline.lean)
restates the headline theorems with every hypothesis visible, and closes each restatement with
the library theorem. [`scripts/verify_headline.sh`](scripts/verify_headline.sh) fails CI unless
all 99 depend only on Lean's three standard axioms. Gaps are stated openly. For example, M5
takes the integrated Reilly inequality as the field `h_reilly_selected`, and M8 assumes the
Tang–Yan bound.

## 4. How the prover fails and recovers

![Agent loop](docs/readme/agent_loop.png)

Every AIDE² outer-loop generation is logged in
[`plans/agents/outer_tree.json`](plans/agents/outer_tree.json): 9 generations over 4 runs, with
2 of 5 strategy proposals accepted.

- **Validity is not progress.** One proposal raised the valid-attempt rate to 100% but lowered
  the meta-score from 150 to 4, so it was rejected. The gate measures the score, not
  compilation alone.
- **The outer model's best diagnosis came unprompted.** It found the inner agent was "chaining
  `debug` onto 120s-timed-out branches" and over-using `nlinarith` and `field_simp` on geometry goals.
- **Infra failures are their own category.** One generation was lost to an API 503. It is logged
  separately so that it doesn't count as a model failure.
- **A symbolic baseline won a slice.** A rule-based prover with no LLM calls closed 5
  Bochner/Simons lemmas in about 8 minutes. The hard goals (Cartan–Münzner, the Zeng audit)
  were formalized by hand with an LLM coding assistant.

The discussion is in [docs/WRITEUP.md §4](docs/WRITEUP.md#4-how-the-agent-actually-did).

## 5. The work behind it

![Library growth](docs/readme/library_growth.png)
![Effort by area](docs/readme/effort_by_area.png)

| | |
| :--- | :--- |
| Core Lean 4 modules | **53** (10,214 lines, 559 `theorem`/`lemma` declarations), all built in CI |
| Archived | **47** speculative modules in [`experimental/`](experimental), cut because they restate the gap rather than close it |
| Headline audit | **25** theorems restated in [`verify/Headline.lean`](verify/Headline.lean), standard axioms only |
| Commits | **273** in 12 days (9 Dec → 20 Dec 2026) |
| Proof frameworks tried | 40+: Reilly–Bochner, Simons, isoparametric, Steklov/DtN, heat trace, GMT (Allard, Brakke), conformal/Hersch, SDP/SOS, Jacobi index, sheaf, microlocal, spectral zeta |
| Numerics | 52 minimal-surface meshes, 49 benchmark artifacts, 29 experiment drivers, 90+ figures |
| Agent | AIDE² two-loop prover, 15 harness tests, 30 verified proof snapshots in [`plans/verified/`](plans/verified) |

Full write-up: [`REPORT.md`](REPORT.md) (module-by-module mathematics) and
[`docs/WRITEUP.md`](docs/WRITEUP.md) (engineering, agent data, what is and is not established).

## 6. Gallery

<table>
<tr>
<td><img src="docs/figures/lawson_spectrum.png"><br><sub><b>Lawson low spectra</b>: the gap (0, 2) is empty and λ = 2 has multiplicity 4</sub></td>
<td><img src="docs/figures/heat_and_focal.png"><br><sub><b>Heat trace and focal width</b>: λ₁ from heat-flow decay; ξ_{m,1} keeps half-width π/4</sub></td>
</tr>
<tr>
<td><img src="docs/figures/hyperkahler_spectrum.png"><br><sub><b>Sp(1) spectrum in S⁷</b>: the invariant sector starts at λ = 12</sub></td>
<td><img src="docs/figures/hyperkahler_hopf_projection.png"><br><sub><b>Quaternionic Hopf map S⁷ → S⁴</b>: structure angles of the FKM hypersurface</sub></td>
</tr>
<tr>
<td><img src="docs/figures/sheaf_four_pillars.png"><br><sub><b>Four-pillar sheaf checks</b>: the falsified Verdier premise</sub></td>
<td><img src="docs/figures/cartan_munzner_higher_order.png"><br><sub><b>Cartan–Münzner</b>: higher-order isoparametric identities</sub></td>
</tr>
<tr>
<td><img src="docs/figures/sos_sdp_spectral_envelope.png"><br><sub><b>SOS / SDP envelope</b>: convex-optimization bounds on λ₁</sub></td>
<td><img src="docs/figures/frolicher_nijenhuis_gap.png"><br><sub><b>Frölicher–Nijenhuis torsion</b>: on Lawson's τ_{m,1}</sub></td>
</tr>
<tr>
<td><img src="docs/figures/allard_epsilon_regularity.png"><br><sub><b>Allard ε-regularity</b>: the GMT route</sub></td>
<td><img src="docs/figures/reilly_so_equivariant_spectral_bridge_4k.png"><br><sub><b>Reilly × SO(n+2)</b>: the equivariant spectral bridge</sub></td>
</tr>
<tr>
<td><img src="docs/figures/regge_deficit_surfaces.png"><br><sub><b>Regge calculus</b>: minimal surfaces as flat triangles, coloured by deficit-angle curvature</sub></td>
<td><img src="docs/figures/regge_yau_attack.png"><br><sub><b>Regge attack</b>: why the edge-length equations cannot see embeddedness (<a href="docs/REGGE_CALCULUS_ATTACK.md">notes</a>)</sub></td>
</tr>
</table>

**Ten geometric models** ([write-up](docs/GEOMETRIC_MODELS.md)): Scherk wings, doublings, Crofton,
two-piece maps, Reilly ledger, touching balls, Delaunay tori, ruled tori, hypertori, Berger spheres.

<p align="center"><img src="visuals_geometric/m01_scherk_entropy.png" width="49%">
<img src="visuals_geometric/m07_delaunay_tori.png" width="49%"></p>

More: [`docs/figures/`](docs/figures), [`visuals/`](visuals), [`visualizations/`](visualizations).

## 7. Reproduce

```bash
lake exe cache get && lake build              # Lean 4 v4.36 + Mathlib
```

```bash
python3 scripts/verify_and_log.py YauFirstEigenvalue.CliffordSpectrum YauFirstEigenvalue/CliffordSpectrum.lean me
```

```bash
bash scripts/verify_headline.sh          # statement fidelity + axiom audit of the milestones
```

```bash
python3 numerics/three_factor.py && python3 -m pytest tests/test_three_factor.py  # three-factor attack
```

```bash
pip install numpy scipy matplotlib numba python-flint pytest
python3 numerics/dip_hunt.py && python3 numerics/dip_rigorous.py && python3 numerics/dip_figures.py  # dip hunt
```

```bash
python3 scripts/render_readme_figures.py && python3 numerics/make_figures.py && python3 -m unittest tests.test_aide2
```

```bash
python3 numerics/polyhedral_yau.py && python3 -m unittest tests.test_polyhedral  # polyhedral attack
```

```bash
python3 numerics/poincare_sphere.py surfaces && python3 -m unittest tests.test_poincare  # Poincaré attack
```

```bash
python3 numerics/lawson_tau.py && python3 -m unittest tests.test_lawson_tau  # ruled-surface attack
```

```bash
python3 numerics/gluing_yau.py && python3 -m unittest tests.test_gluing_yau  # gluing attack
```

```bash
python3 numerics/index_yau.py && python3 -m unittest tests.test_index_yau  # index attack
```

```bash
python3 numerics/killing_yau.py && python3 numerics/killing_two_piece.py && python3 -m unittest tests.test_killing_yau  # Killing-field attack
```

## Repository layout

| Path | Contents |
| :--- | :--- |
| `YauFirstEigenvalue/` | the core Lean 4 library (81 modules, all built in CI) |
| `verify/` | the statement-fidelity file for the headline theorems |
| `scripts/` | the verification harness, headline audit and README figure renderer |
| `src/`, `tests/` | the AIDE² two-loop prover and its tests |
| `numerics/` | meshes, SDP/SOS and figure generation for the milestones |
| `experiments/` | numerical attack drivers ([README](experiments/README.md)) |
| `experimental/` | archived speculative Lean modules, not built ([README](experimental/README.md)) |
| `benchmarks/`, `results/` | the kernel-verification log and numerical results (JSON) |
| `results_cohom1/`, `results_three/` | the attack reports and JSON results ([cohomogeneity-one](results_cohom1/COHOMOGENEITY_ONE_REPORT.md), [three-factor](results_three/THREE_FACTOR_REPORT.md)) |
| `results_dip/`, `visuals_dip/` | the dip hunt: [report](results_dip/DIP_HUNT_REPORT.md), data, certificates, figures and 3D explorer |
| `results_polyhedral/`, `visuals_polyhedral/`, `models_polyhedral/` | the polyhedral attack: [report](results_polyhedral/POLYHEDRAL_REPORT.md), figures, explorer and printable 3D models |
| `results_poincare/`, `visuals_poincare/`, `models_poincare/` | the Poincaré attack: [report](results_poincare/POINCARE_REPORT.md), 8K figures and 3D models |
| `results_lawson_tau/`, `visuals_lawson_tau/`, `models_lawson_tau/` | the ruled-surface attack: [report](results_lawson_tau/LAWSON_TAU_REPORT.md), figures, animation, explorer and 3D models |
| `results_gluing/`, `visuals_gluing/`, `models_gluing/` | the gluing attack: [report](results_gluing/GLUING_REPORT.md), 8K figures, animation, explorer and 3D models |
| `results_index/`, `visuals_index/` | the index attack: [report](results_index/INDEX_REPORT.md) and 8K figures |
| `results_killing/`, `visuals_killing/`, `models_killing/` | the Killing-field attack: [report](results_killing/KILLING_REPORT.md), 8K figures, animation, explorer and 3D models |
| `plans/` | the agent search trees and verified proof snapshots |
| `docs/` | the [write-up](docs/WRITEUP.md) and figures |
| `REPORT.md` | the full mathematical report, module by module |

## Honest status

The conjecture **is not proved** here in general. This repository contains:

- a machine-checked refutation of the decisive step in a 2025 claimed proof;
- the sharp $\lambda_1 = n$ for every Clifford hypersurface;
- the sharp $\lambda_1 = n$ for two families of $O(k_1)\times O(k_2)$-invariant hypersurfaces, as a
  statement about the equations into which their Laplacian separates (not peer reviewed);
- a conditional extension to three factors with no invariant coordinate: $\lambda_1 = n$ for embedded
  closed curves with two mirror symmetries, whose existence is checked numerically for $p \le 4$;
- for the arcs in the first family, a curvature pinching theorem and two convex shadows; and exact
  polyhedral versions of the equality for torus grids and type-A root polytopes;
- on Lawson's family $\tau_{m,k}$, $\lambda_1 = 2$ exactly for the embedded member and $\lambda_1 < 1$
  otherwise; and $\lambda_1 \ge 2$ for embedded minimal tori in cone spheres exactly up to cone angle
  $2\pi$ (not peer reviewed);
- for half-tori glued along two great circles, $\lambda_1 = 2$ exactly when the forces balance, as a statement
  about the separated equations (not peer reviewed);
- the identity index $= 5 + N + F$, with the spectral decompositions as hypotheses (not peer reviewed);
- both ends of the window $n/2 \le \lambda_1 \le n$, with their inputs named;
- structural constraints on any counterexample;
- a record of which routes cannot work.

Every claim above is a `theorem` that the Lean kernel accepts.

<sub>Cite via [`CITATION.cff`](CITATION.cff) · License: [`LICENSE`](LICENSE)</sub>
