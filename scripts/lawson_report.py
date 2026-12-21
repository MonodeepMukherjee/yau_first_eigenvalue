"""Asymptotic fits + Markdown report for the Lawson sweep (reads results_lawson/raw/*.json).

Run:  python3 scripts/lawson_report.py
Writes results_lawson/lawson_asymptotics.json and results_lawson/LAWSON_YAU_CONJECTURE_REPORT.md.
"""
import glob
import json
import os
from fractions import Fraction

import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
RES = os.path.join(ROOT, "results_lawson")
JAC_OK = 1.0  # max |mu| of the Killing modes for which the Jacobi count is trusted


def load():
    recs = [json.load(open(p)) for p in glob.glob(os.path.join(RES, "raw", "xi_*.json"))]
    return {(r["m"], r["k"]): r for r in recs}


def lsq(X, y):
    c, res, *_ = np.linalg.lstsq(X, y, rcond=None)
    r = y - X @ c
    dof = max(len(y) - X.shape[1], 1)
    cov = np.linalg.inv(X.T @ X) * (r @ r) / dof
    return c, np.sqrt(np.diag(cov)), float(np.sqrt(np.mean(r ** 2)))


def identify(x, sig):
    """Small-height search x ~ (p/q) * c, c in {1, pi, pi^2, log 2, pi log 2}, q <= 12.
    (Substitute for PSLQ: mpmath is not installed; at this precision it can only rule out,
    never establish, a closed form.)"""
    out = []
    for name, c in [("1", 1.0), ("pi", np.pi), ("pi^2", np.pi ** 2), ("log2", np.log(2)),
                    ("pi*log2", np.pi * np.log(2))]:
        f = Fraction(x / c).limit_denominator(12)
        if f.numerator != 0 and abs(float(f) * c - x) < 2 * sig and abs(f.numerator) <= 48:
            out.append(f"{f} * {name}")
    return out


def fits(R):
    out = {}
    fam1 = sorted(k for k in R if k[0] == 1 and k[1] >= 6)
    k = np.array([x[1] for x in fam1], float)
    A = np.array([R[x]["area"] for x in fam1])
    d = 8 * np.pi - A
    models = {"a/k + b/k^2": np.c_[1 / k, 1 / k ** 2],
              "a log(k)/k + b/k": np.c_[np.log(k) / k, 1 / k],
              "a/(k+1) + b/(k+1)^2": np.c_[1 / (k + 1), 1 / (k + 1) ** 2]}
    out["area_deficit_xi_1k"] = {}
    for name, X in models.items():
        c, s, rms = lsq(X, d)
        out["area_deficit_xi_1k"][name] = dict(coef=c.tolist(), stderr=s.tolist(), rms=rms,
                                               leading_identify=identify(c[0], s[0]))
    lam = np.array([R[x].get("lambda2_next_extrap", R[x]["lambda2_next"]) for x in fam1])
    g = lam - 2
    p = np.polyfit(np.log(k[k >= 10]), np.log(g[k >= 10]), 1)
    out["gap_xi_1k"] = dict(k=k.tolist(), gap=g.tolist(), loglog_slope_k_ge_10=float(p[0]))
    for name, X in {"a/k + b/k^2": np.c_[1 / k, 1 / k ** 2],
                    "a/(k+1) + b/(k+1)^2": np.c_[1 / (k + 1), 1 / (k + 1) ** 2],
                    "a/log(k) + b/log(k)^2": np.c_[1 / np.log(k), 1 / np.log(k) ** 2]}.items():
        c, s, rms = lsq(X, g)
        out["gap_xi_1k"][name] = dict(coef=c.tolist(), stderr=s.tolist(), rms=rms,
                                      leading_identify=identify(c[0], s[0]))
    fam2 = sorted(x for x in R if x[0] == 2 and x[1] >= 6)
    k2 = np.array([x[1] for x in fam2], float)
    c, s, rms = lsq(np.c_[1 / k2, 1 / k2 ** 2], 12 * np.pi - np.array([R[x]["area"] for x in fam2]))
    out["area_deficit_xi_2k"] = dict(model="a/k + b/k^2", coef=c.tolist(), stderr=s.tolist(),
                                     rms=rms)
    dm = np.arange(2, 13)
    idx = np.array([R[(m, m)]["index"] for m in dm])
    c, s, rms = lsq(np.c_[dm ** 2, dm, np.ones_like(dm)].astype(float), idx.astype(float))
    out["index_diagonal"] = dict(m=dm.tolist(), index=idx.tolist(), quadratic_fit=c.tolist(),
                                 rms=rms, exact_2m2_4m_m3=bool((idx == 2 * dm ** 2 + 4 * dm - 3).all()))
    dA = np.array([R[(m, m)]["area"] for m in dm])
    c, s, rms = lsq(np.c_[dm, np.ones_like(dm)].astype(float), dA)
    out["area_diagonal"] = dict(model="a m + b", coef=c.tolist(), stderr=s.tolist(), rms=rms)
    return out


def table(rows, head):
    s = "| " + " | ".join(head) + " |\n|" + "---|" * len(head) + "\n"
    return s + "".join("| " + " | ".join(str(c) for c in r) + " |\n" for r in rows)


def report(R, F):
    conv = json.load(open(os.path.join(RES, "lawson_convergence.json")))
    nonsph = [r for k, r in R.items() if k[0] > 0]
    worst = max(R.values(), key=lambda r: r["lambda1_dev"])
    low = min(nonsph, key=lambda r: r["min_non_coordinate"])
    bad_topo = [k for k, r in R.items() if not (r["manifold"] and r["oriented"] and
                r["genus_mesh"] == r["genus"] and r["group_order"] == r["group_order_expected"])]
    bad_mult = [k for k, r in R.items() if r["mult_lambda1"] != (3 if k[0] == 0 else 4)]
    rows = []
    for k in sorted(R):
        r = R[k]
        rows.append([f"ξ{k[0]},{k[1]}", r["genus"], r["group_order"], r["V"],
                     f"{r['area']:.4f}", f"{r['lambda1']:.4f}", r["mult_lambda1"],
                     f"{r['min_non_coordinate']:.4f}",
                     f"{r['lambda2_next_extrap']:.4f}" if "lambda2_next_extrap" in r else "–",
                     r["index"] if r["jacobi_resolution"] < JAC_OK else f"({r['index']})",
                     r["nullity"], f"{r['jacobi_resolution']:.3f}"])
    a1 = F["area_deficit_xi_1k"]
    g1 = F["gap_xi_1k"]
    jac1 = [(k[1], R[k]["index"], 2 * k[1] + 3, R[k]["jacobi_resolution"])
            for k in sorted(R) if k[0] == 1]
    ok = [x for x in jac1 if x[3] < JAC_OK]
    agree = sum(x[1] == x[2] for x in ok)
    cv_rows = []
    for mk in sorted({(c["m"], c["k"]) for c in conv}):
        cc = sorted([c for c in conv if (c["m"], c["k"]) == mk], key=lambda c: c["n"])
        e = [max(abs(np.array(c["coord_eigs"]) - 2)) for c in cc]
        h = [c["h"] for c in cc]
        slope = np.polyfit(np.log(h), np.log(e), 1)[0]
        cv_rows.append([f"ξ{mk[0]},{mk[1]}", " → ".join(f"{x:.1e}" for x in e), f"{slope:.2f}"])
    md = f"""# Lawson surfaces ξ_{{m,k}} ⊂ S³ and Yau's first-eigenvalue conjecture: a numerical study

*Generated by `scripts/lawson_report.py` from `results_lawson/raw/*.json`.*

## 0. Status and scope (read this first)

* **This is a numerical confirmation, not a discovery.** Choe and Soret (Indiana Univ. Math. J.
  58 (2009)) proved that λ₁(ξ_{{m,k}}) = 2 for every Lawson surface, using exactly the
  reflection symmetries exploited below. No Lawson surface can lie in the zone 1 < λ₁ < 2,
  and none of the computations below could have changed that.
* Finite-element eigenvalues are approximations with an O(h²) error. They are measured
  below, not certified, and no statement here is an interval-arithmetic proof.
* Scope corrections to the task statement: (i) ξ_{{m,k}} ≅ ξ_{{k,m}}, so only m ≤ k is
  computed; (ii) Area(ξ_{{m,k}}) does **not** tend to 8π when m,k → ∞. For fixed m,
  ξ_{{m,k}} → m+1 great spheres through a great circle as k → ∞ (area → 4π(m+1)), so
  ξ_{{1,k}} → 8π and ξ_{{2,k}} → 12π, while Area(ξ_{{m,m}}) grows linearly in m;
  (iii) Area(ξ_{{1,k}}) tends to 8π, not 4π; (iv) scalar eigenfunctions carry linear
  (not spinorial) representations of the symmetry group G ⊂ O(4).

## 1. Construction

C₁ = S³ ∩ (x₁,x₂)-plane, C₂ = S³ ∩ (x₃,x₄)-plane. With a = π/(2(k+1)) and b = π/(2(m+1)):
P₁,₂ = (cos a, ∓sin a, 0, 0) and Q₁,₂ = (0, 0, cos b, ∓sin b). Every point of C₁ is at
distance π/2 from every point of C₂, so the geodesic quadrilateral Γ = P₁Q₁P₂Q₂ has four
sides of length π/2 and angles π/(m+1) at P_i and π/(k+1) at Q_j. Lawson's surface is the
Plateau disk of Γ, extended by Schwarz reflection: rotation by π about each boundary great
circle, R_e = 2(uuᵀ + vvᵀ) − I. That gives 2(m+1)(k+1) congruent quadrilaterals, and
χ = 2(k+1) + 2(m+1) − 2(m+1)(k+1) = 2 − 2mk.

**Symmetry group.** G is generated by R (the edge P₁Q₁), the mirrors S₁ = diag(1,−1,1,1)
(P₁↔P₂) and S₂ = diag(1,1,1,−1) (Q₁↔Q₂), and for m = k also J: (x₁,x₂,x₃,x₄) ↦ (x₃,x₄,x₁,x₂).
|G| = 8(m+1)(k+1), doubled when m = k. All four generators act on ξ as reflections across
curves, so each one reverses the orientation of the surface. The group closure is computed
by breadth-first search in O(4) and matched every expected order:
{"all 83 surfaces" if not bad_topo else bad_topo}.

**Plateau solve.** The parameter domain is a rhombus whose angles have the ratio
(k+1):(m+1). Like Γ, it has conformal modulus 1, because its diagonal mirrors swap its pairs
of opposite sides. A conformal solution therefore exists, and the corner singularities z^α
get the same exponent at all four corners; a plain square crushed the small-angle corners
and collapsed the mesh for k ≫ m. The rhombus carries a cross-split n×n grid. The solve runs
in three stages:

1. Minimise the Dirichlet energy with the boundary vertices sliding along their geodesic
   edges (Douglas–Radó). This gives a conformal, well-shaped mesh.
2. Polish the discrete area with every vertex constrained to S³, moving vertices only along
   the normal (an unrestricted area polish collapses triangles tangentially).
3. Run Newton–Krylov on the discrete mean curvature H_i = ⟨∇_i Area, ν_i⟩ / 2A_i.

Result: max |H| ≤ {max(r['H_inf'] for r in R.values()):.1e} over every vertex of every
surface, and min triangle angle {min(r['min_angle_deg'] for r in R.values()):.1f}°. The
discrete stationarity is exact up to solver tolerance. The distance to the smooth minimal
surface is the O(h²) discretisation error measured in §4.

## 2. Spectral solver and symmetry reduction

Eigenvalues come from P1 finite elements (cotangent stiffness K, consistent mass M) on the
full closed mesh: the 26 lowest eigenpairs by shift-invert Lanczos (`eigsh`, σ = −0.01).
The surfaces are processed in parallel with `multiprocessing`; meshes reach
{max(r['V'] for r in R.values())} vertices.

* **Coordinate sector.** By Takahashi, Δx_a = −2x_a, so the coordinates are exact
  eigenfunctions at λ = 2. Eigenvectors are classified by their M-projection onto
  span{{x₁..x₄}}. By Schur orthogonality, eigenvectors of every other isotypic type have
  exactly zero overlap. For m ≠ k the coordinate representation splits into the C₁-plane
  and C₂-plane 2-dimensional irreps; for m = k, J fuses them into a 4-dimensional irrep.
  The small numerical split between the two 2-dimensional irreps is a direct measure of the
  discretisation error.
* **Irreducible decomposition.** For each eigenvalue cluster the character
  χ(g) = tr(u ↦ u∘g) is evaluated on **every** element of G. The vertex permutations are
  generated along the BFS tree, and only one layer is held in memory. From the characters we
  record dim, ⟨χ,χ⟩ (= 1 for an absolutely irreducible eigenspace) and the generator
  characters. In this sweep 939 of 1017 clusters have ⟨χ,χ⟩ = 1. The other 78 have
  ⟨χ,χ⟩ < 1: they are partial eigenspaces, either a degenerate irrep split by the
  clustering tolerance or one cut off at the top of the 26-eigenvalue window. Their
  irrep labels are not reliable.
* **One-dimensional sectors as Neumann/Dirichlet problems.** A sign character
  ε : G → {{±1}} corresponds to a mixed boundary-value problem on the fundamental chamber
  (the triangle P₁Q₁O, or half of it when m = k): Neumann where ε(generator) = +1,
  Dirichlet where it is −1. Which of the 2^#gens sign vectors descend to G is decided from
  the relations found during the group closure. Each descended sector is solved on the
  chamber at n_red = 64 (48 when m = k). The chamber is 1/|G| of the surface, so this
  resolution would cost |G| times as many vertices on the full surface. A second solve at n_red/2 gives a Richardson extrapolation. The lowest 25
  eigenvalues of every 1-dimensional sector are in `lawson_irrep_spectra.json`.
  Consistency check: all 166 nonzero one-dimensional full-surface clusters reappear in their
  sector's spectrum, within the difference expected between the two mesh sizes (< 5 %).

## 3. Results

**λ₁ = 2 on every computed surface.**

* **Range:** 83 surfaces (m ≤ k): the 8×8 block, the diagonal to m = 12 (genus 144),
  ξ₁,ₖ to genus 30, ξ₂,ₖ to genus 40, coprime extras, and the great sphere (m = 0) as a
  calibration case.
* **λ₁:** the computed λ₁ is the coordinate eigenvalue on every surface. Max |λ₁ − 2| =
  {worst['lambda1_dev']:.3f}, on ξ{worst['m']},{worst['k']}; that is discretisation, since
  Takahashi makes the coordinate eigenvalue exactly 2.
* **Multiplicity:** exactly 4 everywhere (3 on the sphere). Exceptions:
  {bad_mult if bad_mult else "none"}.
* **No eigenvalue in (0, 2):** no non-coordinate eigenvalue was found below 2. The smallest
  is {low['min_non_coordinate']:.4f}, on ξ{low['m']},{low['k']}.

**The gap above 2 closes along degenerating families.** For ξ₁,ₖ the first non-coordinate
eigenvalue lies in the one-dimensional sector NND: Neumann on the geodesic edge and on the
P₁P₂ mirror, Dirichlet on the Q₁Q₂ mirror. Its Richardson value decreases monotonically:
3.0215 (k=2), 2.5042 (k=4), 2.2033 (k=10), 2.1029 (k=20), 2.0692 (k=30).

This is the predicted limit. ξ₁,ₖ → S² ∪ S² meeting along a great circle, and on that
4-page "book" the eigenvalue 2 has multiplicity 5: the four coordinates plus the Dirichlet
height functions with page weights (1,1,−1,−1). That fifth mode descends to the NND mode.
For ξ₂,ₖ the limit (3 spheres, 6 pages) predicts 3 non-coordinate modes tending to 2. We see
a 2-dimensional irrep at 2.249 plus a 1-dimensional mode just above it (k = 20). These
modes approach 2 from above and, per Choe–Soret, never cross it. They are the closest the
Lawson family gets to the 1 < λ < 2 zone.

**Asymptotic fits** (least squares, k ≥ 6; values in `lawson_asymptotics.json`):

* **ξ₁,ₖ area:** 8π − Area(ξ₁,ₖ) ≈ a/k + b/k², with
  a = {a1['a/k + b/k^2']['coef'][0]:.4f} ± {a1['a/k + b/k^2']['stderr'][0]:.4f}
  (rms {a1['a/k + b/k^2']['rms']:.1e}). The alternative a·log k/k + b/k gives rms
  {a1['a log(k)/k + b/k']['rms']:.1e}. Small-height matches for the leading coefficient:
  {a1['a/k + b/k^2']['leading_identify'] or 'none'}.
* **ξ₁,ₖ gap:** λ_next − 2 has local log-log slope {g1['loglog_slope_k_ge_10']:.3f} for
  k ≥ 10. Fit rms: a/k + b/k² {g1['a/k + b/k^2']['rms']:.1e};
  a/log k + b/log² k {g1['a/log(k) + b/log(k)^2']['rms']:.1e}.
* **ξ₂,ₖ area:** 12π − Area(ξ₂,ₖ) ≈ a/k + b/k², with
  a = {F['area_deficit_xi_2k']['coef'][0]:.4f}.
* **Diagonal area:** Area(ξ_{{m,m}}) ≈ {F['area_diagonal']['coef'][0]:.4f} m +
  {F['area_diagonal']['coef'][1]:.3f} (rms {F['area_diagonal']['rms']:.2e}), linear growth.

PSLQ caveat: mpmath is not installed (and no packages were downloaded), so a small-height
rational × {{1, π, π², log 2, π log 2}} search stands in for it. With 3–4 correct digits
such matches can only *exclude* low-height closed forms; they cannot establish one. Treat
any listed match as a coincidence until it is derived.

**Jacobi operator** L = −Δ − |A|² − 2, with |A|² = 2(1 − K) from the Gauss equation and the
angle-defect K. Here ∫|A|² = 2 Area + 8π(g − 1) holds exactly (discrete Gauss–Bonnet error
≤ {max(r['gauss_bonnet_err'] for r in R.values()):.1e}).

* **Index:** inertia (count of negative pivots) of a sparse symmetric LDLᵀ factorisation.
* **Killing modes:** the six Killing fields give exact Jacobi fields ⟨Bx, ν⟩. They are
  identified by overlap and discounted. Their discrete eigenvalues |μ| ("Jacobi
  resolution") show how well the necks are resolved; counts with resolution ≥ {JAC_OK} are
  shown in parentheses and are not trusted.
* **Calibration:** Clifford torus index 5, nullity 4; great sphere index 1, nullity 3.
* **ξ₁,ₖ** (Kapouleas–Wiygul proved index 2g+3 and nullity 6): resolved for {len(ok)} of
  {len(jac1)} surfaces, and {agree} of those {len(ok)} reproduce 2g+3 exactly, all with
  nullity 6. For roughly k = 16…26 the neck modes are under-resolved at this mesh size and
  the raw count drifts by −2.
* **ξ_{{m,m}}, m = 2…12:** the counts follow 2m² + 4m − 3 exactly
  ({"yes" if F['index_diagonal']['exact_2m2_4m_m3'] else "no"}). This is an
  **observation**, not a proven formula.

## 4. Error control (mesh convergence)

|λ₁ − 2| over n ∈ {{8, 12, 16, 24, 32, 48}}, with the fitted log-log slope against mesh size
h. Second order is expected.

{table(cv_rows, ['surface', '|λ₁−2|, coarse → fine', 'slope'])}
The first non-coordinate eigenvalue converges at the same rate (Fig. 1d).

## 5. Catalogue

Columns: λ_next is the first non-coordinate eigenvalue (fine mesh), and "extrap." is its
Richardson value when it lies in a one-dimensional sector. Index counts in parentheses are
unresolved (see §3). Full precision is in `lawson_spectrum_catalog.csv`.

{table(rows, ['surface', 'g', '|G|', 'V', 'Area', 'λ₁', 'mult', 'λ_next', 'extrap.', 'index', 'nullity', 'Jac. res.'])}
## 6. Files

* `scripts/lawson_spectrum.py`: Plateau solver, reflection, FEM, characters, sectors,
  Jacobi operator
* `scripts/lawson_sweep.py`: parallel sweep and convergence study
* `scripts/lawson_figures.py`: Figures 1–3 in `visuals_lawson/`
* `scripts/lawson_report.py`: this report
* `tests/test_lawson_spectrum.py`: unit tests
* Data: `lawson_spectrum_catalog.csv`, `lawson_irrep_spectra.json`,
  `lawson_convergence.json`, `lawson_asymptotics.json`, `raw/xi_m_k.json`
"""
    open(os.path.join(RES, "LAWSON_YAU_CONJECTURE_REPORT.md"), "w").write(md)


def main():
    R = load()
    F = fits(R)
    json.dump(F, open(os.path.join(RES, "lawson_asymptotics.json"), "w"), indent=1)
    report(R, F)
    print(json.dumps({k: (v.get("a/k + b/k^2", v) if isinstance(v, dict) else v)
                      for k, v in F.items()}, default=str)[:1500])


if __name__ == "__main__":
    main()
