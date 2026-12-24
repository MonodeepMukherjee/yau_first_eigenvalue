"""Checks of the profile curves and spectra behind results_cohom1/COHOMOGENEITY_ONE_REPORT.md."""
import os
import sys

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(__file__)), "numerics"))
import cohomogeneity_one as C  # noqa: E402


def test_clifford_arc_has_its_exact_spectrum():
    """S^1(1/sqrt 3) x S^2(sqrt(2/3)): eigenvalues 3 j^2 + 3 l (l + 1) / 2."""
    c, = C.find_arcs((1, 1), "E", 1, np.arange(0.3, 0.9, 0.1))
    caps = 2 * C.EPS / np.sqrt(3)  # the curve starts at distance EPS cos a from the singular ends
    assert abs(c.L + caps - np.pi * np.sqrt(2 / 3)) < 1e-8
    assert np.abs(c(np.linspace(0, c.L, 50))[0] - 1 / np.sqrt(3)).max() < 1e-8
    r = C.analyse(c)
    assert np.allclose(r["invariant"][:3], [3, 9, 18], atol=1e-4)
    assert np.allclose(list(r["sectors"].values()), [3, 3, 6, 12, 9], atol=1e-4)
    assert r["embedded"] and r["z_sign_changes"] == 1
    assert r["below_n"] == 0 and r["multiplicity_n"] == 5


def test_comparison_functions_solve_their_equations():
    """-(V f')' = P V f for r1, r2, z (P = n - m_i / r_i^2, n) and for the cone function."""
    m = np.array([1, 2])
    c = C.find_matched(tuple(m), np.arange(1.2, 2.2, 0.2))[0]
    s, h = np.linspace(0.2, c.L - 0.2, 400), 1e-3
    s = s[np.abs(s - c.sA) > 2 * h]
    y, up, dn = c(s), c(s + h), c(s - h)
    assert np.abs((y[:3] ** 2).sum(0) - 1).max() < 1e-8
    assert np.abs((y[:3] * y[3:]).sum(0)).max() < 1e-8

    def lhs(f):
        return -(weight(up) * f(up[3:]) - weight(dn) * f(dn[3:])) / (2 * h) / weight(y)

    def weight(v):
        return v[0] ** m[0] * v[1] ** m[1]
    n = 1 + m.sum()
    for i, mi in enumerate((*m, 0)):
        assert np.abs(lhs(lambda t: t[i]) - (n - mi / y[i] ** 2) * y[i]).max() < 1e-3
    a, b = np.sqrt(m[1]), np.sqrt(m[0])
    cone = a * y[0] - b * y[1]
    assert np.abs(lhs(lambda t: a * t[0] - b * t[1])
                  - (n + a * b / (y[0] * y[1])) * cone).max() < 1e-3
    # the two pieces fit together to first order
    assert np.abs(c(c.sA - 1e-7) - c(c.sA + 1e-7)).max() < 1e-5


def test_crossings_count_the_eigenvalues_below_n():
    """An arc along which z changes sign j times has j - 1 invariant eigenvalues in (0, n)."""
    seen = set()
    for kind, count, ts in (("P", 1, (1.4, 1.8)), ("P", 2, (0.3, 1.0)), ("D", 3, (0.6, 1.3))):
        for c in C.find_arcs((1, 1), kind, count, np.arange(*ts, 0.1)):
            r = C.analyse(c)
            j = r["z_sign_changes"]
            seen.add(j)
            assert c.neck() > 1e-2 or j == 1
            assert r["below_n"] == j - 1 and r["embedded"] == (j == 1)
            assert abs(min(r["sectors"].values()) - 3) < 1e-5  # other sectors start at n
            assert all(r["changes_sign_on_section"])
    assert seen == {1, 2, 3}


def test_hypertori():
    """Embedded (Carlotto-Schulz): lam_1 = n.  Immersed, 6 crossings of the cone: lam_1 < n."""
    r = {q["embedded"]: q for q in map(C.analyse, C.find_tori((1, 1), C.torus_range((1, 1))))}
    assert abs(r[True]["length"] - 4 * 0.72803518) < 1e-5  # quarter period of arXiv:2508.09104
    assert r[True]["cone_sign_changes"] == 2 and r[True]["multiplicity_n"] == 5
    assert abs(r[True]["lambda1"] - 3) < 1e-5
    assert r[False]["cone_sign_changes"] == 6 and r[False]["lambda1"] < 0.2
    assert r[True]["z_sign_changes"] == r[False]["z_sign_changes"] == 2
    # Perdomo's criterion, lam_1 = n iff w'(T) > 0; published value 5.82
    assert abs(r[True]["period_derivative"] - 5.82) < 5e-3
    assert r[False]["period_derivative"] < 0
