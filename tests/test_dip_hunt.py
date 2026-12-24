"""Checks of the dip hunt behind results_dip/DIP_HUNT_REPORT.md. Needs numba and python-flint."""
import json
import math
import os
import sys

import numpy as np
import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "numerics"))
import dip_core as D  # noqa: E402
import dip_hunt as H  # noqa: E402


def closed(fam, embedded=True, grid=40, **kw):
    recs = [H.closed_record(fam, y, L, "mirror") for y, L in H.mirror_curves(fam, grid, **kw)]
    return sorted((r for r in recs if r["embedded"] == embedded), key=lambda r: r["L"])


def test_dimension_and_hessian_spectrum():
    """n + 2 is the dimension of the representation; the Hessian of -log V at its maximum has the
    eigenvalues (degree) * (n - 1), which gives the large-n limit of the ratio."""
    cases = [(D.type_a3(1, ""), 9, (2, 3, 4)), (D.type_a3(4, ""), 27, (2, 3, 4)),
             (D.type_b3(8, 1, ""), 54, (2, 4, 6)), (D.type_b3(4, 5, ""), 42, (2, 4, 6)),
             (D.rank_two(6, 1, 1, 2, ""), 11, (2, 2, 6)),
             (D.rank_two(3, 8, 8, 0, ""), 27, (1, 2, 3))]
    for fam, dim, degrees in cases:
        assert fam.n + 2 == dim
        d = fam.roots @ D.critical_point(fam)
        hess = (fam.roots.T * (fam.m / d ** 2)) @ fam.roots / (fam.n - 1) + np.eye(3)
        assert np.allclose(np.sort(np.linalg.eigvalsh(hess)), degrees, atol=1e-9)


def test_exact_arcs():
    """x3 = const in B2 x A1 (1,2,3) is S^3 x S^7, with invariant eigenvalue (10/7) * 4 * 10."""
    fam = D.rank_two(4, 1, 2, 3, "")
    P = lambda a: D._unit([math.cos(a) * math.sqrt(7), math.sin(a) * math.sqrt(7), math.sqrt(3)])
    ends = [(0, P(0.0)), (1, P(math.pi / 4))]
    L = math.sqrt(7 / 10) * math.pi / 4
    assert abs(D.arc_eigenvalue(fam, ends, L) / fam.n - 40 / 7) < 1e-8


def test_known_closed_curves():
    cs = closed(D.rank_two(2, 1, 1, 0, ""))[0]               # Carlotto-Schulz hypertorus
    H.add_closed_eigenvalue(D.rank_two(2, 1, 1, 0, ""), cs)
    assert abs(cs["L"] - 4 * 0.728035) < 1e-5 and abs(cs["ratio"] - 1) < 1e-9
    fam = D.rotational(1)
    clifford = closed(fam, tmax=6.0)[0]
    assert abs(clifford["L"] - math.sqrt(2) * math.pi) < 1e-9
    otsuki = {round(r["L"] / math.pi, 6): r for r in closed(fam, False, tmax=8.0, kmax=12)}
    otsuki = [otsuki[k] for k in sorted(otsuki)][:2]
    for r in otsuki:
        H.add_closed_eigenvalue(fam, r)
    assert [r["below_n"] for r in otsuki] == [2, 4]          # 2p - 2 for p/q = 2/3 and 3/5


def test_fixed_vector_barrier():
    """h = v . x with v orthogonal to the maximum of V is a supersolution at level n."""
    rng = np.random.default_rng(0)
    for g, a, b in [(2, 1, 1), (2, 1, 20), (3, 1, 1), (4, 1, 20), (4, 6, 9), (6, 2, 2)]:
        fam = D.rank_two(g, a, b, 0, "")
        v = np.cross([0, 0, 1.0], D.critical_point(fam))
        ph, z = rng.uniform(0, math.pi / g, 4000), rng.uniform(-1, 1, 4000)
        X = np.c_[np.sqrt(1 - z ** 2) * np.cos(ph), np.sqrt(1 - z ** 2) * np.sin(ph), z]
        extra = -(fam.m * (fam.roots @ v) / (X @ fam.roots.T)).sum(1)
        assert (extra / (X @ v)).min() > 0


def test_regression_nan_state_is_never_accepted():
    """This start passes a wall at distance 4e-7. A NaN step used to be accepted, half of the curve
    was dropped from the embeddedness test, and the retraced arc looked like a counterexample."""
    fam = D.rank_two(3, 1, 1, 1, "")
    P = D._unit([0.00161448, 0.00279636, 0.99999479])
    y = D.wall_start(fam, 1, D._unit(P - (P @ fam.roots[1]) * fam.roots[1]))
    Y = D.trace(fam, y, 3.13)
    assert np.isfinite(Y).all()
    c, sep, verdict = D.shape(fam, Y[:, 0], Y[:, 1:4], 3.13, False)
    assert sep < 1e-3 and verdict != "embedded"


def test_regression_thin_neck_needs_the_adaptive_solver():
    """A closed curve that turns 0.0015 away from the walls: Fourier gives a false dip."""
    fam = D.rank_two(6, 1, 1, 0, "")
    y0 = np.array([0.9659, 0.2588, 0.0081, -0.2588, 0.9659, 0.0])
    r = min(closed(fam), key=lambda r: abs(r["L"] - 1.047136))
    assert abs(r["L"] - 1.047136) < 1e-4 and abs(abs(r["start"][2]) - y0[2]) < 1e-3
    H.add_closed_eigenvalue(fam, r)
    assert abs(r["ratio"] - 1) < 1e-8 and r["fourier_ratio"] < 0.999


def embedded_arcs(fam):
    out = {}
    for a in H.arcs(fam, 500):
        try:
            r = H.arc_record(fam, *a)
        except H.Unresolved:
            continue
        if r["embedded"]:
            out[round(r["L"], 5)] = r
    return out


def test_regression_arcs_that_an_earlier_search_missed():
    """The search used to drop hits closer than 1e-8 to the wall, and arcs through a grid point."""
    assert {0.83213, 0.81670, 0.70521} <= set(embedded_arcs(D.type_a3(1, "")))
    assert round(math.pi / 6, 5) in embedded_arcs(D.rank_two(6, 1, 1, 0, ""))


def test_regression_round_off_near_a_stable_cone_is_not_an_arc():
    """Curves from the corner arrive orthogonally up to 1e-6 without ever hitting exactly."""
    fam = D.rank_two(4, 4, 5, 3, "")
    assert sorted(embedded_arcs(fam)) == [0.72989, 1.01334, 1.06232]


def test_doubling_that_dips_crosses_itself():
    fam = D.type_b3(1, 1, "")
    (y, L), = H.neck_curves(fam, embedded_arcs(fam)[0.63263])
    r = H.closed_record(fam, y, L, "neck")
    H.add_closed_eigenvalue(fam, r)
    assert r["closure"] < 1e-9 and r["crossings"] == 1 and r["verdict"] == "immersed"
    assert abs(r["ratio"] - 0.744043) < 1e-5


def test_interval_integrator_encloses_an_exact_solution():
    """For V = x3^m the great circle through e3 is a solution, and U = sin s has lam = m + 1."""
    flint = pytest.importorskip("flint")
    import dip_rigorous as R
    flint.ctx.prec = R.PREC
    arb, m = flint.arb, 3
    f = R.Field([[arb(0), arb(0), arb(1)]], [m], [arb(m + 1)])
    half = arb.pi() / 2
    y, _ = R.run(f, [arb(0), arb(0), arb(1), arb(1), arb(0), arb(0), -half], arb(0.75))
    s, c = arb(0.75).sin_cos()
    assert y[0].contains(s) and y[2].contains(c) and float(y[0].rad()) < 1e-20
    exact = -(c / (arb(m + 1).sqrt() * s)).atan()            # tan(theta) = -U' / (sqrt(lam) U)
    assert y[6].overlaps(exact) and float(y[6].rad()) < 1e-18


def test_certifier_accepts_the_truth_and_rejects_a_false_value():
    pytest.importorskip("flint")
    import dip_rigorous as R
    fam = D.rank_two(2, 1, 1, 1, "")
    k, t, T, lam = R.candidates(fam, "embedded")[0]
    good = R.certify(("ok", fam, k, t, T, lam, "embedded"))
    assert good["ok"] and 2.07245 < good["ratio_lo"] < good["ratio_hi"] < 2.07246
    assert not R.certify(("bad", fam, k, t, T, lam * 1.001, "embedded"))["ok"]
    assert not R.certify(("bad", fam, k, t, T, lam, "dip"))["ok"]


def test_return_map_certificate_agrees_with_the_mirror_certificate():
    pytest.importorskip("flint")
    import dip_return
    r = dip_return.certify(D.rank_two(2, 1, 1, 1, ""))
    assert r["ok"] and 2.07245 < r["ratio_lo"] < r["ratio_hi"] < 2.07246


def test_older_independent_survey_is_contained():
    """results_arcs used another integrator and finite elements: all its embedded arcs are here."""
    data = json.load(open(os.path.join(ROOT, "results_dip", "dip_hunt.json")))["families"]
    old = json.load(open(os.path.join(ROOT, "results_arcs", "arc_survey.json")))["surveys"]
    for s in old:
        f = next(f for f in data if f["kind"] == "A1xA1xA1" and f["mult"] == sorted(s["m"]))
        mine = [(c["L"], c["ratio"]) for c in f["curves"] if c["embedded"] and c["type"] == "arc"]
        for a in s["arcs"]:
            assert not a["embedded"] or any(abs(a["length"] - L) < 1e-5 and
                                            abs(a["ratio"] - q) < 1e-4 for L, q in mine)


def test_committed_results():
    """No embedded curve of the survey lies below n, and every certificate passed."""
    data = json.load(open(os.path.join(ROOT, "results_dip", "dip_hunt.json")))["families"]
    emb = [(f, c) for f in data for c in f["curves"] if c["embedded"]]
    assert len(data) == 244 and len(emb) > 500
    for f, c in emb:
        assert c["ratio"] > f["degree"] * (1 - 1e-6), (f["kind"], f["mult"], c)
    cert = json.load(open(os.path.join(ROOT, "results_dip", "certificates.json")))["certificates"]
    assert len(cert) == 41 and all(c["ok"] for c in cert)
