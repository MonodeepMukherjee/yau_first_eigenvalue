"""Fast checks of the ten geometric models (ten_models/)."""
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "ten_models"))


def test_m01_alexandrov_fenchel_nets():
    import m01_polytope_nets as m
    assert m.identity_error(np.random.default_rng(1)) < 1e-3
    for seed in range(15):
        lam, scrambled, residual, index, nullity = m.net_trial(seed)
        assert abs(lam - 1) < 1e-9 and residual < 1e-9
        assert (index, nullity) == (1, 3) and scrambled < 1
    V, F = m.regular_complex("tesseract")
    sp = m.low_spectrum(*m.mesh_complex(V, F, 6)[:3])
    assert abs(sp[0]) < 1e-8 and np.allclose(sp[1:5], 2, atol=0.03) and sp[5] > 4


def test_m02_ricci_threshold():
    import m02_ricci_threshold as m
    assert all(m.certificate().values())                       # exact rational arithmetic
    assert not all(m.certificate(ric=m.Fr(224, 100)).values())  # the checker can fail
    assert m.pointwise_check(N=100_000) < 0
    for seed in (0, 3):
        r = m.torus_metric(seed)
        assert r["lam"] > 2 - 1e-5 and r["worst_increase"] < 1e-9


def test_m03_neck_stacks():
    import m03_neck_stacks as m
    assert np.isclose(m.torus_stack(3, 1, 8)["lam"][0], 4, atol=1e-8)
    assert m.torus_stack(3, 2, 6)["lam"][0] < 2               # crossing sheets
    r = m.sphere_stack((12, 20))
    assert np.isclose(r["lam"][0], 2, atol=1e-5) and r["below_2"] == 0
    r = m.lawson_stack((2, 1, 4, 3, (0, 5)))
    for x in r["runs"]:
        assert x["min_gap"] > 0 and x["lam"] > 2 + r["min_a2"]


def test_m04_clifford_doublings():
    import m04_clifford_doublings as m
    c = m.Cell(5.5, 5.5, 14).newton()
    c, _ = m.follow(c, 5, 5)
    assert c.hist[-1] < 1e-8 and 0.98 < c.area / (4 * np.pi ** 2) < 1
    lam = [x[0] for x in m.spectrum(c, 5)]
    assert abs(lam[0]) < 1e-8 and np.allclose(lam[1:5], 2, atol=0.01) and lam[5] > 3.9
    c, _ = m.follow(c, 4.3, 4.3)                              # through the fold of the family
    ms = [x.m for x in m.raise_height(c, np.arange(0.34, 0.60, 0.05))]
    assert min(ms) < 4 and ms[-1] > min(ms) + 0.05


def test_m05_otsuki_winding():
    import m05_otsuki_winding as m
    for p, q, n in ((2, 3, 2), (3, 5, 2), (2, 3, 4)):
        c = m.count_below(p, q, n)
        assert c["below"] == 2 * p - 1 and c["at_n"] == 2 and abs(c["ground_l1"] - n) < 1e-6
    for a, q in ((0.3, 1), (0.6, 1), (0.3, 2)):               # embedded tori in cone spheres
        alpha = q * m.profile(a)[1]
        assert (m.closed_spectrum(a, q)[1] >= 2) == (alpha <= 2 * np.pi)


def test_m06_cone_spheres():
    import m06_cone_spheres as m
    assert abs(m.point((1.0, 0.8, 6, 4))["lam"] - 2) < 5e-3
    assert m.point((0.8, 0.9, 6, 4))["lam"] > 2.05
    r = m.point((1.2, 0.9, 6, 4))
    assert r["lam"] < 1.9 and r["lam"] < m.upper_bound(1.2, 6, 4) + 0.02 < 2
    assert m.neumann(m.quad(1.0, 1.0, 4, 4, 8))[0] > 2


def test_m07_growing_balls():
    import m07_growing_balls as m
    left, right = m.reilly_check(n=12)
    assert abs(left - right) < 1e-8
    end = m.path((2, 8, np.linspace(1, 0.1, 10)))[-1]
    assert end["chi"] == -1 and end["res"] < 1e-9
    assert np.abs(end["tau"][1:4] - 1).max() < 0.03 and end["tau"][4] > 1.4
    assert abs(end["length"] - 12.012) < 0.05


def test_m08_helmholtz_reilly():
    import m08_helmholtz_reilly as m
    left, right = m.identity_check(1.3)
    assert abs(left - right) < 1e-10
    for p, q, l, k in ((1, 1, 1, 0), (2, 3, 1, 1), (1, 5, 0, 1)):
        lam, D, M = m.clifford(p, q, l, k, 0.0)
        n = p + q
        assert lam / n > m.closed_form((n + 1) * M / D)
    V, T = m.closed(4, 4, 6)
    S = m.Layer(V, T)
    f = V[:, :1] / np.sqrt(V[:, 0] @ (S.M @ V[:, 0]))
    D, M, _ = S.solve(f, 1.0)
    _, D0, M0 = m.clifford(1, 1, 1, 0, 1.0)
    assert abs(D[0] / D0 - 1) < 0.01 and abs(M[0] / M0 - 1) < 0.01
    assert 1.2 < m.bound(1.0, D[0], M[0]) < 2
