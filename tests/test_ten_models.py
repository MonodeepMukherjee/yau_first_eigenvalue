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
