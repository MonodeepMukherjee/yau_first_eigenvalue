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
