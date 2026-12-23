"""Checks of the resonant two-sided Dirichlet-to-Neumann operator on known surfaces."""
import os
import sys

import numpy as np
import pytest

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(__file__)), "numerics"))
import hessian_resonance as H  # noqa: E402
import resonant_dtn as D  # noqa: E402


@pytest.fixture(scope="module")
def clifford():
    return H.lawson_mesh(1, 1, 16)


def test_unit_jump_energy_three_ways(clifford):
    """<S 1, 1>/|Sigma| on the Clifford torus: ODE, layer potential, spherical harmonics."""
    X, T, base, perms = clifford
    ode = 1 / sum(s["flux"] for s in H.clifford_mode(0, 0, 3.0))
    area = H.L.fem_area(X, T)
    S, = H.single_layer(X, T, area, np.ones((len(X), 1)), [3.0], base, perms)
    assert abs(S.mean() - ode) < 0.003
    B, k = D.harmonic_weights(X, T), np.arange(D.KMAX + 1)
    keep = k != 1
    har = ((B[keep] / (k[keep] * (k[keep] + 2.0) - 3)).sum() + D.tail(area.sum())) / area.sum()
    assert ode < 0 and abs(har - ode) < 0.005


def test_hessian_identity_for_unit_jump():
    """n <S1,1> = -int |tracefree Hess f|^2 for f with unit jump (closed form)."""
    s = H.clifford_mode(0, 0, 3.0)
    W, T = (sum(x[q] for x in s) for q in ("flux", "T"))
    assert abs(-2 * W - T) < 1e-5


def test_bulk_constant_sharp_only_for_minimal(clifford):
    X, T, *_ = clifford
    assert D.bulk_min(D.harmonic_weights(X, T), D.tail(H.L.fem_area(X, T).sum())) == 3.0
    c = D.round_sphere_control([0.5, 1.0, 1.4, np.pi / 2])
    v = [x["bulk_min"] for x in c]
    assert v[0] < v[1] < v[2] < 2.95 and abs(v[3] - 3) < 0.01
