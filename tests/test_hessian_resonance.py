"""Checks of the two-sided Hessian identity on surfaces with known answers."""
import os
import sys

import numpy as np
import pytest

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(__file__)), "numerics"))
import hessian_resonance as H  # noqa: E402


@pytest.mark.parametrize("mu", [0.0, 1.5, 3.0])
@pytest.mark.parametrize("mode", [(1, 1), (2, 0), (2, 1)])
def test_identity_closed_form(mode, mu):
    j, l = mode
    lam, s = 2.0 * (j * j + l * l), H.clifford_mode(j, l, mu)
    W, T, F = (sum(x[q] for x in s) for q in ("flux", "T", "F"))
    assert abs((2 * lam - 2) * W - T - 2 * mu * (1 - mu / 3) * F) < 1e-5


def test_one_sided_quotient_falls_below_n():
    s = H.clifford_mode(1, 0, 0.0)
    q = [x["D"] / x["E"] for x in s]
    assert min(q) < 1 and max(q) > 5
    assert abs(sum(x["D"] + x["B"] - 2 * x["E"] for x in s)) < 1e-5


@pytest.mark.parametrize("mu", [0.0, 3.0])
def test_layer_operator_matches_ode(mu):
    """<S phi, phi> for the lambda = 4 modes of the Clifford torus against the exact 1/W."""
    X, T, base, perms = H.lawson_mesh(1, 1, 16)
    F = H.L.fem(X, T)
    lam, U = H.L.lowest(F["K"], F["M"], 9)
    S, = H.single_layer(X, T, F["A"], U, [mu], base, perms)
    d = np.diag((F["M"] @ U).T @ S)[5:9]
    exact = 1 / sum(x["flux"] for x in H.clifford_mode(1, 1, mu))
    assert np.allclose(d, exact, rtol=0.02)
