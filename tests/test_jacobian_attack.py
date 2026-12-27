"""Checks of the Jacobian attack: exact derivatives, the factorisation identity, both outcomes."""
import sys
from pathlib import Path

import numpy as np
import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts" / "jacobian_attack"))
from core import Mesh, doubled_sphere, lawson, random_field, ruled_torus  # noqa: E402
from run import identity  # noqa: E402


@pytest.fixture(scope="module")
def xi21():
    X, T = lawson(2, 1, 4)
    return Mesh(T, len(X)), X


def test_jacobian_and_eigenvalue_gradient_match_finite_differences(xi21):
    me, X = xi21
    p = random_field(X, np.random.default_rng(0))
    X = me.move(X, me.normals(X), 0.05 * p)
    nu, h = me.normals(X), 1e-5
    fwd, bwd = me.move(X, nu, h * p), me.move(X, nu, -h * p)
    fd = (me.residual(fwd) - me.residual(bwd)) / (2 * h)
    assert abs(fd - me.jacobian(X, nu) @ p).max() < 1e-7 * abs(fd).max()
    w, U, b = me.extra(X)
    g = me.eig_gradient(X, nu, U[:, 0], w[0], b)
    assert g @ p == pytest.approx((me.extra(fwd)[0][0] - me.extra(bwd)[0][0]) / (2 * h), rel=1e-5)


def test_eigenvalue_jacobian_factors_through_jacobi_operator(xi21):
    d = identity(*xi21)
    assert d["rel_error"] < 0.03 and d["trace_rel"] < 1e-4
    s = d["sym4_singular_values"]
    assert s[8] > 1 and s[9] < 0.01  # rank 9: every trace-free direction
    assert sum(np.array(d["jacobi_spectrum"]) < -0.3) == 7  # Morse index 2g + 3


def test_perturbed_lawson_surface_returns_to_two(xi21):
    me, X = xi21
    Y = me.move(X, me.normals(X), 0.15 * random_field(X, np.random.default_rng(3)))
    Z, _ = me.solve(Y)
    r = me.report(Z, True)
    assert r["H_L2"] < 1e-9 and r["embedded"] and abs(r["lambda1"] - 2) < 0.05


def test_attack_detects_a_known_violation():
    X, T = ruled_torus(3, 1, 36, 54)  # as in run.py control 3 1 9
    me = Mesh(T, len(X))
    X, _ = me.solve(X)
    Y = me.move(X, me.normals(X), 0.05 * random_field(X, np.random.default_rng(1)))
    r = me.report(me.solve(Y)[0], True)
    assert r["H_L2"] < 1e-9 and not r["embedded"] and r["lambda1"] < 0.9


@pytest.mark.parametrize("necks", [2, 3, 4])
def test_doubled_sphere_topology(necks):
    X, T = doubled_sphere(necks, 0.2, 2)
    e = np.sort(np.vstack([T[:, [0, 1]], T[:, [1, 2]], T[:, [2, 0]]]), 1)
    ue, c = np.unique(e, axis=0, return_counts=True)
    assert (c == 2).all() and len(X) - len(ue) + len(T) == 2 - 2 * (necks - 1)
    assert Mesh(T, len(X)).embedded(X)
