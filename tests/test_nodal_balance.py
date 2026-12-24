"""Checks of the nodal balancing identity and of the hull depth used to test it."""
import os
import sys

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(__file__)), "numerics"))
import nodal_balance as B  # noqa: E402

RNG = np.random.default_rng(1)


def test_depth_known_values():
    P = np.vstack([np.eye(4), -np.eye(4)])
    assert abs(B.depth(P) - 0.5) < 1e-12  # cross-polytope: inradius 1/2
    Q = RNG.normal(size=(200, 4))
    Q[:, 0] = abs(Q[:, 0]) + 0.1
    assert B.depth(Q) < 0
    Q[:, 0] = 0
    assert B.depth(Q) == 0


def test_balance_clifford_lambda_8():
    """A generic lam = 8 eigenfunction on the Clifford torus: both terms are nonzero."""
    res = []
    for n in (8, 16):
        X, T, *_ = B.H.lawson_mesh(1, 1, n)
        F = B.L.fem(X, T)
        lam, U = B.L.lowest(F["K"], F["M"], 13)
        u = U[:, 9:13] @ np.array([1.0, 0.3, -0.5, 0.2])
        N = B.components(T, u > 0)[0]
        b, s, mb, ms = B.balance(X, T, u, 8.0, N, B.zero_segments(X, T, u))
        assert np.linalg.norm(s) > 0.1 * (mb + ms)
        res.append(np.linalg.norm(b + s) / (mb + ms))
    assert res[1] < 0.01 and res[1] < res[0]


def test_immersed_torus_nodal_set_lies_in_great_circle():
    """tau_{3,1}: cos x f(y) vanishes on a great circle, and a hemisphere missing it has 3 pieces."""
    X, T, *_ = B.H.tau_mesh(3, 1, 120, 40)
    assert len(B.components(T, X[:, 0] > 1e-9)) == 3
    X, T, *_ = B.H.lawson_mesh(1, 2, 8)
    assert all(len(B.components(T, X[:, i] > 1e-9)) == 1 for i in range(4))
