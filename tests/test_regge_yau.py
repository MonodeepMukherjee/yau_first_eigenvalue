"""Checks for numerics/regge_yau_attack.py."""
import math
import os
import sys

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "numerics"))
import regge_yau_attack as ry  # noqa: E402


def build(X, F):
    R = ry.Regge(F, len(X))
    return R, R.lengths2(X)


def test_gauss_bonnet_survives_arbitrary_lengths():
    for X, F in (ry.sphere(2), ry.clifford(12), ry.lawson_tau(3, 1, 4)):
        R, q = build(X, F)
        q = q * np.exp(0.05 * np.random.default_rng(0).standard_normal(len(q)))
        assert abs(R.deficits(q).sum() - 2 * math.pi * R.chi) < 1e-9


def test_eigenvalue_gradient_matches_finite_difference():
    R, q = build(*ry.sphere(1))
    rng = np.random.default_rng(1)
    q = q * np.exp(0.1 * rng.standard_normal(len(q)))  # makes lambda_1 simple
    w, U = R.spectrum(q, 4)
    dK, dM = R.d_forms(q, U[:, 1])
    v, e = rng.standard_normal(len(q)), 1e-5
    fd = (R.spectrum(q + e * v, 4)[0][1] - R.spectrum(q - e * v, 4)[0][1]) / (2 * e)
    assert abs((dK - w[1] * dM) @ v - fd) < 1e-6 * max(1, abs(fd))


def test_dirichlet_stress_vanishes_for_any_isometric_map():
    # no minimality needed: random vertices in R^4
    _, F = ry.sphere(1)
    X = np.random.default_rng(2).standard_normal((F.max() + 1, 4))
    R, q = build(X, F)
    assert ry.stress(R, q, X)[0] < 1e-9


def test_refinement_preserves_cone_metric():
    R, q = build(*ry.lawson_tau(3, 1, 4))
    R2, q2 = R.refine(q)
    d = R2.deficits(q2)
    assert np.allclose(d[:R.nV], R.deficits(q)) and np.allclose(d[R.nV:], 0)
    assert np.isclose(R2.areas(q2).sum(), R.areas(q).sum())


def test_spectra():
    R, q = build(*ry.clifford(48))
    assert np.allclose(R.spectrum(q, 5)[0][1:], 2, atol=0.02)
    R, q = build(*ry.lawson_tau(3, 1, 8))
    assert R.spectrum(q, 3)[0][1] < 1.7
