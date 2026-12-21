"""Fast checks of the Lawson-surface pipeline on surfaces with known answers."""
import os
import sys

import numpy as np
import pytest

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(__file__)), "scripts"))
import lawson_spectrum as L  # noqa: E402


@pytest.fixture(scope="module")
def clifford():
    return L.analyse(1, 1, 16)


@pytest.fixture(scope="module")
def xi12():
    return L.analyse(1, 2, 16, n_red=32)


def test_frame_geometry():
    P1, P2, Q1, Q2 = L.frame(2, 3)
    assert np.isclose(P1 @ Q1, 0) and np.isclose(P2 @ Q2, 0)
    assert np.isclose(np.arccos(P1 @ P2), np.pi / 4)  # P-spacing pi/(k+1)
    assert np.isclose(np.arccos(Q1 @ Q2), np.pi / 3)  # Q-spacing pi/(m+1)


def test_clifford_torus(clifford):
    r = clifford
    assert r["genus_mesh"] == 1 and r["manifold"] and r["oriented"]
    assert abs(r["area"] - 2 * np.pi ** 2) < 0.05
    assert r["mult_lambda1"] == 4 and r["lambda1_dev"] < 5e-3
    assert abs(r["min_non_coordinate"] - 4) < 0.05  # Clifford spectrum 2(p^2+q^2)
    assert (r["index"], r["nullity"]) == (5, 4)
    assert r["H_inf"] < 1e-6


def test_great_sphere():
    r = L.analyse(0, 2, 16, with_chars=False)
    assert r["genus_mesh"] == 0 and abs(r["area"] - 4 * np.pi) < 0.05
    assert r["mult_lambda1"] == 3 and r["lambda1_dev"] < 0.02
    assert abs(r["min_non_coordinate"] - 6) < 0.1
    assert (r["index"], r["nullity"]) == (1, 3)


def test_genus_two(xi12):
    r = xi12
    assert r["genus_mesh"] == 2 and r["group_order"] == 8 * 2 * 3
    assert r["mult_lambda1"] == 4 and r["lambda1"] > 1.99
    assert r["min_non_coordinate"] > 2.5  # nothing in the 1 < lambda < 2 zone
    assert (r["index"], r["nullity"]) == (7, 6)  # Kapouleas-Wiygul: 2g+3, nullity 6
    assert abs(r["gauss_bonnet_err"]) < 1e-8


def test_sector_consistency(xi12):
    """1-dim clusters of the full spectrum reappear in their N/D chamber problem."""
    for c in xi12["clusters"]:
        if c["dim"] == 1 and abs(c["chi_norm"] - 1) < 1e-3 and c["eig"] > 1e-6:
            lab = "".join("N" if g > 0 else "D" for g in c["gen_chars"])
            sec = [s for s in xi12["sectors"] if s["label"] == lab][0]
            assert min(abs(np.array(sec["eigenvalues"]) - c["eig"])) < 0.05


def test_irreducible_coordinate_clusters(xi12):
    coord = [c for c in xi12["clusters"] if c["coord_overlap"] > 0.5]
    assert sum(c["dim"] for c in coord) == 4
    assert all(abs(c["chi_norm"] - 1) < 1e-6 for c in coord)
