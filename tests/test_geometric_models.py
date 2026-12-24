"""Checks of scripts/geometric_models against exact values.  python3 -m pytest tests/test_geometric_models.py"""
import sys
from pathlib import Path

import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "scripts/geometric_models"), str(ROOT / "scripts")]


def test_scherk_shift():
    import m01_scherk_entropy as m
    assert m.coef(4, 2) == pytest.approx(3 * np.log(2))
    for f in (0.1, 0.5, 1.2):
        assert m.tilted(f) == pytest.approx(m.H(np.sin(f) ** 2), abs=1e-12)
    assert min(m.coef(2 * N, p) for N in range(2, 40) for p in range(2, N + 1)) > 0


def test_doubling_large_m_limits():
    import m02_doubling_cell as m
    s = m.spectrum(8, *m.solve_tau(8))
    assert s["odd"] == pytest.approx(4, abs=0.01) and s["even"] == pytest.approx(2, abs=0.01)


def test_crofton_constant_and_wendel_bound():
    import m03_crofton_cheeger as m
    n = np.arange(2, 500)
    assert m.c_n(2) == pytest.approx(0.5)                     # 2 pi / 4 pi
    assert (m.c_n(n) ** 2 < n / (2 * np.pi)).all()


def test_ruled_torus_pieces():
    import m04_two_piece as m
    X, T = m.ruled(3, 1)
    v = np.array([[1.0, 0, 0, 0], [0, 0, 1, 0], [0.3, 0.5, 0.2, 0.7]])
    assert list(m.pieces(X, T, v)) == [6, 2, 2]


@pytest.mark.parametrize("k,l,j,i", [(1, 1, 1, 0), (2, 3, 0, 1), (4, 2, 1, 1), (3, 3, 2, 1)])
def test_reilly_identity(k, l, j, i):
    import m05_reilly_budget as m
    assert abs(m.ledger(k, l, j, i)["defect"]) < 1e-6


def test_touching_ball_on_clifford_torus():
    import m06_touching_balls as m
    from gm_common import lawson
    phi, kap, _, _ = m.balls(*lawson(1, 1, 8))
    assert phi.max() == pytest.approx(1, abs=0.03) and kap.min() == pytest.approx(1, abs=0.03)


def test_delaunay():
    import m07_delaunay_tori as m
    assert m.spectrum(0.0, np.pi / 4 - 1e-4, 1)[0] == pytest.approx(2, abs=1e-3)
    H = 0.05
    lam, area, embedded, _ = m.spectrum(H, m.member(H, 2), 2)
    assert embedded and lam < 0.3 and area == pytest.approx(8 * np.pi, rel=0.01)


def test_penskoi_index():
    import m08_ruled_tori as m
    for a, b, idx in ((1, 1, 1), (3, 1, 5), (5, 3, 11)):
        ev = m.spectrum(a, b)[0][:, 0]
        assert (ev < 2 - 1e-8).sum() == idx and abs(ev - 2).min() < 1e-10


def test_hypertorus_n2():
    import m09_hypertori_blocks as m
    _, _, t, r, th, closure = m.profile(2, 1.23207)
    A, B = np.sin(r) * np.cos(th), np.sin(r) * np.sin(th)
    assert closure < 1e-9
    assert m.block(2, t, A, B, 0, 0)[1] == pytest.approx(3, abs=1e-4)
    assert m.block(2, t, A, B, 1, 0)[0] == pytest.approx(3, abs=1e-4)
    assert m.block(2, t, A, B, 1, 1)[0] > 3


def test_berger_round_case():
    import m10_berger_spheres as m
    assert m.torus(1) == 2 and m.sphere(1.0) == pytest.approx(2, abs=1e-5)
