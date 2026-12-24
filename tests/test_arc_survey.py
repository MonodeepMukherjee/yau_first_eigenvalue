"""Checks of the arc survey behind results_arcs/ARC_SURVEY_REPORT.md."""
import math
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(__file__)), "numerics"))
import arc_survey as A  # noqa: E402
import three_factor as tf  # noqa: E402


def test_arc_from_pi_over_6_on_side_zero_has_ratio_eight_thirds():
    """For m = (1,1,1), the arc from side 0 at π/6 reflects orthogonally on side 1, length 1.36."""
    m = (1, 1, 1)
    best = A.turning(m, 0, math.pi / 6)
    assert best is not None and best[0] < 1e-5 and best[2] == 1
    assert abs(best[1] - 1.36035) < 1e-3
    sol = tf.integrate(m, A.side_start(0, math.pi / 6), best[1] * (1 + 1e-9), None, rtol=1e-11)
    assert A.embedded_separation(sol, best[1]) > 0.1
    lam = A.arc_fem(m, sol, best[1], 800)
    assert abs(lam / 4 - 8 / 3) < 1e-4
