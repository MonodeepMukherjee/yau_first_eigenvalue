"""Checks of the S3-symmetric closed curves behind results_three/THREE_FACTOR_REPORT.md."""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(__file__)), "numerics"))
import three_factor as T  # noqa: E402


def test_s3_curve_meets_both_mirror_conditions_and_is_embedded():
    """For m = (1,1,1) the curve has the mirrors that isLeast_dim_of_permutations needs."""
    root = T.find_s3_roots(1)[0]
    assert root["first_wall"] == [1, 2]
    chk = T.check_s3(1, root["x"], root["t_first_hit"])
    assert chk["mirror01_residual"] < 1e-8 and chk["mirror02_residual"] < 1e-8
    assert chk["closure"] < 1e-8
    assert chk["min_separation_far_pairs"] > 0.1
    # interior crossings in one period: the endpoints 0 and 1 of the wall r0 = r1 are not sampled
    cr = chk["wall_crossings_over_L"]
    assert len(cr["12"]) == 1 and abs(cr["12"][0] - 0.5) < 2e-3
    assert all(abs(a - b) < 2e-3 for a, b in zip(cr["13"], [1 / 3, 5 / 6]))
    assert all(abs(a - b) < 2e-3 for a, b in zip(cr["23"], [1 / 6, 2 / 3]))


def test_second_root_is_the_same_curve_started_at_its_midpoint():
    """The other orthogonal root of the wall search is the midpoint of the first curve."""
    roots = T.find_s3_roots(1)
    first = next(r for r in roots if r["first_wall"] == [1, 2])
    other = next(r for r in roots if r["first_wall"] == [0, 2])
    chk = T.check_s3(1, first["x"], first["t_first_hit"])
    assert abs(chk["angle_at_half_period"] - other["x"]) < 1e-6


def test_lambda_one_invariant_is_about_twice_n():
    """λ₁^inv / n = 2.07 for p = 1 (N = 1440): above n, as the S3 criterion requires."""
    root = T.find_s3_roots(1)[0]
    chk = T.check_s3(1, root["x"], root["t_first_hit"])
    sol = T.integrate((1, 1, 1), T.s3_start(root["x"]), chk["L"])
    lam = T.fem_periodic((1, 1, 1), sol, chk["L"], 1440)
    assert 2.0 < lam / 4 < 2.1
