"""Checks of the single-mirror closed curves behind results_single/SINGLE_MIRROR_REPORT.md."""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(__file__)), "numerics"))
import single_mirror as S  # noqa: E402
import three_factor as T  # noqa: E402


def test_single_mirror_curve_for_m_1_1_2_is_embedded_with_ratio_about_two():
    """The one-mirror closed curve from the wall r0 = r1 at x = 0.4258 has λ₁^inv/n ≈ 2.05."""
    m = (1, 1, 2)
    root = next(r for r in S.closed_roots(m) if abs(r["x"] - 0.425812) < 1e-4)
    c = S.check(m, root["x"], root["T"])
    assert c["mirror01_residual"] < 1e-8 and c["closure"] < 1e-8
    assert c["min_separation_far_pairs"] > 0.1
    lam = T.fem_periodic(m, c.pop("sol"), c["L"], 1440)
    assert 2.0 < lam / 5 < 2.1
