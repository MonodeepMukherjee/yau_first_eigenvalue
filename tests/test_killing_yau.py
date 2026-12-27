"""Checks of the results on rotations of S^3: python -m unittest tests.test_killing_yau"""
import json
import sys
import unittest
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "numerics"))
import killing_yau as ky  # noqa: E402

DATA = json.loads((ROOT / "results_killing" / "killing.json").read_text())


class Killing(unittest.TestCase):
    def test_exact_double_cover(self):
        """cos(a/2) on the double cover of the Clifford torus: eigenvalue 1/2, all relations hold."""
        r = ky.analyse(("cover", (2,), 36, 8))
        self.assertAlmostEqual(r["lam"][1], 0.5, delta=0.01)
        self.assertLess(max(r["orth"][1:3]), 1e-6)
        self.assertEqual(r["rank"], 4)

    def test_shape_operator_of_the_clifford_torus(self):
        s = ky.Surface(*ky.cover(1, 48))
        self.assertLess(np.abs(s.A2 - 2).max(), 0.02)
        self.assertLess(np.abs(s.H).max(), 0.02)

    def test_commutator_converges(self):
        a, b = (ky.analyse(("tau", (3, 1), n, 12))["commutator"] for n in (24, 48))
        self.assertLess(b, a / 3)

    def test_depth(self):
        """The hull test on a half-sphere and on a full sphere."""
        P = ky.sphere(4000)
        self.assertGreater(ky.depth(P, np.eye(3)), 0.95)
        self.assertLess(ky.depth(P[P[:, 2] > 0.3], np.eye(3)), 0)

    def test_nodal_domains_surround_the_centre(self):
        """Necessary for lam <= 2; fails for some higher eigenfunctions."""
        worst = []
        for r in DATA["surfaces"]:
            for lam, d in zip(r["lam"][1:], r["depth"]):
                worst.append((lam, min(min(x) for x in d)))
        self.assertGreater(min(d for lam, d in worst if lam < 2.01), 0.2)
        self.assertLess(min(d for lam, d in worst if lam > 3), -0.3)

    def test_plane_rotation_bound(self):
        for r in DATA["sectors"]["otsuki"]:
            for k in range(1, 6):
                self.assertGreaterEqual(r["low"][k], 2 + (k * k - 1) / r["rmax"] ** 2 - 1e-6)
            self.assertEqual(r["invariant_below"], 2 * r["p"] - 2)

    def test_helical_modes_lie_below_two(self):
        for r in DATA["sectors"]["tau"]:
            self.assertGreater(r["low"][0], 2)
            self.assertEqual(min(r["low"]) < 2 - 1e-6, (r["m"], r["k"]) != (1, 1))

    def test_rayleigh_quotients_of_rotations(self):
        for r in DATA["surfaces"]:
            self.assertGreater(min(r["rayleigh"]), 2)

    def test_high_genus_meshes(self):
        """Area of xi_{g,1} against the known expansion 8 pi (1 - log 2 / (2g + 2)) + O(g^-3)."""
        for r in DATA["necks"]:
            if r["g"] >= 6:
                self.assertAlmostEqual(r["area"] / r["area_series"], 1, delta=1e-3)
        t = [r["tangent"][0] for r in DATA["necks"] if r["g"] >= 3]
        self.assertLess(np.diff(t).max(), 0)
        self.assertGreater(np.diff([r["defect"][0] for r in DATA["necks"]]).min(), 0)

    def test_combined_with_two_piece_property(self):
        R = {r["name"]: r for r in json.loads((ROOT / "results_killing" / "two_piece.json").read_text())}
        for r in R.values():
            self.assertEqual(r["violations"], 0)              # the theorem
            self.assertEqual(r["islands"], 0)
            if r["embedded"]:
                self.assertEqual(r["worst"]["x"], 1)          # Ros
        for g in (31, 49, 81):                                # not sufficient
            r = R[f"out of order, genus {g}"]
            self.assertLess(r["lam1"], 1.5)
            self.assertEqual(r["worst"]["x"], 1)
            self.assertGreater(min(r["nodal_x"], r["nodal_wedge"], *r["nodal_gauss"]), 0)

    def test_rotations_may_cut_embedded_surfaces_into_more_pieces(self):
        import killing_two_piece as kt
        s = ky.Surface(*kt.tp.gy.build(2, 1, 1, 16).closed()[:2])
        m = np.asarray(s.M.sum(1)).ravel()
        second = 0
        for g in s.gauss:
            for w in (g @ [-.09, -.32, -.94], g @ [.09, .32, .94]):
                a = np.sort(np.bincount(kt.labels(kt.edges(s.T), w > 0)[w > 0], m[w > 0]))
                second = max(second, a[-2] / m.sum() if len(a) > 1 else 0)
        self.assertGreater(second, 0.2)


if __name__ == "__main__":
    unittest.main()
