"""Checks of the results on Morse index and nullity: python -m unittest tests.test_index_yau"""
import json
import sys
import unittest
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "numerics"))
import gluing_yau as gy  # noqa: E402
import index_yau as iy  # noqa: E402

DATA = json.loads((ROOT / "results_index" / "index.json").read_text())
SURF = {r["name"]: r for r in DATA["surfaces"]}


class Index(unittest.TestCase):
    def test_known_index_of_lawson_surfaces(self):
        """Kapouleas-Wiygul: xi_{g,1} has index 2g + 3 and nullity 6."""
        for g in (2, 3):
            r = SURF[f"xi_{g},1"]
            self.assertEqual((r["genus"], r["index"], r["null"]), (g, 2 * g + 3, 6))

    def test_genus_two_from_scratch(self):
        X, T = iy.lawson(2, 1, 24)
        T = gy.oriented(T)
        self.assertEqual(gy.genus(X, T), 2)
        D, H, L, _ = iy.matrices(X, T)
        mu = iy.lowest(H, L, 14)[0]
        self.assertEqual(int((mu < -0.5).sum()), 7)
        self.assertEqual(int((np.abs(mu) < 0.5).sum()), 6)

    def test_identity_on_immersed_tori(self):
        """index = 1 + mult(2) + N + F, computed from four separate eigenvalue problems."""
        for m, k in ((3, 1), (5, 3), (7, 5)):
            t = iy.tau(m, k)
            self.assertGreater(t["N"], 0)
            self.assertEqual(t["index"], 1 + t["mult2"] + t["N"] + t["flow"])
            self.assertEqual(t["N"], t["dual"])
            self.assertEqual(t["null"], 5)

    def test_sectors(self):
        """In every symmetry type the index is at least the number of eigenvalues <= 2."""
        for r in DATA["surfaces"]:
            for q in r["sectors"]:
                self.assertAlmostEqual(q["index"], round(q["index"]), delta=0.02)
                self.assertGreaterEqual(q["index"], q["low"] - 0.02)
            self.assertAlmostEqual(sum(q["dim"] * q["index"] for q in r["sectors"]), r["index"], delta=0.1)
            self.assertAlmostEqual(sum(q["dim"] * q["low"] for q in r["sectors"]), 5, delta=0.1)

    def test_paths_decrease(self):
        for r in DATA["surfaces"]:
            self.assertLess(np.diff(np.array(r["path"]), axis=0).max(), 0.02)

    def test_characters(self):
        X, _ = iy.lawson(2, 2, 6)
        G, _ = iy.symmetries(X, np.pi / 6, np.pi / 6)
        chi, size, _ = iy.characters(G)
        self.assertEqual(size.sum(), len(G))
        self.assertAlmostEqual((np.abs(chi).max(1) ** 2).sum(), len(G), places=6)


if __name__ == "__main__":
    unittest.main()
