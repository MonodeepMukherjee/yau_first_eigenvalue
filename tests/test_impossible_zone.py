import sys
import tempfile
import unittest
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import impossible_zone as iz  # noqa: E402


class Calibration(unittest.TestCase):
    def test_sphere_lambda1_is_2(self):
        errs = []
        for lev in (2, 3, 4):
            W, M, _ = iz.dec_ops(*iz.icosphere(lev))
            lam = iz.eigs(W, M, 5)[0]
            self.assertAlmostEqual(lam[0], 0, places=6)
            errs.append(abs(lam[1] - 2))
        self.assertLess(errs[-1], 1e-2)
        self.assertLess(errs[-1], errs[0])

    def test_clifford_torus_lambda1_is_2(self):
        errs = []
        for nu in (16, 32, 64):
            V, T = iz.necked_torus(nu, 1.0, 1.0)
            W, M, A = iz.dec_ops(V, T)
            errs.append(abs(iz.eigs(W, M, 4)[0][1] - 2))
            self.assertLess(iz.h_sup(V, W, M), 1e-6)
        self.assertLess(errs[-1], 2e-3)
        self.assertAlmostEqual(A, 2 * np.pi ** 2, delta=0.02)

    def test_clifford_hypersurfaces_n3(self):
        self.assertEqual(iz.clifford_hyper_l1(1), 3.0)
        self.assertEqual(iz.clifford_hyper_l1(2), 3.0)

    def test_lawson_xi11_is_clifford(self):
        V, T, bnd, W, M, _, _ = iz.lawson_patch(1, 1, 16)
        l1, _, _, _, copies, area, _ = iz.lawson_lambda1(V, T, 16)
        self.assertEqual(copies, 8)
        self.assertAlmostEqual(area, 2 * np.pi ** 2, delta=0.3)
        self.assertAlmostEqual(l1, 2.0, delta=0.1)

    def test_pipeline_quick_outputs_nonempty(self):
        with tempfile.TemporaryDirectory() as d:
            s = iz.main(f"{d}/v", f"{d}/r", quick=True)
            for p in Path(d).rglob("*"):
                if p.is_file():
                    self.assertGreater(p.stat().st_size, 100, p)
            self.assertEqual(len(list(Path(d).rglob("*.png"))), 3)
            self.assertEqual(s["impossible_zone_hits"], [])


if __name__ == "__main__":
    unittest.main()
