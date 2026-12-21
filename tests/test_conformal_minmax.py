"""Unit tests for scripts/attacks/conformal_minmax_attack.py (Hersch balancing etc.)."""
import math
import sys
import unittest
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts" / "attacks"))
import conformal_minmax_attack as C  # noqa: E402

PI = math.pi


class MobiusTests(unittest.TestCase):
    def test_mobius_maps_s3_to_s3_and_is_identity_at_zero(self):
        rng = np.random.default_rng(0)
        X = rng.normal(size=(500, 4))
        X /= np.linalg.norm(X, axis=1, keepdims=True)
        Y = C.mobius(X, [0.3, -0.5, 0.1, 0.4])
        np.testing.assert_allclose(np.linalg.norm(Y, axis=1), 1, atol=1e-12)
        np.testing.assert_allclose(C.mobius(X, np.zeros(4)), X, atol=1e-15)


class HerschS2Tests(unittest.TestCase):
    """Hersch (1970): on S^2, lambda_1 A <= 8 pi, with equality for round metrics."""

    def test_equator_is_already_balanced(self):
        V, F = C.sphere_mesh(0.0, 1500)
        st = C.analyse(V, F, 6)
        hb = C.hersch_balance(V, F, st)
        self.assertLess(hb["xi_norm"], 1e-6)  # Fibonacci mesh is only nearly symmetric
        self.assertAlmostEqual(st["lam1"], 2.0, delta=0.02)
        self.assertLessEqual(st["lam1"], hb["hersch_discrete"] + 1e-9)

    def test_latitude_sphere_balances_to_great_sphere_with_hersch_equality(self):
        t = 0.6
        V, F = C.sphere_mesh(t, 2000)
        st = C.analyse(V, F, 6)
        hb = C.hersch_balance(V, F, st)
        self.assertLess(hb["com_res"], 1e-10)
        xi = hb["xi"]
        self.assertLess(np.linalg.norm(xi[:3]), 1e-6)  # balancing along the x4 axis
        self.assertAlmostEqual(hb["conf_area"] / (4 * PI), 1.0, delta=5e-3)
        self.assertAlmostEqual(st["lam1"] * st["area"] / (8 * PI), 1.0, delta=5e-3)
        self.assertLessEqual(st["lam1"], hb["hersch_discrete"] + 1e-9)
        self.assertAlmostEqual(st["lam1"], 2 / (1 - t * t), delta=0.03)


class CliffordTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.V, cls.F = C.torus_mesh(1 / math.sqrt(2), 40)
        cls.st = C.analyse(cls.V, cls.F, 10)

    def test_clifford_spectrum_and_balance(self):
        st = self.st
        np.testing.assert_allclose(st["vals"][1:5], 2.0, atol=0.02)  # mult 4 = coordinates
        self.assertGreater(st["vals"][5], 3.9)
        hb = C.hersch_balance(self.V, self.F, st)
        self.assertLess(hb["xi_norm"], 1e-8)
        self.assertAlmostEqual(hb["hersch_discrete"], st["lam1"], delta=0.01)

    def test_clifford_maximises_area_in_its_conformal_orbit(self):
        amax, arg = C.conformal_area_max(self.V, self.F, starts=2, maxiter=300)
        self.assertAlmostEqual(amax / self.st["area"], 1.0, delta=1e-6)
        self.assertLess(arg, 1e-3)

    def test_rebalancing_a_mobius_image_and_willmore_invariance(self):
        Vp = C.mobius(self.V, [0.4, 0.0, 0.25, 0.0])
        st = C.analyse(Vp, self.F, 6)
        self.assertLess(st["area"], self.st["area"])
        self.assertAlmostEqual(st["W"] / (2 * PI ** 2), 1.0, delta=0.01)
        hb = C.hersch_balance(Vp, self.F, st)
        self.assertLess(hb["com_res"], 1e-10)
        self.assertLessEqual(st["lam1"], hb["hersch_discrete"] + 1e-9)
        self.assertLessEqual(st["lam1"] * st["area"], 2 * st["W"])  # Li-Yau + Hersch

    def test_jacobi_index_and_nullity(self):
        ind, nul, _ = C.jacobi_index(self.V, self.F, self.st, 5)
        self.assertEqual((ind, nul), (5, 4))
        V, F = C.sphere_mesh(0.0, 1500)
        st = C.analyse(V, F, 6)
        self.assertEqual(C.jacobi_index(V, F, st, 1)[:2], (1, 3))

    def test_first_eigenfunctions_have_two_nodal_domains(self):
        for i in range(1, 5):
            self.assertEqual(C.nodal_domains(self.F, self.st["vecs"][:, i]), 2)


class LawsonAndSteklovTests(unittest.TestCase):
    def test_xi_21_lambda1_index_and_modulus(self):
        pf = C.plateau_flow(C.LW.lawson_corners(2, 1), 10, iters=600)
        st = C.analyse(pf["V"], pf["F"], 10)
        self.assertAlmostEqual(st["lam1"], 2.0, delta=0.04)
        self.assertEqual(C.jacobi_index(pf["V"], pf["F"], st, 7)[0], 7)  # Kapouleas-Wiygul
        pc = C.plateau_flow(C.LW.lawson_corners(1, 1), 10, iters=600)
        self.assertAlmostEqual(C.quad_modulus(pc["X"], 10), 1.0, delta=1e-3)

    def test_steklov_flat_limit_and_hemisphere(self):
        self.assertAlmostEqual(C.steklov_ball(0.01) * 0.01, 1.0, delta=1e-3)
        self.assertAlmostEqual(C.steklov_ball(PI / 2), 4 / PI, delta=1e-8)

    def test_symbolic_identities_and_interval_certificates(self):
        self.assertTrue(all(C.symbolic_families().values()))
        self.assertTrue(all(c["certified"] for c in C.interval_claims()))


if __name__ == "__main__":
    unittest.main()
