"""Checks of numerics/poincare_sphere.py against facts that do not come from the code itself."""
import sys
import unittest
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "numerics"))
import poincare_gap as pg  # noqa: E402
import poincare_hessian as ph  # noqa: E402
import poincare_kink as pk  # noqa: E402
import poincare_small_nu as pn  # noqa: E402
import poincare_sphere as ps  # noqa: E402


class Groups(unittest.TestCase):
    def test_orders_and_free_subgroups(self):
        for name in ps.DIAGRAMS:
            W = ps.group(name)[0]
            self.assertEqual(len(W), ps.ORDER[name])
            H = W[ps.deck(name)]
            self.assertEqual(len(H), ps.FREE[name][1])
            # free action on the sphere: no element but 1 has the eigenvalue 1
            d = np.abs(np.linalg.det(H - np.eye(4)))
            self.assertEqual(int((d < 1e-9).sum()), 1)

    def test_binary_icosahedral_group(self):
        W, _, idx, pt = ps.group("H4")
        H = ps.deck("H4")
        mem = set(H.tolist())
        com = {idx[ps.key(W[a] @ W[b] @ W[a].T @ W[b].T @ pt)] for a in H for b in H}
        self.assertEqual(com, mem)              # perfect: every element is a commutator
        # invariants of 2I (Klein): the degrees 12, 20, 30 generate them
        self.assertEqual(ps.invariant_degrees(40),
                         {0: 1, 12: 1, 20: 1, 24: 1, 30: 1, 32: 1, 36: 1, 40: 1})


class Optimization(unittest.TestCase):
    def test_derivatives(self):
        P = ps.Patch("H4", ps.SPLITS[0], 5)
        r = np.random.default_rng(1)
        a, d, h = 0.7 + 0.2 * r.random(36), r.normal(size=36), 1e-5
        _, g, H = P.area(a, 2)
        self.assertAlmostEqual((P.area(a + h * d) - P.area(a - h * d)) / (2 * h), g @ d, 7)
        num = (P.area(a + h * d, 1)[1] - P.area(a - h * d, 1)[1]) / (2 * h)
        np.testing.assert_allclose(num, H @ d, atol=1e-6)

    def test_saddle_satisfies_takahashi(self):
        """Minimal iff the coordinates satisfy -Delta x = 2 x: the weak residual tends to 0.

        Linear elements have order 1 in this (dual) norm, so it halves with the grid."""
        P = ps.Patch("A4", ps.SPLITS[0], 16)
        a = ps.saddles(P)[0][0]
        res = [ps.takahashi_residual(*q) for q in ps.refine("A4", ps.SPLITS[0], a, 16, 2)]
        np.testing.assert_allclose([res[1] / res[0], res[2] / res[1]], 0.5, atol=0.05)
        # a surface that is not minimal is recognized
        self.assertGreater(ps.takahashi_residual(P, ps.interface(P, 0.8)), 0.1)

    def test_whole_surface(self):
        P = ps.Patch("A4", ps.SPLITS[0], 16)
        a = ps.saddles(P)[0][0]
        w, _, _, chi = ps.spectrum(P, a, ps.group("A4")[1], 8, 0.5)
        self.assertEqual(chi, ps.euler("A4", ps.SPLITS[0]))
        np.testing.assert_allclose(w[1:5], 2, atol=2e-3)
        self.assertGreater(w[5], 4)


class Gap(unittest.TestCase):
    def test_transfer(self):
        P = ps.Patch("B4", ps.SPLITS[0], 16)
        a = ps.saddles(P)[0][0]
        w = pg.sector("B4", ps.SPLITS[0], a)[-1]
        self.assertLess(w["section_error"], 1e-12)          # the position is a section
        nu = w["eigenvalues"]
        np.testing.assert_allclose(nu[:4], 2, atol=2e-3)    # x and its three quaternion images
        self.assertGreater(nu[4], 4)
        lam = ps.spectrum(P, a, ps.cosets("B4", ps.deck("B4"))[1])[0][1]
        self.assertGreater(lam, nu[4] - 2)


    def test_resonant_reilly_identity(self):
        for ell in (2, 5):
            _, lhs, rhs = ph.check(ell)
            self.assertAlmostEqual(lhs / rhs, 1, 6)


    def test_kink(self):
        rng = np.random.default_rng(0)
        U = np.linalg.qr(rng.normal(size=(4, 4)))[0]
        x = ps.unit(0.3 * rng.normal(size=(6, 4)) + U[3])
        v, g, h = pk.local_solutions(x, U, 0.5, 8)
        h = pk.sphere_hessian(x, U, g, h)
        np.testing.assert_allclose(np.einsum("tiin->tn", h), -3 * v, atol=1e-9 * np.abs(v).max())
        a = ps.saddles(ps.Patch("H4", ps.SPLITS[0], 16))[0][0]
        sides, _ = pk.setup({"group": "H4", "split": ps.SPLITS[0], "angles16": a}, 4)
        H = D = 0
        for S in sides:
            self.assertLess(S.err, 1e-12)
            self.assertGreater(S.dirichlet(), 3)
            H += S.hessian(S.X, (3,))[0]            # coordinates: Hess x = -x g, so H = D
            D += (S.X * S.form(S.K, S.X)).sum()
        self.assertAlmostEqual(H / D, 1, 2)


    def test_small_nu(self):
        r = pn.lawson([(2, 2, False), (3, 3, False), (4, 4, True)])[0]
        self.assertTrue(r["Q8"])                        # so nu is the next odd eigenvalue
        np.testing.assert_allclose(r["odd"][:4], 2, atol=2e-3)
        self.assertTrue(5.6 < r["nu_odd"] < 5.8)
        circles = [np.array([1.0, 0, 0]), np.array([0, 1.0, 0])]
        np.testing.assert_allclose(pn.torus_union(circles)[:4], [2, 2, 5, 5], atol=5e-3)


class Ball(unittest.TestCase):
    def test_centre_moves_with_the_measure(self):
        r = np.random.default_rng(2)
        X = ps.unit(r.normal(size=(200, 4)))
        X, w = np.concatenate([X, -X]), np.full(400, 1 / 400)
        b = np.array([0.3, -0.5, 0.2, 0.4])
        c, _ = ps.conformal_centre(ps.mobius(b, X), w, np.zeros(4))
        np.testing.assert_allclose(c, b, atol=1e-10)
        pts = ps.unit(r.normal(size=(500, 4))) * r.uniform(0.01, 0.99, (500, 1))
        self.assertLess(ps.ball_functionals(X, w, pts)[0].max(), 0)

    def test_equality_for_antipodal_points(self):
        e = np.eye(4)[:1]
        F, _ = ps.ball_functionals(np.r_[e, -e], np.array([0.5, 0.5]), 0.6 * e)
        self.assertAlmostEqual(F[0], 0, 12)


if __name__ == "__main__":
    unittest.main()
