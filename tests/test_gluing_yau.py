"""Checks of the results on desingularized Clifford tori: python -m unittest tests.test_gluing_yau"""
import json
import sys
import unittest
from pathlib import Path

import numpy as np
from scipy.sparse.linalg import eigsh

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "numerics"))
import chiral_gap as cg  # noqa: E402
import crossing_yau as cy  # noqa: E402
import doubled_sphere as ds  # noqa: E402
import doubling_yau as dy  # noqa: E402
import even_gap as eg  # noqa: E402
import gluing_yau as gy  # noqa: E402
import thickness_bound as tb  # noqa: E402
import two_piece as tp
import unordered_yau as uy  # noqa: E402

DATA = json.loads((ROOT / "results_gluing" / "gluing.json").read_text())


class Gluing(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.surf = {}
        for k, l, kind in ((2, 1, 1), (2, 1, -1), (3, 1, 1)):
            X, T, idx, G = gy.build(k, l, kind, 10).closed()
            cls.surf[k, l, kind] = X, gy.oriented(T)

    def test_force_formula(self):
        """Theorem 1 against a discretization that knows nothing about it."""
        rng = np.random.default_rng(11)
        for n in (2, 3, 6):
            f, w = rng.uniform(0, 2 * np.pi, n), rng.uniform(0.3, 2, n)
            num = gy.low(lambda j: gy.pencil(f, j, w))[1][0]
            self.assertAlmostEqual(num, gy.pencil_exact(f, w), delta=1e-6)

    def test_balance_and_window(self):
        for k in range(1, 7):
            self.assertAlmostEqual(gy.pencil_exact(np.pi * np.arange(2 * k) / k, np.ones(2 * k)), 2, delta=1e-12)
        self.assertAlmostEqual(gy.pencil_exact([0.3, 0.3], [1, 2]), 1, delta=1e-6)

    def test_closed_oriented_genus(self):
        for (k, l, kind), (X, T) in self.surf.items():
            self.assertEqual(gy.genus(X, T), 1 + 4 * k * (k - 1) * l)
            np.testing.assert_allclose(np.linalg.norm(X, axis=1), 1, atol=1e-9)

    def test_minimal_and_first_eigenvalue(self):
        """The coordinates satisfy K x = 2 M x up to the mesh error, and nothing lies below them."""
        for X, T in self.surf.values():
            K, M, _ = gy.fem(X, T)
            for x in X.T:
                self.assertAlmostEqual(x @ (K @ x) / (x @ (M @ x)), 2, delta=0.02)
            lam = np.sort(eigsh(K.tocsc(), 6, M.tocsc(), sigma=-0.1, return_eigenvectors=False))
            self.assertLess(abs(lam[0]), 1e-8)
            np.testing.assert_allclose(lam[1:5], 2, atol=0.02)
            self.assertGreater(lam[5], 4)

    def test_pair_is_different(self):
        """The two surfaces of a pair are different: their areas differ."""
        a = [gy.fem(*self.surf[2, 1, e])[1].sum() for e in (1, -1)]
        self.assertGreater(abs(a[0] - a[1]), 0.3)

    def test_neck_law(self):
        """Balance gives log(1/(m tau)) ~ m^2 / 4 pi, not tau log(1/tau) ~ 1/m^2."""
        r = [r["m"] ** 2 / np.log(1 / (r["m"] * r["balanced"])) / (4 * np.pi) for r in DATA["necks"] if r["m"] >= 10]
        self.assertTrue(all(a > b > 1 for a, b in zip(r, r[1:])))
        self.assertLess(r[-1], 1.04)
        for n in DATA["necks"]:
            self.assertLess(n["critical"], n["balanced"])

    def test_gap_and_high_genus(self):
        """The limit has the eigenvalues 0, 2 (four times), 4; the fifth eigenvalue of the surfaces decreases to 4."""
        for k in (2, 3, 5):
            lam = [x for x, _ in gy.low(lambda j: gy.pencil(np.pi * np.arange(2 * k) / k, j))]
            np.testing.assert_allclose(lam[:6], [0, 2, 2, 2, 2, 4], atol=1e-5)
        D = json.loads((ROOT / "results_gluing" / "high_genus.json").read_text())
        for k in (2, 3):
            five = [r["lam"][5] for r in D["surfaces"] if r["k"] == k]
            self.assertTrue(all(a > b > 4 for a, b in zip(five, five[1:])))
            self.assertLess(five[-1], 4.02)

    def test_stacks(self):
        """Ordered balanced heights: 4 is the smallest nonzero coupling eigenvalue.  Unordered: it is not."""
        rng = np.random.default_rng(1)
        for n in range(2, 9):
            h = np.cumsum(rng.uniform(0.1, 1, n))
            c, e = dy.couplings(h - h.mean())
            self.assertGreater(c.min(), 0)
            np.testing.assert_allclose(e[:2], [0, 4], atol=1e-9)
        np.testing.assert_allclose(dy.couplings(np.array([1.0, -2, 1]))[1], [0, 4 / 3, 4], atol=1e-9)

    def test_doubling(self):
        r = dy.doubling((5, 12))
        self.assertTrue(r["embedded"])
        np.testing.assert_allclose(r["lam"][:5], [0, 2, 2, 2, 2], atol=5e-3)
        self.assertGreater(r["odd"], 4)

    def test_unordered(self):
        """Closed immersed minimal surfaces with three sheets out of order have lam_1 < 2, with the mode (1, 0, -1)."""
        r = uy.surface((4, 6, 14))
        self.assertEqual(r["genus"], 49)
        np.testing.assert_allclose(r["lam"][2:6], [2] * 4, atol=5e-3)
        self.assertAlmostEqual(r["lam"][1], 1.146, delta=3e-3)
        self.assertLess(abs(r["mode"][1]), 1e-6)
        self.assertAlmostEqual(r["mode"][0], -r["mode"][2], places=6)
        self.assertAlmostEqual(uy.matched(20, 32), 4 / 3, delta=0.02)
        D = json.loads((ROOT / "results_gluing" / "unordered.json").read_text())
        for a, b in zip(D[::2], D[1::2]):                    # two meshes of the same surface
            self.assertEqual((a["ka"], a["kb"]), (b["ka"], b["kb"]))
            self.assertAlmostEqual(a["first"], b["first"], delta=0.01)
            self.assertLess(b["first"], 1.3)

    def test_two_piece(self):
        """Great spheres: out-of-order surfaces stay in two pieces although lam_1 < 2; Lawson's tori do not."""
        for r in json.loads((ROOT / "results_gluing" / "two_piece.json").read_text()):
            self.assertEqual(r["side"] > 1, "tau" in r["name"])
        X, T = tp.closed_unordered(4, 6)
        self.assertEqual(gy.genus(X, T), 49)
        E = np.concatenate([T[:, [0, 1]], T[:, [1, 2]], T[:, [2, 0]]])
        for v in np.eye(4):
            self.assertEqual(tp.pieces(E, X @ v, 3), (1, 1))
        X, T = tp.closed_tau(3, 1)
        E = np.concatenate([T[:, [0, 1]], T[:, [1, 2]], T[:, [2, 0]]])
        self.assertEqual(max(tp.pieces(E, X[:, 0], 3)), 3)

    def test_network(self):
        """Random trees: one sign change of a balanced height makes its eigenvalue the first nonzero one."""
        rng = np.random.default_rng(0)
        for _ in range(50):
            n = 7
            L = np.zeros((n, n))
            par = [0] + [int(rng.integers(i)) for i in range(1, n)]
            for i in range(1, n):
                c, j = rng.uniform(0.2, 2), par[i]
                L[[i, j], [i, j]] += c
                L[i, j] = L[j, i] = -c
            H = np.linalg.eigh(L)[1]
            for q in range(1, n):
                h = H[:, q]
                changes = sum(h[i] * h[par[i]] < 0 for i in range(1, n))
                self.assertEqual(changes == 1, q == 1)

    def test_crossing_term(self):
        """The two-sided Reilly identity with the crossing term, exactly on two great spheres."""
        for a in (np.pi / 2, 1.0, 0.4):
            r = cy.two_spheres(a)
            self.assertLess(abs(r["residual"]), 1e-6)
            self.assertGreater(r["T"], 0.1)
        for a in ((1.0, -1), (0.8, 0.5), (0.7, 0.4, 1.5), (1.2, -2, -3.0)):
            r = cy.linear_density(*a)
            self.assertLess(abs(r["residual"]), 1e-5)
        for t in cy.lawson_torus(3, 1) + cy.lawson_torus(5, 3):
            self.assertLess(t["X"], 0)                       # lam < 1 needs a negative crossing term
        for r in json.loads((ROOT / "results_gluing" / "crossing.json").read_text())["surfaces"]:
            self.assertLess(r["kappa_res"], 2)
            self.assertLess(r["c_star"], 0)
            self.assertGreater(r["min_T_over_W"], 2)

    def test_even_gap(self):
        """Mirror-even densities: a quick surface, the crossing control and the saved table."""
        r = eg.study(("xi", 1, 5, 6, 80))
        self.assertLess(r["all"]["kappa"], 3)
        self.assertGreater(max(r["one"].values()), 9)
        self.assertGreater(r["even"]["kappa"], 10)
        S = json.loads((ROOT / "results_hessian" / "even_gap.json").read_text())["surfaces"]
        for r in S:
            self.assertGreater(r["even"]["kappa"], 5)
            self.assertGreater(max(r["one"].values()), 2)
            if r["kind"] == "crossed":
                self.assertLess(r["first_parity"]["a swap"], -0.99)
            else:                                                       # the modes used are resolved
                high = r["even"]["high"][5:r["even"]["modes"]]
                self.assertLess(max(abs(h - 1) for h in high), 0.15)

    def test_chiral_gap(self):
        """No mirror: the left and right Gauss maps have different second moments; the criterion holds."""
        for e, chiral in ((1, True), (-1, False)):
            r = cg.study(("glued", 2, 1, e, 4, 40))
            self.assertEqual(max(abs(a - b) for a, b in zip(r["left"], r["right"])) > 0.1, chiral)
            self.assertGreater(r["kappa"], 6)
        for r in json.loads((ROOT / "results_hessian" / "chiral_gap.json").read_text()):
            self.assertLess(r["kappa"], 2 * r["lam"][0] - 2 + 1e-6)
            if r["kind"] == "glued" and r["p"][:3] != [2, 1, -1]:
                self.assertGreater(max(abs(a - b) for a, b in zip(r["left"], r["right"])), 0.1)
                self.assertGreater(r["kappa"], 6)

    def test_thickness_bound(self):
        """The cutoff inequality in closed form, the constant of the theorem, and the one-sided minimum on the Clifford torus."""
        for a, b in ((0, 1), (1, 1), (2, 1)):
            t, w, d = tb.clifford(a, b)
            self.assertGreater(t, 1.5 * d)
        for lam in (1.0, 2.0, 7.0, 30.0):
            self.assertGreater(tb.proved(lam), 1 / 3)
        r = tb.side((1, 1, 8, 30))
        for s in r["sides"]:
            self.assertAlmostEqual(s["kappa"], 0.8116, delta=0.03)

    def test_doubled_sphere(self):
        """Embedded doubled great spheres: tan(s) has small T/W, close to the minimum on the thin side; both sides give about 2."""
        r = [ds.thin((m, 16)) for m in (4, 8, 20, 40)]
        for a, b in zip(r, r[1:]):
            self.assertLess(b["ratio"], a["ratio"] / 2)
        for q in r:
            self.assertTrue(q["graph"] and q["lowest"] > 0)
            self.assertLess(q["ratio"], q["pointwise"])
            self.assertAlmostEqual(q["odd"]["x4"], 2, delta=0.01)
            self.assertGreater(q["odd"]["x3x4"], 2.5)
        s = ds.sides(("sphere", 4, 8, 40))
        self.assertLess(min(v["kappa"] for v in s["sides"]), r[0]["ratio"])
        self.assertAlmostEqual(s["both"], 2, delta=0.05)
        self.assertAlmostEqual(ds.slab(np.diag([1.0, -1]), [(0, 0), (np.sqrt(2), 0), (0, np.sqrt(2)), (2, 0)]), 6 - 3 * np.sqrt(2), places=9)

    def test_saved_results(self):
        self.assertEqual(len(DATA["surfaces"]), 16)
        for r in DATA["surfaces"]:
            self.assertEqual(r["genus"], r["expected"])
            np.testing.assert_allclose(r["lam"][1:5], 2, atol=0.0015)
            self.assertGreater(r["lam"][5], 4)
        for u in DATA["unions"]:
            np.testing.assert_allclose([x for x, _ in u["lam"][1:5]], 2, atol=1e-3)


if __name__ == "__main__":
    unittest.main()
