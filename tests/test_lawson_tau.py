"""Checks of the results on Lawson's tau_{m,k}: python -m unittest tests.test_lawson_tau"""
import sys
import unittest
from math import gcd
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "numerics"))
import lawson_tau as lt  # noqa: E402

PAIRS = [(m, k) for m in range(2, 10) for k in range(1, m) if gcd(m, k) == 1]


def tau(m, k, x, y):
    return np.array([np.cos(m * x) * np.cos(y), np.sin(m * x) * np.cos(y),
                     np.cos(k * x) * np.sin(y), np.sin(k * x) * np.sin(y)])


class LawsonTau(unittest.TestCase):
    def test_semilinear_equations(self):
        """-Lap f = tanh f and -Lap g = tan g, with the Laplacian by finite differences."""
        y, h = np.linspace(0.05, 6.2, 400), 1e-4
        for m, k in PAIRS:
            b = np.sqrt(m * m - k * k)
            for u, rhs in ((lambda t: np.arcsinh(b / k * np.cos(t)), np.tanh),
                           (lambda t: np.arcsin(b / m * np.sin(t)), np.tan)):
                flux = (lt.weight(m, k, y + h / 2) * (u(y + h) - u(y))
                        - lt.weight(m, k, y - h / 2) * (u(y) - u(y - h))) / h**2
                np.testing.assert_allclose(-flux / lt.weight(m, k, y), rhs(u(y)), atol=1e-4)

    def test_bounds(self):
        for m, k in PAIRS:
            r = lt.row((m, k))
            self.assertLess(r["lower"], r["lambda1"])
            self.assertLessEqual(r["lambda1"], r["upper"] + 1e-9)
            self.assertLess(r["upper"], 1)
            self.assertLess(r["upper_cos"], 1)

    def test_sharp_bounds(self):
        """c / (1 + 4 a^2) <= lambda_1 <= c = 4 K / (m^2 E), and the second sector for every m."""
        for m, k in PAIRS + [(17, 1), (17, 8), (24, 1), (24, 23)]:
            b, nu = lt.bounds(m, k), lt.sector(m, k, 2)[0]
            self.assertLessEqual(b["sharp"], nu)
            self.assertLessEqual(nu, b["upper_e2"])
            if m >= 7:
                self.assertLess(b["upper_e2"], b["neck"])
                self.assertAlmostEqual(nu, lt.row((m, k))["lambda1"], places=9)

    def test_cone_threshold(self):
        """lambda_1(T_{a,b}) >= 2 exactly if both cone angles are <= 2 pi."""
        rng = np.random.default_rng(3)
        for a, b in np.exp(rng.uniform(np.log(0.1), np.log(3), (120, 2))):
            lam, big, small = lt.cone(a, b)[0], max(a, b), min(a, b)
            self.assertEqual(lam >= 2, big <= 1)
            if big <= 1:
                self.assertGreaterEqual(lam, min(1 + 1 / big**2, 2 + 2 * (small / big) ** 2))
            self.assertGreaterEqual(lt.sector(big, small, 0, 64 + int(9 * big / small), torus=True)[1],
                                    2 + 2 * (small / big) ** 2)
        for b in (0.2, 0.5, 1):
            self.assertAlmostEqual(lt.cone(1, b)[0], 2)
        self.assertAlmostEqual(lt.cone(0.8, 0.8)[0], 1 + 1 / 0.64)
        for m, k in ((3, 1), (5, 1), (5, 3)):       # T_{m,k} and tau_{m,k} are isometric
            self.assertAlmostEqual(lt.cone(m, k)[0], lt.row((m, k))["lambda1"])

    def test_rotation_quotient(self):
        """Modes with m | j live on T_{1,k/m}, so they have eigenvalue >= 2."""
        for m, k in PAIRS:
            if m % 2 and k % 2:
                self.assertGreater(lt.sector(m, k, 0)[1], 2)
                self.assertAlmostEqual(lt.sector(m, k, m)[0], 2)

    def test_folding(self):
        """The rotations Z_k x Z_m act on tau_{m,k} by x -> x + 2 pi t / (mk), and the quotient of the
        torus is T_{1/k,1/m}, with cone angles 2 pi / k and 2 pi / m."""
        rng = np.random.default_rng(4)
        x, y = rng.uniform(0, 2 * np.pi, (2, 40))
        for m, k in ((3, 1), (5, 3), (7, 3), (9, 7)):
            for t in range(m * k):
                z = tau(m, k, x, y)
                z1, z2 = z[0] + 1j * z[1], z[2] + 1j * z[3]
                r = tau(m, k, x + 2 * np.pi * t / (m * k), y)
                np.testing.assert_allclose(r[0] + 1j * r[1], z1 * np.exp(2j * np.pi * (t % k) / k), atol=1e-12)
                np.testing.assert_allclose(r[2] + 1j * r[3], z2 * np.exp(2j * np.pi * (t % m) / m), atol=1e-12)
            for i in range(3):
                np.testing.assert_allclose(lt.sector(m, k, i * m * k, 120, torus=True)[:4],
                                           lt.sector(1 / k, 1 / m, i, 120, torus=True)[:4], atol=1e-7)
            self.assertGreaterEqual(lt.cone(1 / k, 1 / m)[0], 2 - 1e-9)

    def test_clifford(self):
        r = lt.row((1, 1))
        self.assertAlmostEqual(r["lambda1"], 2)
        self.assertEqual(r["mult1"], 4)

    def test_penskoi_index(self):
        for m, k in PAIRS:
            r = lt.row((m, k))
            self.assertLess(r["err_at_2"], 1e-9)
            self.assertEqual(r["index_of_2"], r["penskoi"])

    def test_independent_solver(self):
        """Second-order finite differences in y on the torus cover, filtered by the deck condition."""
        n = 1200
        y = 2 * np.pi * np.arange(n) / n
        for m, k in ((2, 1), (3, 1), (3, 2), (5, 3)):
            w, wh = lt.weight(m, k, y), lt.weight(m, k, y + np.pi / n)
            h2 = (2 * np.pi / n) ** 2
            i = np.arange(n)
            s = (i + n // 2) % n if m % 2 and k % 2 else (-i % n if m % 2 == 0 else (n // 2 - i) % n)
            low = []
            for j in range(3):
                A = np.diag((wh + np.roll(wh, 1)) / h2 + j * j / w)
                A[i, (i + 1) % n] = A[(i + 1) % n, i] = -wh / h2
                A /= np.sqrt(np.outer(w, w))
                P = (np.eye(n) + (-1) ** j * np.eye(n)[s]) / 2     # projection on the sector
                ev = np.linalg.eigvalsh(P @ A @ P + 1e3 * (np.eye(n) - P))
                low += [v for v in ev if 1e-6 < v < 100][:1]
            self.assertAlmostEqual(min(low), lt.row((m, k))["lambda1"], places=3)

    def test_sheets(self):
        """m sheets along y = 0: points not identified by (x, y) ~ (x + pi, s y) with one image."""
        for m, k in PAIRS:
            pts = [(2 * np.pi * i / m, 0.0) for i in range(m)] + \
                  [(2 * np.pi * i / m + np.pi / m, np.pi) for i in range(m)]
            for x, y in pts:
                np.testing.assert_allclose(tau(m, k, x, y), [1, 0, 0, 0], atol=1e-12)
            s = (lambda y: y + np.pi) if m % 2 and k % 2 else ((lambda y: -y) if m % 2 == 0
                                                               else (lambda y: np.pi - y))
            key = lambda x, y: (round(x / np.pi * m) % (2 * m), round(y / np.pi) % 2)  # noqa: E731
            classes = {frozenset((key(x, y), key(x + np.pi, s(y)))) for x, y in pts}
            self.assertEqual(len(classes), m)


if __name__ == "__main__":
    unittest.main()
