"""Checks of the polyhedral results: python -m unittest tests.test_polyhedral"""
import sys
import unittest
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "numerics"))
import polyhedral_yau as py  # noqa: E402


class Polyhedral(unittest.TestCase):
    def test_coxeter_surfaces(self):
        for g, split, genus in (("A4", ((0, 1), (2, 3)), 6), ("A4", ((0, 3), (1, 2)), 11),
                                ("A4", ((0, 2), (1, 3)), 16), ("B4", ((0, 1), (2, 3)), 17)):
            r = py.coxeter_report(g, split)
            self.assertTrue(r["closed_surface"])
            self.assertEqual((r["genus"], r["negative"], r["nullity"]), (genus, 1, 4))
            self.assertLess(r["stationary_residual"], 1e-10)

    def test_coxeter_faces_embedded(self):
        """Central projection of a convex polytope: faces are planar and on its boundary."""
        V, _, faces, _ = py.coxeter("A4")
        W = py.walls(*py.GROUPS["A4"])
        D = np.linalg.inv(W)
        normals = np.concatenate([self.orbit(D[:, i], W) for i in range(4)])
        top = (V @ normals.T).max(0)
        on = V @ normals.T > top - 1e-9
        for F in faces.values():
            for c in F:
                self.assertGreaterEqual(on[c].all(0).sum(), 2)     # face of two facets
                self.assertEqual(np.linalg.matrix_rank(V[c] - V[c[0]], tol=1e-9), 2)

    @staticmethod
    def orbit(u, W):
        seen, todo = {}, [u]
        while todo:
            x = todo.pop()
            k = tuple(np.round(x, 6) + 0.0)
            if k not in seen:
                seen[k] = x
                todo += [x - 2 * (x @ n) * n for n in W]
        return np.array(list(seen.values()))

    def test_generic_orbit_points(self):
        rng = np.random.default_rng(1)
        D = np.linalg.inv(py.walls(*py.GROUPS["A4"]))
        for _ in range(5):
            V, nbr, _, om = py.coxeter("A4", u=D @ rng.uniform(0.2, 1, 4))
            M = py.vertex_matrix(V, nbr, om).toarray()
            ev = np.linalg.eigvalsh(M)
            self.assertLess(abs(M @ V).max(), 1e-10)
            self.assertEqual(((ev < -1e-8).sum(), (abs(ev) < 1e-8).sum()), (1, 4))

    def test_duoprism(self):
        rng = np.random.default_rng(3)
        for _ in range(40):
            M, X, *_ = py.duoprism(rng, *rng.integers(3, 8, 2))
            ev = np.linalg.eigvalsh(M) / abs(M).max()
            self.assertLess(abs(M @ X).max() / abs(M).max(), 1e-10)
            self.assertEqual(((ev < -1e-9).sum(), (abs(ev) < 1e-9).sum()), (1, 4))

    def test_countermodel(self):
        for t, index in ((0.5, 2), (0.99, 2), (1.01, 1), (2, 1)):
            self.assertEqual((py.k6(t) < -1e-9).sum(), index)

    def test_pinching_and_body(self):
        for m1, m2, kind in ((1, 1, "exchange"), (2, 1, "mirror")):
            e = py.arcs(m1, m2, kind, 25)[-1]
            b = py.body(e, m1, m2)
            self.assertGreater(b["f1"].min(), 0)
            self.assertGreater(b["f2"].min(), 0)
            self.assertLess(b["stress_error"], 1e-12)
            self.assertLess(b["derivative_error"], 1e-3)

    def test_isoparametric(self):
        self.assertAlmostEqual(py.isoparametric(2, 2, 3)[1], 5, 9)
        for m in (1, 2, 4, 8):
            self.assertAlmostEqual(py.isoparametric(3, m, m)[1], 3 * m - m / (2 * m + 1), 7)


if __name__ == "__main__":
    unittest.main()
