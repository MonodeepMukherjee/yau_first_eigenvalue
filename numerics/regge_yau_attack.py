"""Regge-calculus attack on Yau's first-eigenvalue conjecture (surfaces in S^3).

A closed minimal surface is replaced by a Regge manifold: flat triangles glued along
edges, with the squared edge lengths q_e = l_e^2 as the only metric variables. Curvature
sits in the vertex deficit angles. lambda_1 is a function of q alone, and
    d lambda / d q_e = u^T (dK/dq_e - lambda dM/dq_e) u,   u^T M u = 1.

Experiments: Gauss-Bonnet and Gauss equation from deficits; Regge stress of the
coordinate functions; conformal perturbations; ascent of lambda_1 * Area in q.
Negative control: the immersed, non-embedded Lawson torus tau_{3,1}, where lambda_1 < 2.

Usage: python3 numerics/regge_yau_attack.py    (writes benchmarks/regge_yau.json)
"""
import json
import math
import os
import sys
from concurrent.futures import ProcessPoolExecutor

import numpy as np
import scipy.sparse as sp
from scipy.optimize import minimize
from scipy.sparse.linalg import eigsh, splu

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from yau_lawson_lambda1 import (  # noqa: E402
    assemble, lawson_corners, plateau_piece, tri_area_grad)

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


class Regge:
    """Combinatorial closed triangulated surface; metrics are vectors q of l_e^2."""

    def __init__(self, F, nV):
        self.F, self.nV = np.asarray(F), nV
        # edge c of a triangle is opposite its vertex c
        he = np.stack([self.F[:, [1, 2]], self.F[:, [2, 0]], self.F[:, [0, 1]]], 1)
        he = np.sort(he.reshape(-1, 2), axis=1)
        self.E, inv, cnt = np.unique(he, axis=0, return_inverse=True, return_counts=True)
        if not (cnt == 2).all():
            raise ValueError("not a closed surface")
        self.FE = inv.reshape(-1, 3)
        self.chi = nV - len(self.E) + len(self.F)

    def lengths2(self, X):
        return ((X[self.E[:, 0]] - X[self.E[:, 1]]) ** 2).sum(1)

    def disc(self, q):
        """16 A^2 per triangle; positive iff the triangle inequalities hold."""
        a, b, c = q[self.FE].T
        return 2 * (a * b + b * c + c * a) - a * a - b * b - c * c

    def areas(self, q):
        return 0.25 * np.sqrt(self.disc(q))

    def deficits(self, q):
        A = self.areas(q)
        Q = q[self.FE]
        ang = np.stack([np.arctan2(4 * A, Q[:, (c + 1) % 3] + Q[:, (c + 2) % 3] - Q[:, c])
                        for c in range(3)], 1)
        return 2 * math.pi - np.bincount(self.F.ravel(), ang.ravel(), self.nV)

    def dual_areas(self, q):
        return np.bincount(self.F.ravel(), np.repeat(self.areas(q) / 3, 3), self.nV)

    def matrices(self, q):
        A, Q, F = self.areas(q), q[self.FE], self.F
        rows, cols, k, m = [], [], [], []
        for c in range(3):
            i, j = F[:, (c + 1) % 3], F[:, (c + 2) % 3]
            w = (Q[:, (c + 1) % 3] + Q[:, (c + 2) % 3] - Q[:, c]) / (8 * A)
            rows += [i, j, i, j]
            cols += [j, i, i, j]
            k += [-w, -w, w, w]
            m += [A / 12, A / 12, A / 12, A / 12]  # diagonal entries sum to A/6
        idx = (np.concatenate(rows), np.concatenate(cols))
        shape = (self.nV, self.nV)
        return (sp.csc_matrix((np.concatenate(k), idx), shape),
                sp.csc_matrix((np.concatenate(m), idx), shape))

    def spectrum(self, q, k=8):
        K, M = self.matrices(q)
        v0 = np.random.default_rng(0).standard_normal(self.nV)
        w, U = eigsh(K, k=k, M=M, sigma=-0.05, which="LM", v0=v0)
        o = np.argsort(w)
        return w[o], U[:, o]

    def to_edges(self, t):
        return np.bincount(self.FE.ravel(), t.ravel(), len(self.E))

    def d_area_tri(self, q):
        Q = q[self.FE]
        return (Q.sum(1, keepdims=True) - 2 * Q) / (16 * self.areas(q)[:, None])

    def d_forms(self, q, u):
        """(d/dq_e u^T K u, d/dq_e u^T M u) with nodal values u frozen."""
        A, Q, dA = self.areas(q), q[self.FE], self.d_area_tri(q)
        U = u[self.F]
        d2 = np.stack([(U[:, (c + 1) % 3] - U[:, (c + 2) % 3]) ** 2 for c in range(3)], 1)
        # u^T K u on a triangle = N / (8A), N = sum_c d2_c (q_a + q_b - q_c)
        N = (d2 * (Q.sum(1, keepdims=True) - 2 * Q)).sum(1)
        dN = d2.sum(1, keepdims=True) - 2 * d2
        dK = dN / (8 * A[:, None]) - (N / (8 * A ** 2))[:, None] * dA
        mean2 = ((U ** 2).sum(1) + U.sum(1) ** 2) / 12
        return self.to_edges(dK), self.to_edges(dA * mean2[:, None])

    def refine(self, q):
        """Split every flat triangle in 4. The cone metric itself is unchanged."""
        mid = self.nV + self.FE
        F = self.F
        F2 = np.concatenate([np.stack([F[:, 0], mid[:, 2], mid[:, 1]], 1),
                             np.stack([F[:, 1], mid[:, 0], mid[:, 2]], 1),
                             np.stack([F[:, 2], mid[:, 1], mid[:, 0]], 1), mid])
        R = Regge(F2, self.nV + len(self.E))
        # every child edge is half of a parent edge parallel to it; order is per-corner
        P = self.FE
        child = np.concatenate([P, P[:, [1, 2, 0]], P[:, [2, 0, 1]], P])
        q2 = np.empty(len(R.E))
        q2[R.FE.ravel()] = q[child.ravel()] / 4
        return R, q2


def lam_area(R, q):
    return R.spectrum(q, 3)[0][1] * R.areas(q).sum()


def refined_lam_area(R, q):
    """lambda_1*Area of the exact cone metric: two refinements, then Richardson."""
    R1, q1 = R.refine(q)
    R2, q2 = R1.refine(q1)
    a, b = lam_area(R1, q1), lam_area(R2, q2)
    return b + (b - a) / 3


# ---------------------------------------------------------------- surfaces
def torus_faces(a, b, shift=0):
    """a x b grid; the b-direction closes up with a shift in the a-direction."""
    def vid(i, j):
        return ((i + shift * (j // b)) % a) * b + j % b
    F = []
    for i in range(a):
        for j in range(b):
            p, r, s, t = vid(i, j), vid(i + 1, j), vid(i + 1, j + 1), vid(i, j + 1)
            F += [(p, r, s), (p, s, t)]
    return np.array(F)


def clifford(n):
    t = 2 * math.pi * np.arange(n) / n
    x, y = (z.ravel() for z in np.meshgrid(t, t, indexing="ij"))
    X = np.stack([np.cos(x), np.sin(x), np.cos(y), np.sin(y)], 1) / math.sqrt(2)
    return X, torus_faces(n, n)


def lawson_tau(m, k, n):
    """Immersed minimal torus tau_{m,k}, m and k odd, as a quotient of [0,2pi)x[0,pi)."""
    a, b = 2 * max(m, 2) * n, 2 * n
    x, y = (z.ravel() for z in np.meshgrid(2 * math.pi * np.arange(a) / a,
                                           math.pi * np.arange(b) / b, indexing="ij"))
    X = np.stack([np.cos(m * x) * np.cos(y), np.sin(m * x) * np.cos(y),
                  np.cos(k * x) * np.sin(y), np.sin(k * x) * np.sin(y)], 1)
    return X, torus_faces(a, b, a // 2)


def sphere(level):
    from scipy.spatial import ConvexHull
    p = (1 + 5 ** .5) / 2
    V = np.array([(0, s, t * p) for s in (1, -1) for t in (1, -1)])
    V = np.concatenate([V, V[:, [1, 2, 0]], V[:, [2, 0, 1]]])
    V /= np.linalg.norm(V, axis=1, keepdims=True)
    F = ConvexHull(V).simplices
    for _ in range(level):
        R = Regge(F, len(V))
        mid = V[R.E].sum(1)
        F = R.refine(R.lengths2(V))[0].F
        V = np.concatenate([V, mid / np.linalg.norm(mid, axis=1, keepdims=True)])
    return np.pad(V, ((0, 0), (0, 1))), F


def lawson_xi(m, k, n):
    """Lawson surface xi_{m,k}. The fixed-point solver drifts tangentially and never
    settles, so take a short run of it and then minimise area over normal graphs."""
    X, T, edges, _ = plateau_piece(lawson_corners(m, k), n, 60)
    ii, jj = np.meshgrid(np.arange(n + 1), np.arange(n + 1), indexing="ij")
    free = np.where(((ii > 0) & (ii < n) & (jj > 0) & (jj < n)).ravel())[0]
    G = X.reshape(n + 1, n + 1, 4)
    du = (G[2:, 1:-1] - G[:-2, 1:-1]).reshape(-1, 4)
    dv = (G[1:-1, 2:] - G[1:-1, :-2]).reshape(-1, 4)
    # unit vector orthogonal to position and both tangents
    N = np.linalg.svd(np.stack([X[free], du, dv], 1))[2][:, 3]
    N *= np.sign(np.linalg.det(np.stack([X[free], du, dv, N], 1)))[:, None]

    def place(s):
        Y = X.copy()
        Y[free] = (X[free] + s[:, None] * N) / np.sqrt(1 + s ** 2)[:, None]
        return Y

    def fun(s):
        Y = place(s)
        A, g = tri_area_grad(Y, T)
        c = np.sqrt(1 + s ** 2)[:, None]
        return A, ((N / c - s[:, None] * Y[free] / c ** 2) * g[free]).sum(1)

    r = minimize(fun, np.zeros(len(free)), jac=True, method="L-BFGS-B",
                 options=dict(maxiter=5000, maxfun=10000, ftol=1e-15, gtol=1e-9))
    if np.abs(fun(r.x)[1]).max() > 1e-6:
        raise RuntimeError(f"Plateau polish did not converge: {np.abs(r.jac).max():.1e}")
    return assemble(place(r.x), T, edges)[:2]


SURFACES = {
    "equator S2": (lambda n: sphere({8: 3, 16: 4}[n]), 0, True),
    "Clifford": (lambda n: clifford(3 * n), 1, True),
    "xi_2,1": (lambda n: lawson_xi(2, 1, n), 2, True),
    "xi_3,1": (lambda n: lawson_xi(3, 1, n), 3, True),
    "xi_2,2": (lambda n: lawson_xi(2, 2, n), 4, True),
    "tau_3,1 (immersed)": (lambda n: lawson_tau(3, 1, n), 1, False),
}


# ---------------------------------------------------------------- experiments
def stress(R, q, X):
    """Coordinate-function Regge stress, split into its K part and its M part.

    Returns (max |K part|, max |M part - dA|), both relative to max |dA|."""
    dK = sum(R.d_forms(q, X[:, c])[0] for c in range(4))
    dM = sum(R.d_forms(q, X[:, c])[1] for c in range(4))
    dA = R.to_edges(R.d_area_tri(q))
    s = np.abs(R.to_edges(np.abs(R.d_area_tri(q)))).max()
    return float(np.abs(dK).max() / s), float(np.abs(dM - dA).max() / s)


def conformal_test(R, q, trials=60, seed=1):
    """Ratio of lambda_1*Area after/before random vertex scalings of the lengths."""
    rng = np.random.default_rng(seed)
    base = lam_area(R, q)
    W, U = R.spectrum(q, 21)
    out = []
    for _ in range(trials):
        s = U[:, 1:] @ (rng.standard_normal(20) / np.sqrt(W[1:]))
        s *= rng.uniform(0.02, 0.3) / np.abs(s).max()
        q2 = q * np.exp(s[R.E].sum(1))  # l -> l exp((s_i+s_j)/2)
        if R.disc(q2).min() > 0:
            out.append((float(np.abs(s).max()), float(lam_area(R, q2) / base)))
    return out


def ascend(R, X, mode, steps, seed_size, p=60.0, neig=9):
    """Backtracking ascent of a soft minimum of lambda_i*Area over smooth Regge metrics.

    mode "conformal": q_e = q0_e exp(s_i + s_j), one scalar per vertex.
    mode "all": q_e = q0_e + d_e^T (h_i + h_j)/2 d_e, a symmetric 4x4 h per vertex.
    Eigenvalues are taken on the once-refined triangulation of the same cone metric and
    the gradient is pulled back; the search direction is H^1-smoothed. Without both, the
    ascent exploits the mesh instead of the metric."""
    q0, (I, J) = R.lengths2(X), R.E.T
    K0, M0 = R.matrices(q0)
    d = X[I] - X[J]
    iu = np.triu_indices(4)
    B = d[:, iu[0]] * d[:, iu[1]] * np.where(iu[0] == iu[1], 0.5, 1.0)
    smooth = splu((K0 / 6 + M0).tocsc()).solve
    R1, _ = R.refine(q0)
    child = np.concatenate([R.FE, R.FE[:, [1, 2, 0]], R.FE[:, [2, 0, 1]], R.FE]).ravel()
    parent = np.empty(len(R1.E), int)
    parent[R1.FE.ravel()] = child
    guard = 0.2 * R.disc(q0) / q0[R.FE].max(1) ** 2

    def metric(z):
        if mode == "conformal":
            return q0 * np.exp(z[I, 0] + z[J, 0])
        return q0 + ((z[I] + z[J]) * B).sum(1)

    def pullback(z, g):
        c = (g * metric(z))[:, None] if mode == "conformal" else g[:, None] * B
        out = np.zeros_like(z)
        np.add.at(out, I, c)
        np.add.at(out, J, c)
        return out

    def valid(q):
        return q.min() > 0 and (R.disc(q) > guard * q[R.FE].max(1) ** 2).all()

    def soft(q):
        q1 = q[parent] / 4
        w, U = R1.spectrum(q1, neig)
        A = R1.areas(q1).sum()
        L = w[1:] * A
        e = np.exp(-p * (L / L[0] - 1))
        return L[0] * (1 - np.log(e.sum()) / p), L, e / e.sum(), w, U, A, q1

    z = np.zeros((R.nV, 1 if mode == "conformal" else 10))
    noise = smooth(M0 @ np.random.default_rng(5).standard_normal(z.shape))
    z += seed_size * noise / np.abs(noise).max()
    if not valid(metric(z)):
        raise RuntimeError("seed metric violates the triangle-quality guard")
    cur, step = soft(metric(z)), 0.05
    hist, why = [float(cur[1][0])], "step budget"
    for _ in range(steps):
        f, L, wt, w, U, A, q1 = cur
        g = np.zeros(len(q1))
        dA = R1.to_edges(R1.d_area_tri(q1))
        for i in np.where(wt > 1e-6)[0]:
            dK, dM = R1.d_forms(q1, U[:, i + 1])
            g += wt[i] * (A * (dK - w[i + 1] * dM) + w[i + 1] * dA)
        dz = smooth(pullback(z, np.bincount(parent, g, len(q0)) / 4))
        dz /= np.abs(dz).max()
        while step > 1e-5:
            q = metric(z + step * dz)
            if valid(q):
                new = soft(q)
                if new[0] > f:
                    break
            step /= 2
        else:
            why = "no further ascent step"
            break
        z, cur = z + step * dz, new
        step = min(1.6 * step, 0.1)
        hist.append(float(cur[1][0]))
    return metric(z), hist, why


def study(name):
    make, genus, emb = SURFACES[name]
    rows = []
    for n in (8, 16):
        X, F = make(n)
        R = Regge(F, len(X))
        q = R.lengths2(X)
        assert R.chi == 2 - 2 * genus, (name, R.chi)
        w, _ = R.spectrum(q, 12)
        d, A = R.deficits(q), R.areas(q).sum()
        sk, sm = stress(R, q, X)
        rows.append(dict(
            V=len(X), h=float(np.sqrt(q).mean()), area=float(A),
            gauss_bonnet_error=float(abs(d.sum() - 2 * math.pi * R.chi)),
            half_int_A2=float(A - d.sum()), eigenvalues=w.tolist(), stress_K=sk, stress_M=sm))
        if n == 8:
            conf = conformal_test(R, q)
    a, b = (r["eigenvalues"][1] for r in rows)
    r = (rows[0]["h"] / rows[1]["h"]) ** 2
    rec = dict(genus=genus, embedded=emb, levels=rows,
               lambda1_extrapolated=b + (b - a) / (r - 1), conformal=conf)
    print(f"{name:20s} V={rows[1]['V']:6d} area={rows[1]['area']:.3f} lam1={a:.4f},{b:.4f}->"
          f"{rec['lambda1_extrapolated']:.4f} GB={rows[1]['gauss_bonnet_error']:.1e} "
          f"stressK={rows[1]['stress_K']:.1e} stressM={rows[0]['stress_M']:.1e},"
          f"{rows[1]['stress_M']:.1e} conf max={max(c[1] for c in conf):.4f}", flush=True)
    return rec


ASCENTS = {"Clifford": lambda: clifford(14), "xi_2,1": lambda: lawson_xi(2, 1, 6),
           "tau_3,1 (immersed)": lambda: lawson_tau(3, 1, 4)}


def ascent_study(name, mode, steps=120):
    X, F = ASCENTS[name]()
    R = Regge(F, len(X))
    q, hist, why = ascend(R, X, mode, steps, seed_size=0.1)
    rec = dict(start=float(refined_lam_area(R, R.lengths2(X))), history=hist, stopped=why,
               twice_area=float(2 * R.areas(R.lengths2(X)).sum()),
               end_refined=float(refined_lam_area(R, q)),
               deficit_abs_max=float(np.abs(R.deficits(q)).max()))
    print(f"ascent {name} [{mode}]: start {rec['start']:.3f} (2A={rec['twice_area']:.3f}); "
          f"{hist[0]:.3f}->{hist[-1]:.3f} in {len(hist) - 1} ({why}); "
          f"refined end {rec['end_refined']:.3f}", flush=True)
    return rec


def main():
    with ProcessPoolExecutor(4) as ex:
        asc = {f"{k}|{m}": ex.submit(ascent_study, k, m)
               for m in ("all", "conformal") for k in ASCENTS}
        sur = {k: ex.submit(study, k) for k in SURFACES}
        out = {"surfaces": {k: f.result() for k, f in sur.items()},
               "ascent": {k: f.result() for k, f in asc.items()}}
    with open(os.path.join(ROOT, "benchmarks/regge_yau.json"), "w") as fh:
        json.dump(out, fh, indent=1)


if __name__ == "__main__":
    main()
