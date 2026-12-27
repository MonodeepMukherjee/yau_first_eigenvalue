"""Exact sparse Jacobians and constrained Gauss-Newton for surfaces in S^3.

Unknown: a normal displacement phi, one number per vertex, X -> normalise(X + phi nu).
Residual: r_i = H_i sqrt(A_i), H = trace mean curvature, so |r|^2 = int H^2 and r = 0 is a
discrete minimal surface.  r_i depends only on the 1-ring of i, so the Jacobian matrix dr/dphi has
the sparsity of the mesh and is computed to machine precision by complex steps on a distance-2
colouring.  Eigenvalue gradients use the same colouring.
"""
import sys
from pathlib import Path

import numpy as np
from scipy.sparse import bmat, coo_matrix, csc_matrix, csr_matrix, diags
from scipy.sparse.linalg import LinearOperator, eigsh, splu
from scipy.spatial import cKDTree

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from lawson_spectrum import assemble, solve_quad  # noqa: E402

EPS = 1e-30


# ---------------------------------------------------------------- surfaces
def lawson(m, k, n):
    s = assemble(solve_quad(m, k, n))
    return s["X"], s["T"]


def ruled_torus(m, k, nx, ny):
    """Lawson's immersed minimal torus tau_{m,k}, m and k odd; ny even."""
    i, j = (a.ravel() for a in np.meshgrid(np.arange(nx), np.arange(ny), indexing="ij"))
    x, y = np.pi * i / nx, 2 * np.pi * j / ny
    X = np.c_[np.cos(m * x) * np.cos(y), np.sin(m * x) * np.cos(y),
              np.cos(k * x) * np.sin(y), np.sin(k * x) * np.sin(y)]

    def nd(a, b):  # (x + pi, y) ~ (x, y + pi)
        return (a % nx) * ny + (b + (a // nx) * (ny // 2)) % ny
    a, b, c, d = nd(i, j), nd(i + 1, j), nd(i + 1, j + 1), nd(i, j + 1)
    return X, np.vstack([np.c_[a, b, c], np.c_[a, c, d]])


# ---------------------------------------------------------------- complex-safe geometry
def dot(a, b):
    return (a * b).sum(-1)


def unit(a):
    return a / np.sqrt(dot(a, a))[..., None]


def cross4(u, v, w):
    p = {(i, j): v[:, i] * w[:, j] - v[:, j] * w[:, i] for i in range(4) for j in range(i + 1, 4)}

    def det(a, b, c):
        return u[:, a] * p[b, c] - u[:, b] * p[a, c] + u[:, c] * p[a, b]
    return np.stack([det(1, 2, 3), -det(0, 2, 3), det(0, 1, 3), -det(0, 1, 2)], 1)


def tri(X, T):
    """Edge vectors, area and cotangent weights (half cotangents) of every triangle."""
    a, b, c = X[T[:, 0]], X[T[:, 1]], X[T[:, 2]]
    e = (c - b, a - c, b - a)
    d = np.stack([-dot(e[1], e[2]), -dot(e[2], e[0]), -dot(e[0], e[1])], 1)
    A = 0.5 * np.sqrt(dot(e[1], e[1]) * dot(e[2], e[2]) - d[:, 0] ** 2)
    return e, A, d / (4 * A[:, None])


class Mesh:
    """Connectivity: distance-2 colouring and scatter operators."""

    def __init__(self, T, nv):
        self.T, self.nv = T, nv
        nt = len(T)
        self.S = csr_matrix((np.ones(3 * nt), (T.T.ravel(), np.arange(3 * nt))), (nv, 3 * nt))
        r = np.repeat(T, 3, 1).ravel()
        c = np.tile(T, (1, 3)).ravel()
        A1 = csr_matrix((np.ones(len(r)), (r, c)), (nv, nv))
        A1.data[:] = 1
        self.A1 = A1
        A2 = (A1 @ A1).tocsr()
        col = -np.ones(nv, int)
        for i in np.argsort(-np.diff(A2.indptr)):
            used = set(col[A2.indices[A2.indptr[i]:A2.indptr[i + 1]]])
            q = 0
            while q in used:
                q += 1
            col[i] = q
        self.col, self.nc = col, col.max() + 1
        C = A1.tocoo()
        self.rows, self.cols = C.row, C.col
        self.tcol = col[T]

    def scatter(self, V3):
        """V3: list of three (nt, ...) corner arrays -> vertex sums."""
        return self.S @ np.concatenate(V3)

    # ---- geometry
    def normals(self, X):
        a, b, c = X[self.T[:, 0]], X[self.T[:, 1]], X[self.T[:, 2]]
        n = cross4(a + b + c, b - a, c - a)
        N = self.scatter([n, n, n])
        return unit(N - dot(N, X)[:, None] * X)

    def lumped(self, X):
        A = tri(X, self.T)[1] / 3
        return self.scatter([A, A, A])

    def residual(self, X):
        e, A, w = tri(X, self.T)
        g = [w[:, (i + 1) % 3, None] * e[(i + 1) % 3] - w[:, (i + 2) % 3, None] * e[(i + 2) % 3]
             for i in range(3)]
        return dot(self.scatter(g), self.normals(X)) / np.sqrt(self.scatter([A / 3] * 3))

    def move(self, X, nu, phi):
        return unit(X + phi[:, None] * nu)

    def jacobian(self, X, nu):
        """Exact sparse matrix d r / d phi at phi = 0."""
        D = np.empty((self.nc, self.nv))
        for q in range(self.nc):
            D[q] = self.residual(self.move(X, nu, 1j * EPS * (self.col == q))).imag / EPS
        v = D[self.col[self.cols], self.rows]
        return csr_matrix((v, (self.rows, self.cols)), (self.nv, self.nv))

    # ---- spectra
    def fem(self, X):
        T, nv = self.T, self.nv
        _, A, w = tri(X, T)
        i0, i1, i2 = T.T
        W = coo_matrix((w.T.ravel(), (np.r_[i1, i2, i0], np.r_[i2, i0, i1])), (nv, nv)).tocsr()
        W = W + W.T
        K = diags(np.asarray(W.sum(1)).ravel()) - W
        r, c = np.r_[i0, i1, i2, i1, i2, i0], np.r_[i0, i1, i2, i2, i0, i1]
        M = coo_matrix((np.r_[np.tile(A / 12, 3), np.tile(A / 12, 3)], (r, c)), (nv, nv)).tocsr()
        return K.tocsc(), (M + M.T).tocsc()

    def spectrum(self, X, nev=12):
        K, M = self.fem(X)
        v0 = np.sin(1.0 + np.arange(self.nv))
        w, U = eigsh(K, nev, M, sigma=-0.05, which="LM", v0=v0)
        o = np.argsort(w)
        return w[o], U[:, o]

    def extra(self, X, nev=3):
        """Lowest Rayleigh quotients on the complement of span{1, x1, .., x4}.

        If H = 0 that span is invariant, so lambda_1 < 2 iff the first of these is < 2."""
        K, M = self.fem(X)
        C = np.c_[np.ones(self.nv), X]
        B = M @ C
        s = 0.05
        lu = splu(bmat([[K + s * M, csc_matrix(B)], [csc_matrix(B.T), None]]).tocsc())
        z = np.zeros(5)
        op = LinearOperator((self.nv,) * 2, matvec=lambda b: lu.solve(np.r_[b.ravel(), z])[:-5],
                            dtype=float)
        v0 = np.sin(1.0 + np.arange(self.nv))
        v0 = op.matvec(M @ v0)
        w, U = eigsh(K, nev, M, sigma=-s, which="LM", OPinv=op, v0=v0)
        o = np.argsort(w)
        w, U = w[o], U[:, o]
        beta = np.linalg.solve(C.T @ B, C.T @ (K @ U[:, 0]))
        return w, U, beta

    def _form(self, X, u, mu, beta=None):
        """Per-triangle u'(K - mu M)u - 2 u'M C beta."""
        _, A, w = tri(X, self.T)
        U = u[self.T]
        e = sum(w[:, i] * (U[:, (i + 1) % 3] - U[:, (i + 2) % 3]) ** 2 for i in range(3))
        e = e - mu * A / 12 * ((U ** 2).sum(1) + U.sum(1) ** 2)
        if beta is not None:
            V = (beta[0] + X @ beta[1:])[self.T]
            e = e - 2 * A / 12 * ((U * V).sum(1) + U.sum(1) * V.sum(1))
        return e

    def eig_gradient(self, X, nu, u, mu, beta=None):
        """d mu / d phi for a simple, M-normalised eigenpair (extra mode if beta is given)."""
        g = np.zeros(self.nv)
        for q in range(self.nc):
            hit = self.tcol == q
            e = self._form(self.move(X, nu, 1j * EPS * (self.col == q)), u, mu, beta).imag / EPS
            t, c = np.nonzero(hit)
            np.add.at(g, self.T[t, c], e[t])
        return g

    # ---- quality
    def report(self, X, full=False):
        r = self.residual(X)
        A = self.lumped(X)
        H = r / np.sqrt(A)
        lam = self.spectrum(X, 8)[0]
        ex = self.extra(X)[0]
        out = dict(H_L2=float(np.linalg.norm(r)), H_max=float(abs(H).max()), area=float(A.sum()),
                   lambda1=float(lam[1]), extra=float(ex[0]), min_angle=self.min_angle(X))
        if full:
            out.update(lams=lam.tolist(), embedded=self.embedded(X))
        return out

    def min_angle(self, X):
        _, _, w = tri(X, self.T)
        return float(np.degrees(np.arctan2(1, 2 * w)).min())

    def embedded(self, X):
        """No edge crosses a non-adjacent triangle (stereographic picture, chordal mesh)."""
        T = self.T
        g = np.random.default_rng(0).normal(size=(4000, 4))
        g /= np.linalg.norm(g, axis=1, keepdims=True)
        Y = stereo(X, g[np.argmax(cKDTree(X).query(g)[0])])
        E = np.unique(np.sort(np.vstack([T[:, [0, 1]], T[:, [1, 2]], T[:, [2, 0]]]), 1), axis=0)
        P, D = Y[E[:, 0]], Y[E[:, 1]] - Y[E[:, 0]]
        cen = Y[T].mean(1)
        rad = np.linalg.norm(Y[T] - cen[:, None], axis=2).max(1)
        L = np.linalg.norm(D, axis=1) / 2
        nb = cKDTree(cen).query_ball_point(P + D / 2, L + rad.max())
        ei = np.repeat(np.arange(len(E)), [len(a) for a in nb])
        ti = np.concatenate([np.asarray(a, int) for a in nb])
        ok = np.linalg.norm(cen[ti] - (P + D / 2)[ei], axis=1) < L[ei] + rad[ti]
        ok &= ~(T[ti][:, :, None] == E[ei][:, None, :]).any((1, 2))
        ei, ti = ei[ok], ti[ok]
        a, b, c = (Y[T[ti, q]] for q in range(3))
        h = np.cross(D[ei], c - a)
        det = dot(b - a, h)
        det = np.where(abs(det) < 1e-300, 1e-300, det)
        s = P[ei] - a
        u = dot(s, h) / det
        q = np.cross(s, b - a)
        v, t = dot(D[ei], q) / det, dot(c - a, q) / det
        return not bool(((u >= 0) & (v >= 0) & (u + v <= 1) & (t >= 0) & (t <= 1)).any())

    def smooth(self, X, step=0.3, it=3):
        """Tangential relaxation: improves triangles, moves the surface only to second order."""
        P = diags(1 / (self.A1.sum(1).A1 if hasattr(self.A1.sum(1), "A1")
                       else np.asarray(self.A1.sum(1)).ravel())) @ self.A1
        for _ in range(it):
            nu = self.normals(X)
            d = P @ X - X
            X = unit(X + step * (d - dot(d, nu)[:, None] * nu))
        return X

    # ---- optimisation
    def solve(self, X, target=None, mode="extra", iters=60, tol=1e-9, damp=1e-3, cap=0.08,
              weight=300.0):
        """Levenberg-Marquardt on |r|^2 + weight (eigenvalue - target)^2 (no target: |r|^2)."""
        def value(X):
            if target is None:
                return 0.0, None, None
            if mode == "extra":
                w, U, b = self.extra(X)
                return w[0], U[:, 0], b
            w, U = self.spectrum(X, 7)
            return w[1], U[:, 1], None

        def cost(r, mu):
            return r @ r + (weight * (mu - target) ** 2 if target is not None else 0.0)
        hist = []
        r = self.residual(X)
        mu, u, b = value(X)
        for _ in range(iters):
            nu = self.normals(X)
            J = self.jacobian(X, nu)
            g, JJ, Ml = J.T @ r, J.T @ J, diags(self.lumped(X))
            if target is not None:
                a = self.eig_gradient(X, nu, u, mu, b)
                g = g + weight * (mu - target) * a
            old, done = cost(r, mu), False
            for _try in range(9):
                lu = splu((JJ + damp * Ml).tocsc())
                p = -lu.solve(g)
                if target is not None:  # rank-one update (Sherman-Morrison)
                    q = lu.solve(a)
                    p = p - weight * q * (a @ p) / (1 + weight * (a @ q))
                p *= min(1.0, cap / abs(p).max())
                Y = self.move(X, nu, p)
                rn = self.residual(Y)
                try:
                    mn, un, bn = value(Y)
                except RuntimeError:
                    damp *= 10
                    continue
                new = cost(rn, mn)
                if np.isfinite(new) and new < old:
                    done = True
                    break
                damp *= 6
            if not done:
                break
            X, r, mu, u, b = Y, rn, mn, un, bn
            damp = max(damp / 5, 1e-10)
            hist.append([float(np.linalg.norm(r)), float(mu)])
            if self.min_angle(X) < 8:
                X = self.smooth(X)
                r = self.residual(X)
                mu, u, b = value(X)
            if old - new < tol * max(old, 1e-12) or (target is None and r @ r < 1e-22):
                break
        return X, hist


def doubled_sphere(necks, eps, sub=3):
    """Two parallel copies of the equator S^2 joined by catenoidal necks of radius eps; the necks
    sit near equally spaced points of a great circle.  Genus = necks - 1, embedded."""
    g = (1 + 5 ** 0.5) / 2
    V = np.array([p for a in (-1, 1) for b in (-g, g)
                  for p in ((0, a, b), (a, b, 0), (b, 0, a))], float)
    d2 = ((V[:, None] - V[None]) ** 2).sum(-1)
    F = [(i, j, k) for i in range(12) for j in range(i + 1, 12) for k in range(j + 1, 12)
         if max(d2[i, j], d2[j, k], d2[i, k]) < 4.1]
    F = np.array([f if np.linalg.det(V[list(f)]) > 0 else (f[0], f[2], f[1]) for f in F])
    V = unit(V)
    for _ in range(sub):
        V, F = subdivide(V, F)
    th = 2 * np.pi * np.arange(necks) / necks
    ctr = np.array([np.argmax(V @ [np.cos(t), np.sin(t), 0]) for t in th])
    R = 0.8 * np.arccos(np.clip((V[ctr] @ V[ctr].T)[np.triu_indices(necks, 1)], -1, 1).max()) / 2
    P, h, rim = V.copy(), np.full(len(V), np.inf), np.zeros(len(V), bool)
    for c in ctr:
        ring = np.setdiff1d(np.unique(F[(F == c).any(1)]), [c])
        rim[ring] = True
        d = np.arccos(np.clip(V @ V[c], -1, 1))
        d0 = d[ring].max()
        near = (d < R) & (d > 0)
        s = np.clip(np.log(d[near] / d0) / np.log(R / d0), 0, 1)
        new = eps * (R / eps) ** s
        t = unit(V[near] - (V[near] @ V[c])[:, None] * V[c])
        P[near] = np.cos(new)[:, None] * V[c] + np.sin(new)[:, None] * t
        h[near] = eps * np.arccosh(np.maximum(new / eps, 1))
    h = np.minimum(h, eps * np.arccosh(R / eps))
    h[rim] = 0
    F = F[~np.isin(F, ctr).any(1)]
    keep = np.setdiff1d(np.arange(len(V)), ctr)
    lower = np.arange(len(V)) + len(V)
    lower[rim] = np.flatnonzero(rim)
    X = np.vstack([np.c_[np.cos(h)[:, None] * P, np.sin(h)],
                   np.c_[np.cos(h)[:, None] * P, -np.sin(h)]])
    T = np.vstack([F, lower[F][:, ::-1]])
    ids = np.unique(T)
    assert len(keep) == rim.sum() + (len(ids) - rim.sum()) // 2
    new = -np.ones(len(X), int)
    new[ids] = np.arange(len(ids))
    return X[ids], new[T]


def subdivide(X, T):
    """1 -> 4 subdivision; edge midpoints are pushed to S^3."""
    E = np.sort(np.vstack([T[:, [0, 1]], T[:, [1, 2]], T[:, [2, 0]]]), 1)
    ue, inv = np.unique(E, axis=0, return_inverse=True)
    a, b, c = inv.ravel().reshape(3, -1) + len(X)
    X = np.vstack([X, unit(X[ue[:, 0]] + X[ue[:, 1]])])
    return X, np.vstack([np.c_[T[:, 0], a, c], np.c_[a, T[:, 1], b], np.c_[c, b, T[:, 2]],
                         np.c_[a, b, c]])


def stereo(X, pole):
    p = np.asarray(pole, float) / np.linalg.norm(pole)
    B = np.linalg.svd(p[None])[2][1:]
    if np.linalg.det(np.vstack([p, B])) < 0:
        B[0] *= -1
    return (X @ B.T) / (1 - X @ p)[:, None]


def random_field(X, rng, deg=4):
    """Random smooth function: a polynomial of degree <= deg in the ambient coordinates."""
    f = np.zeros(len(X))
    for d in range(1, deg + 1):
        for _ in range(6):
            f += np.prod(X @ unit(rng.normal(size=(d, 4))).T, axis=1) * rng.normal()
    return f / abs(f).max()
