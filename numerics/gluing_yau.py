"""Desingularized Clifford tori in S^3 and Yau's first eigenvalue conjecture.

W_k is the union of the k Clifford tori {theta_2 - theta_1 in (pi/k)Z}; all of them contain the two circles
C = {z_2 = 0} and C' = {z_1 = 0}.  Choe and Soret (arXiv:1304.3184) replace both circles by Karcher-Scherk
towers and get, for l >= 1, two embedded minimal surfaces of genus 1 + 4k(k-1)l.  For k = 2, l = 1, kind -1 it
is Lawson's xi_{3,3}.

This file builds them.  2kN geodesic arcs (N = 4kl) cut the surface into 2kN congruent quads.  One quad has two
sides on arcs; each of its other two sides is mapped to itself by a half-turn of S^3 that exchanges the quad
with its neighbour.  So one quad with linear boundary conditions determines everything.

    python3 numerics/gluing_yau.py            all computations, results_gluing/gluing.json
"""
import json
import multiprocessing as mp
from pathlib import Path

import numpy as np
from scipy.linalg import eigh
from scipy.sparse import coo_matrix, csr_matrix, diags
from scipy.sparse.linalg import eigsh, splu
from scipy.spatial import cKDTree

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "results_gluing"


def rot(a, b, conj=False):
    """The isometry (z1, z2) -> (e^{ia} z1, e^{ib} z2), after complex conjugation if conj."""
    R = np.zeros((4, 4))
    for i, t in ((0, a), (2, b)):
        c, s = np.cos(t), np.sin(t)
        R[i:i + 2, i:i + 2] = [[c, s], [s, -c]] if conj else [[c, -s], [s, c]]
    return R


# ------------------------------------------------------------------------------------ the surfaces
class Quad:
    """The quad between the arcs x = 0 and x = delta of the torus theta_1 = theta_2.

    kind = +1: both free sides turn towards the same neighbouring torus; -1: towards opposite ones."""

    def __init__(self, k, l, kind, nx=16):
        self.k, self.l, self.kind = k, l, kind
        self.N = 4 * k * l
        self.d = d = 2 * np.pi / self.N
        self.gC, self.gD = rot(d, d + np.pi / k, True), rot(d - kind * np.pi / k, d, True)
        nx += nx % 2
        ny = 2 * int(np.ceil(nx * np.pi / 2 / d / 2))
        self.shape = (ny + 1, nx + 1)
        # rows are graded towards the two circles, where the necks sit
        t = np.linspace(-1, 1, ny + 1)
        y = np.pi / 4 * (1 + np.sin(np.pi / 2 * t) * 0.35 + 0.65 * t)
        Y, X = np.meshgrid(y, np.linspace(0, d, nx + 1), indexing="ij")
        self.X = np.stack([np.cos(Y) * np.cos(X), np.cos(Y) * np.sin(X),
                           np.sin(Y) * np.cos(X), np.sin(Y) * np.sin(X)], -1).reshape(-1, 4)
        self.connect()

    def connect(self):
        ny, nx = self.shape[0] - 1, self.shape[1] - 1
        i, j = (a.ravel() for a in np.meshgrid(np.arange(ny), np.arange(nx), indexing="ij"))
        p, q = i * (nx + 1) + j, (i + 1) * (nx + 1) + j
        f = (i < ny // 2) ^ (j < nx // 2)
        self.T = np.vstack([np.c_[p, q, q + 1][f], np.c_[p, q + 1, p + 1][f],
                            np.c_[p, q, p + 1][~f], np.c_[q, q + 1, p + 1][~f]])
        n = np.arange((ny + 1) * (nx + 1)).reshape(self.shape)
        self.fixed = np.r_[n[:, 0], n[:, -1]]
        self.half = [(n[0, 1:nx // 2], n[0, :nx // 2:-1][1:], n[0, nx // 2], self.gC),
                     (n[-1, 1:nx // 2], n[-1, :nx // 2:-1][1:], n[-1, nx // 2], self.gD)]
        self.reduction()

    def reduction(self):
        """X = P q + c for the free parameters q: vectors in R^4 with the side conditions built in."""
        n = len(self.X)
        kind = np.zeros(n, int)
        kind[self.fixed] = 1
        rows, cols, vals, nq = [], [], [], 0

        def put(v, B, start):
            r, c = np.nonzero(np.abs(B) > 1e-14)
            rows.extend(4 * v + r), cols.extend(start + c), vals.extend(B[r, c])
        for a, b, mid, g in self.half:
            kind[np.r_[a, b, mid]] = 2
            for u, v in zip(a, b):
                put(u, np.eye(4), nq), put(v, g, nq)
                nq += 4
            w, V = np.linalg.eigh(g)
            put(mid, V[:, w > 0.5], nq)
            nq += 2
        free = np.flatnonzero(kind == 0)
        rows.extend((4 * free[:, None] + np.arange(4)).ravel())
        cols.extend(nq + np.arange(4 * len(free)))
        vals.extend(np.ones(4 * len(free)))
        nq += 4 * len(free)
        self.P = csr_matrix((vals, (rows, cols)), (4 * n, nq))
        self.c = np.zeros((n, 4))
        self.c[self.fixed] = self.X[self.fixed]

    def sides(self, V):
        """Symmetrise a vector field that is only assembled from this quad."""
        W = V.copy()
        for a, b, mid, g in self.half:
            W[a], W[b] = V[a] + V[b] @ g.T, V[b] + V[a] @ g.T
            W[mid] = V[mid] + V[mid] @ g.T
        return W

    def normals(self):
        x = self.X[self.T]
        a, b, c = x[:, 0], x[:, 1] - x[:, 0], x[:, 2] - x[:, 0]
        n = np.stack([(-1) ** i * np.linalg.det(np.stack([np.delete(v, i, 1) for v in (a, b, c)], 1))
                      for i in range(4)], 1)
        V = np.zeros_like(self.X)
        np.add.at(V, self.T.ravel(), np.repeat(n, 3, 0))
        V = self.sides(V)
        V -= (V * self.X).sum(1, keepdims=True) * self.X
        return V / np.maximum(np.linalg.norm(V, axis=1, keepdims=True), 1e-300)

    def flow(self, steps, uniform=False):
        """Harmonic-map steps: a conformal map of least energy is a minimal surface."""
        for _ in range(steps):
            X = self.X
            K = fem(*((self.flat(), self.T) if uniform else (X, self.T)))[0]
            M = fem(X, self.T)[1]
            K4, P = kron4(K), self.P
            rhs = P.T @ (2 * (kron4(M) @ X.ravel()) - K4 @ self.c.ravel())
            Y = (P @ splu((P.T @ K4 @ P).tocsc()).solve(rhs)).reshape(-1, 4) + self.c
            self.X = Y / np.linalg.norm(Y, axis=1, keepdims=True)
        return self

    def flat(self):
        ny, nx = self.shape[0] - 1, self.shape[1] - 1
        Y, X = np.meshgrid(np.linspace(0, np.pi / 2, ny + 1), np.linspace(0, self.d, nx + 1), indexing="ij")
        return np.c_[Y.ravel(), X.ravel()]

    def newton(self, tol=1e-11, itmax=30):
        """Zero of the area gradient under normal variations, with the exact Hessian."""
        n = len(self.X)
        rep = np.arange(n)
        for a, b, _, _ in self.half:
            rep[b] = a
        free = np.setdiff1d(np.unique(rep), self.fixed)
        lut = -np.ones(n, int)
        lut[free] = np.arange(len(free))
        ok = lut[rep] >= 0
        B = csr_matrix((np.ones(ok.sum()), (np.flatnonzero(ok), lut[rep][ok])), (n, len(free)))
        self.hist = []
        for _ in range(itmax):
            N = self.normals()
            g, H = area_derivatives(self.X, self.T, N)
            r = B.T @ g
            m = B.T @ np.asarray(fem(self.X, self.T)[1].sum(1)).ravel()
            self.hist.append(np.abs(r / m).max() / 2)
            if self.hist[-1] < tol or (len(self.hist) > 4 and self.hist[-1] > self.hist[-2] / 2
                                       and self.hist[-1] < 1e-7):
                break
            u = B @ splu((B.T @ H @ B).tocsc()).solve(-r)
            u *= min(1, 0.1 * self.d / np.abs(u).max())
            X = self.X + u[:, None] * N
            self.X = X / np.linalg.norm(X, axis=1, keepdims=True)
        return self

    def group(self):
        """Orbit of the quad: one isometry for each of the 2kN quads."""
        gens = [rot(0, 0, True), rot(2 * self.d, 2 * self.d, True), self.gC, self.gD]
        p = self.X[self.shape[1] * (self.shape[0] // 3) + self.shape[1] // 3]
        key = lambda g: tuple(np.round(g @ p, 6) + 0.0)
        G, seen, todo = [np.eye(4)], {key(np.eye(4))}, [np.eye(4)]
        while todo:
            g = todo.pop()
            for s in gens:
                h = g @ s
                if key(h) not in seen:
                    seen.add(key(h)), G.append(h), todo.append(h)
            if len(G) > 4 * self.k * self.N:
                raise ValueError("orbit does not close up")
        return np.array(G)

    def closed(self):
        """The whole surface: vertices, triangles, and for each quad vertex its index."""
        G = self.group()
        Y = np.einsum("gij,vj->gvi", G, self.X).reshape(-1, 4)
        idx = weld(Y)
        n = idx.max() + 1
        X = np.zeros((n, 4))
        X[idx] = Y
        T = (self.T[None] + len(self.X) * np.arange(len(G))[:, None, None]).reshape(-1, 3)
        return X, idx[T], idx.reshape(len(G), -1), G


def weld(Y, eps=1e-6):
    pairs = cKDTree(Y).query_pairs(eps, output_type="ndarray")
    from scipy.sparse.csgraph import connected_components
    A = coo_matrix((np.ones(len(pairs)), pairs.T), (len(Y), len(Y)))
    return connected_components(A, directed=False)[1]


def kron4(A):
    A = A.tocoo()
    r = (4 * A.row[:, None] + np.arange(4)).ravel()
    c = (4 * A.col[:, None] + np.arange(4)).ravel()
    return csr_matrix((np.repeat(A.data, 4), (r, c)), (4 * A.shape[0], 4 * A.shape[1]))


def fem(X, T):
    """P1 stiffness and mass matrix, triangle areas."""
    e = X[T[:, [2, 0, 1]]] - X[T[:, [1, 2, 0]]]
    G = np.einsum("tid,tjd->tij", e, e)
    A = 0.5 * np.sqrt(np.maximum(G[:, 0, 0] * G[:, 1, 1] - G[:, 0, 1] ** 2, 1e-300))
    r, c = np.repeat(T, 3, 1).ravel(), np.tile(T, (1, 3)).ravel()
    K = csr_matrix(((G / (4 * A)[:, None, None]).ravel(), (r, c)), (len(X),) * 2)
    M = csr_matrix(((A[:, None, None] * (np.ones((3, 3)) + np.eye(3)) / 12).ravel(), (r, c)), (len(X),) * 2)
    return K, M, A


def area_derivatives(X, T, N):
    """Gradient and Hessian of the area under X_i -> (X_i + u_i N_i)/|X_i + u_i N_i|."""
    x, nn = X[T], N[T]
    e = [x[:, 1] - x[:, 0], x[:, 2] - x[:, 0]]
    Z = np.zeros_like(x[:, 0])
    d = [[-nn[:, 0], nn[:, 1], Z], [-nn[:, 0], Z, nn[:, 2]]]
    dd = [[x[:, 0], -x[:, 1], Z], [x[:, 0], Z, -x[:, 2]]]

    def dot(p, q):
        return (p * q).sum(1)
    G = {(i, j): dot(e[i], e[j]) for i in range(2) for j in range(2)}
    D = G[0, 0] * G[1, 1] - G[0, 1] ** 2
    G1 = {(i, j, a): dot(d[i][a], e[j]) + dot(e[i], d[j][a])
          for i, j in ((0, 0), (1, 1), (0, 1)) for a in range(3)}

    def G2(i, j, a, b):
        r = dot(d[i][a], d[j][b]) + dot(d[i][b], d[j][a])
        return r + dot(dd[i][a], e[j]) + dot(e[i], dd[j][a]) if a == b else r
    D1 = [G1[0, 0, a] * G[1, 1] + G[0, 0] * G1[1, 1, a] - 2 * G[0, 1] * G1[0, 1, a] for a in range(3)]
    grad = np.bincount(T.T.ravel(), np.concatenate([w / (4 * np.sqrt(D)) for w in D1]), len(X))
    I, J, V = [], [], []
    for a in range(3):
        for b in range(3):
            D2 = (G2(0, 0, a, b) * G[1, 1] + G1[0, 0, a] * G1[1, 1, b] + G1[0, 0, b] * G1[1, 1, a]
                  + G[0, 0] * G2(1, 1, a, b) - 2 * G1[0, 1, a] * G1[0, 1, b] - 2 * G[0, 1] * G2(0, 1, a, b))
            I.append(T[:, a]), J.append(T[:, b])
            V.append(D2 / (4 * np.sqrt(D)) - D1[a] * D1[b] / (8 * D ** 1.5))
    return grad, coo_matrix((np.concatenate(V), (np.concatenate(I), np.concatenate(J))), (len(X),) * 2).tocsr()


def build(k, l, kind, nx=16):
    q = Quad(k, l, kind, nx)
    return q.flow(10, uniform=True).flow(25).newton()


# -------------------------------------------------------------------------- spectra of the surfaces
def genus(X, T):
    E = len(np.unique(np.sort(np.vstack([T[:, [0, 1]], T[:, [1, 2]], T[:, [2, 0]]]), 1), axis=0))
    return 1 - (len(X) - E + len(T)) / 2


def oriented(T):
    """Flip triangles so that neighbours agree; raises if the surface is not orientable."""
    m = len(T)
    e = np.vstack([T[:, [0, 1]], T[:, [1, 2]], T[:, [2, 0]]])
    key, sgn = np.sort(e, 1), np.where(e[:, 0] < e[:, 1], 1, -1)
    o = np.lexsort(key.T)
    if not (key[o][::2] == key[o][1::2]).all():
        raise ValueError("not a closed surface")
    a, b, same = o[::2] % m, o[1::2] % m, sgn[o][::2] == sgn[o][1::2]
    from scipy.sparse.csgraph import breadth_first_order
    A = coo_matrix((np.where(same, 2, 1), (a, b)), (m, m)).tocsr()
    A = A.maximum(A.T)
    order, pred = breadth_first_order(A, 0, directed=False)
    s = np.ones(m, int)
    w = np.asarray(A[pred[order[1:]], order[1:]]).ravel()
    for t, p, x in zip(order[1:], pred[order[1:]], w):
        s[t] = s[p] * (-1 if x == 2 else 1)
    if not (s[a] * s[b] == np.where(same, -1, 1)).all():
        raise ValueError("not orientable")
    T = T.copy()
    T[s < 0] = T[s < 0][:, [0, 2, 1]]
    return T


def normals(X, T):
    x = X[T]
    a, b, c = x[:, 0], x[:, 1] - x[:, 0], x[:, 2] - x[:, 0]
    n = np.stack([(-1) ** i * np.linalg.det(np.stack([np.delete(v, i, 1) for v in (a, b, c)], 1))
                  for i in range(4)], 1)
    V = np.zeros_like(X)
    np.add.at(V, T.ravel(), np.repeat(n, 3, 0))
    V -= (V * X).sum(1, keepdims=True) * X
    return V / np.linalg.norm(V, axis=1, keepdims=True)


def clearance(X, T, N):
    """Smallest distance between points of different sheets, in units of the local edge length.
    Two vertices are on different sheets if they are close but their difference is along the normal."""
    A = fem(X, T)[2]
    size = np.sqrt(np.bincount(T.ravel(), np.repeat(A, 3)) / np.bincount(T.ravel()) * 4 / 3 ** 0.5)
    d, nb = cKDTree(X).query(X, 80)
    D = X[nb] - X[:, None]
    steep = np.abs(np.einsum("ijk,ik->ij", D, N)) > 0.7 * np.maximum(d, 1e-12)
    d = np.where(steep & (d > 0), d / size[:, None], np.inf)
    return float(min(d.min(), 1e3))


def surface(arg):
    k, l, kind, sizes, index = arg
    runs = []
    for nx in sizes:
        q = build(k, l, kind, nx)
        X, T, _, G = q.closed()
        T = oriented(T)
        K, M, A = fem(X, T)
        v = np.random.default_rng(0).normal(size=len(X))
        lam = np.sort(eigsh(K.tocsc(), 12, M.tocsc(), sigma=-0.1, v0=v, return_eigenvectors=False))
        N = normals(X, T)
        run = dict(nx=nx, vertices=len(X), lam=lam.tolist(), area=A.sum(), genus=genus(X, T),
                   residual=q.hist[-1], clearance=clearance(X, T, N))
        runs.append(run)
        if not index:
            continue
        H = area_derivatives(X, T, N)[1]
        L = diags(np.bincount(T.ravel(), np.repeat(A / 3, 3)))
        # the lowest eigenvalues of -Lap - |A|^2 - 2, all of them up to a bit above 0
        lo = eigsh(H.tocsc(), 1, L.tocsc(), sigma=-60, v0=v, return_eigenvectors=False)[0]
        run["jacobi"] = np.sort(eigsh(H.tocsc(), index, L.tocsc(), sigma=lo - 0.3, v0=v,
                                      return_eigenvectors=False)).tolist()
    a, b = runs[0], runs[-1]
    r = (b["nx"] / a["nx"]) ** 2
    ex = lambda n: ((r * np.array(b[n]) - np.array(a[n])) / (r - 1)).tolist()
    out = dict(k=k, l=l, kind=kind, genus=int(b["genus"]), expected=1 + 4 * k * (k - 1) * l, lam=ex("lam"),
               area=ex("area"), runs=runs)
    if index:
        # eigenvalues within 0.15 of zero count as nullity; the six rotations always lie there
        jac = np.array(ex("jacobi"))
        out.update(jacobi=jac.tolist(), index=int((jac < -0.15).sum()), null=int((np.abs(jac) <= 0.15).sum()),
                   index_complete=bool(jac[-1] > 0.15))
    print(k, l, kind, "genus", out["genus"], "lam", np.round(out["lam"][1:7], 4), "area/2pi^2",
          round(out["area"] / 2 / np.pi ** 2, 4), "clear", round(b["clearance"], 2),
          [out.get(n) for n in ("index", "null", "index_complete")],
          np.round(jac[max(out["index"] - 3, 0):out["index"] + 9], 3) if index else "", flush=True)
    return out


# ------------------------------------------------------------------------------ limits of many necks
def network(edges, nodes, j, n=40, nev=6):
    """Spectrum on a union of rotation invariant sheets, in the sector e^{ijx}.  An edge is
    (node, phase, node, phase, length, w, multiplicity): -(w u')' + j^2 u / w = lam w u, u = phase * value there;
    continuity and Kirchhoff's law (= equality of forces) at the nodes.  Quadratic elements."""
    size = nodes + len(edges) * (2 * n - 1)
    K, M = np.zeros((size, size), complex), np.zeros((size, size), complex)
    g, gw = np.polynomial.legendre.leggauss(4)
    B = np.array([g * (g - 1) / 2, 1 - g * g, g * (g + 1) / 2])
    dB = np.array([g - 0.5, -2 * g, g + 0.5])
    at = nodes
    for a, pa, b, pb, L, w, *mult in edges:
        idx = np.r_[a, at + np.arange(2 * n - 1), b]
        ph = np.ones(2 * n + 1, complex)
        ph[0], ph[-1] = pa, pb
        at += 2 * n - 1
        h = L / n
        for e in range(n):
            W, c = w((e + (1 + g) / 2) * h), mult[0] if mult else 1
            Ke = (dB * W * gw) @ dB.T * 2 / h + (B * j * j / W * gw) @ B.T * h / 2
            Me = (B * W * gw) @ B.T * h / 2
            i, f = idx[2 * e:2 * e + 3], ph[2 * e:2 * e + 3]
            K[np.ix_(i, i)] += c * Ke * np.outer(f.conj(), f)
            M[np.ix_(i, i)] += c * Me * np.outer(f.conj(), f)
    return eigh(K, M, eigvals_only=True)[:nev]


def one(s):
    return np.ones_like(s)


def pencil(phi, j, weights=None):
    """Half-tori {theta_2 - theta_1 = phi_a} glued along C and C'."""
    w = np.ones(len(phi)) if weights is None else weights
    return network([(0, 1, 1, np.exp(1j * j * f), np.pi / 2, one, c)
                    for f, c in zip(phi, w)], 2, j, 24)


def pencil_exact(phi, weights=None):
    """Theorem: lambda_1 = 1 + ((2/pi) arccos |S|)^2 with S = mean of e^{i phi}."""
    return 1 + (2 / np.pi * np.arccos(min(1, abs(np.average(np.exp(1j * np.asarray(phi)), weights=weights))))) ** 2


def torus_and_tori(k, j):
    """{|z1| = |z2|} together with W_k; they meet at right angles."""
    E = []
    for a in range(2 * k):
        f, b = np.pi * a / k, (a + 1) % (2 * k)
        E += [(0, 1, 2 + a, np.exp(1j * j * f / 2), np.pi / 4, one),
              (2 + a, np.exp(1j * j * f / 2), 1, np.exp(1j * j * f), np.pi / 4, one),
              (2 + a, 1, 2 + b, (-1) ** j if b == 0 else 1, np.pi / 2 / k, one)]
    return network(E, 2 + 2 * k, j, 12)


def torus_and_spheres(n, j):
    """{|z1| = |z2|} together with n great spheres through C at equal angles."""
    E = []
    for a in range(2 * n):
        E += [(0, 1, 1 + a, 1, np.pi / 4, np.cos),
              (1 + a, 1, 1 + 2 * n + a, 1, np.pi / 4, lambda s: np.cos(s + np.pi / 4)),
              (1 + a, 1, 1 + (a + 1) % (2 * n), 1, np.pi / n / 2 ** 0.5, lambda s: 0 * s + 2 ** -0.5)]
    return network(E, 1 + 4 * n, j, 12)


def low(f, js=5):
    """Eigenvalues of all sectors |j| < js, with multiplicity."""
    lam = [(x, j) for j in range(js) for x in f(j) for _ in range(1 + (j > 0))]
    return sorted((float(x), j) for x, j in lam)[:9]


# ------------------------------------------------------------------------------------ doubling necks
def green_regular(a, b, lam, n=400):
    """lim G + log(r)/2pi at the pole, G = Green's function of -Lap - lam on the torus R^2/(aZ x bZ)."""
    k = 2 * np.pi * np.arange(1, n) / a
    q = np.sqrt(k * k - lam + 0j)
    w = np.sqrt(lam)
    return (-np.cos(w * b / 2) / (2 * a * w * np.sin(w * b / 2)) + np.log(a / 2 / np.pi) / 2 / np.pi
            + ((1 + np.exp(-q * b)) / (q * (1 - np.exp(-q * b))) - 1 / k).real.sum() / a)


def waist(m, lam):
    """Neck waist for which the sheet exchange mode of an m x m doubled Clifford torus has eigenvalue lam
    (point necks).  The height solves the same equation with lam = |A|^2 + 2 = 4: that is force balance."""
    L = 2 ** 0.5 * np.pi / m
    return 2 * np.exp(2 * np.pi * green_regular(L, L, lam))


def main():
    OUT.mkdir(exist_ok=True)
    rng = np.random.default_rng(5)
    res = dict(pencils=[], unions=[], necks=[])
    for i in range(60):
        n = int(rng.integers(2, 8))
        f, w = rng.uniform(0, 2 * np.pi, n), rng.uniform(0.3, 2, n)
        num = low(lambda j: pencil(f, j, w))[1][0]
        res["pencils"].append(dict(phi=f.tolist(), w=w.tolist(), numeric=num, exact=pencil_exact(f, w),
                                   force=float(abs(np.average(np.exp(1j * f), weights=w)))))
    print("pencils: largest error", max(abs(r["numeric"] - r["exact"]) for r in res["pencils"]))
    for name, f, ks in (("k Clifford tori", lambda k: lambda j: pencil(np.pi * np.arange(2 * k) / k, j), range(1, 7)),
                        ("Clifford torus + k Clifford tori", lambda k: lambda j: torus_and_tori(k, j), range(1, 6)),
                        ("Clifford torus + k great spheres", lambda k: lambda j: torus_and_spheres(k, j), range(1, 7))):
        for k in ks:
            lam = low(f(k))
            res["unions"].append(dict(name=name, k=k, lam=lam))
            print(name, k, [f"{x:.4f}({j})" for x, j in lam])
    for m in range(4, 21):
        t4, t2 = waist(m, 4.0), waist(m, 2.0)
        res["necks"].append(dict(m=m, balanced=t4, critical=t2))
        print(m, f"balanced {t4:.3e} critical {t2:.3e}  m^2/log(1/(m tau)) = {m * m / np.log(1 / m / t4):.3f}",
              f"tau log(1/tau) m^2 = {t4 * np.log(1 / t4) * m * m:.2e}")
    jobs = [(k, l, e, z, n) for k, l, z, n in ((5, 1, (6, 9), 0), (4, 1, (6, 10), 0), (3, 2, (6, 10), 0),
                                               (2, 4, (6, 8), 0), (2, 3, (6, 10), 0), (3, 1, (8, 12), 90),
                                               (2, 2, (8, 12), 70), (2, 1, (12, 20), 50)) for e in (1, -1)]
    with mp.Pool(4) as pool:
        res["surfaces"] = sorted(pool.imap_unordered(surface, jobs), key=lambda r: (r["k"], r["l"], -r["kind"]))
    (OUT / "gluing.json").write_text(json.dumps(res, indent=1, default=float) + "\n")


if __name__ == "__main__":
    main()
