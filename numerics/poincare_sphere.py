"""Minimal surfaces in spherical space forms by Riemannian optimization.

Main case: the Poincare homology sphere S^3/2I. A finite reflection group W on R^4 with chamber
`C` (a spherical tetrahedron with walls 0..3) and a splitting {i,j} | {k,l} of the walls give a
one-patch problem: a quadrilateral that separates the edges e_ij and e_kl of `C` and meets all four
walls orthogonally. Reflecting it gives a closed embedded minimal surface in S^3, which descends to
S^3/G for every subgroup G of W that acts freely.

    python3 numerics/poincare_sphere.py        # writes results_poincare/poincare.json
"""
import json
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
from pathlib import Path

import numpy as np
import scipy.sparse as sp
import scipy.sparse.csgraph  # noqa: F401
import scipy.sparse.linalg as sla

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "results_poincare"
# Coxeter matrices: orders m_ij of the products of wall reflections
DIAGRAMS = {
    "A4": {(0, 1): 3, (1, 2): 3, (2, 3): 3}, "B4": {(0, 1): 4, (1, 2): 3, (2, 3): 3},
    "D4": {(0, 1): 3, (0, 2): 3, (0, 3): 3}, "F4": {(0, 1): 3, (1, 2): 4, (2, 3): 3},
    "H4": {(0, 1): 5, (1, 2): 3, (2, 3): 3}}
ORDER = {"A4": 120, "B4": 384, "D4": 192, "F4": 1152, "H4": 14400}
SPLITS = [((0, 1), (2, 3)), ((0, 3), (1, 2)), ((0, 2), (1, 3))]


def unit(x):
    return x / np.linalg.norm(x, axis=-1, keepdims=True)


def m_of(name, i, j):
    return DIAGRAMS[name].get((min(i, j), max(i, j)), 2)


@lru_cache(None)
def walls(name):
    """Unit inner wall normals (rows) and unit vertices v_i of the chamber (opposite to wall i)."""
    G = np.array([[1.0 if i == j else -np.cos(np.pi / m_of(name, i, j)) for j in range(4)]
                  for i in range(4)])
    N = np.linalg.cholesky(G)
    return N, unit(np.linalg.inv(N).T)


def euler(name, split):
    """Euler characteristic of the closed surface: one corner of angle pi/m on each mixed edge."""
    (i, j), (k, l) = split
    s = sum(1 / (2 * m_of(name, a, b)) for a in (i, j) for b in (k, l))
    return round(ORDER[name] * (s - 1))


# ---------------------------------------------------------------- one patch

def grid_triangles(n):
    a = np.arange((n + 1) ** 2).reshape(n + 1, n + 1)
    p, q, r, s = a[:-1, :-1].ravel(), a[1:, :-1].ravel(), a[1:, 1:].ravel(), a[:-1, 1:].ravel()
    odd = (np.add.outer(np.arange(n), np.arange(n)) % 2 == 1).ravel()
    t = np.concatenate([np.stack([p, q, r], 1)[~odd], np.stack([p, r, s], 1)[~odd],
                        np.stack([p, q, s], 1)[odd], np.stack([q, r, s], 1)[odd]])
    return t


class Patch:
    """x(s,t) = cos(a) p(s) + sin(a) q(t): p runs along the edge e_ij, q along e_kl.

    The angle a(s,t) is the only unknown, so every vertex moves on a great arc and boundary
    vertices stay in their walls: s=0 -> wall k, s=1 -> l, t=0 -> i, t=1 -> j.
    """

    def __init__(self, name, split, n):
        self.name, self.split, self.n = name, split, n
        self.N, V = walls(name)
        (i, j), (k, l) = split
        s = np.linspace(0, 1, n + 1)
        # the edge where walls i, j meet joins the vertices v_k and v_l
        self.p = np.repeat(self.arc(V[l], V[k], s), n + 1, 0)
        self.q = np.tile(self.arc(V[j], V[i], s), (n + 1, 1))
        self.tri = grid_triangles(n)
        idx = np.arange((n + 1) ** 2).reshape(n + 1, n + 1)
        self.side = {k: idx[0], l: idx[-1], i: idx[:, 0], j: idx[:, -1]}

    @staticmethod
    def arc(a, b, s):
        th = np.arccos(np.clip(a @ b, -1, 1))
        return (np.sin((1 - s) * th)[:, None] * a + np.sin(s * th)[:, None] * b) / np.sin(th)

    def frame(self, a):
        """x and its first two derivatives in a (p and q need not be orthogonal)."""
        c, s = np.cos(a)[:, None], np.sin(a)[:, None]
        y, y1 = c * self.p + s * self.q, -s * self.p + c * self.q
        r2 = (y * y).sum(1, keepdims=True)
        r = np.sqrt(r2)
        d = (y * y1).sum(1, keepdims=True)
        e = (y1 * y1).sum(1, keepdims=True) - r2          # derivative of d
        x = y / r
        x1 = y1 / r - y * d / r**3
        x2 = -y / r - 2 * y1 * d / r**3 - y * e / r**3 + 3 * y * d * d / r**5
        return x, x1, x2

    def area(self, a, order=0):
        """Area of the inscribed triangles, with gradient and exact sparse Hessian in a."""
        x, x1, x2 = self.frame(a)
        T = self.tri
        X = x[T]
        # E[c] is the edge opposite to corner c; A = |E1 ^ E2| / 2
        E = np.stack([X[:, 2] - X[:, 1], X[:, 0] - X[:, 2], X[:, 1] - X[:, 0]], 1)
        g = np.einsum("tai,tbi->tab", E, E)
        A = 0.5 * np.sqrt(np.maximum(g[:, 1, 1] * g[:, 2, 2] - g[:, 1, 2] ** 2, 1e-300))
        if order == 0:
            return A.sum()
        # dA/dx_c = -(cot weights) = sum_b g[c, b] x_b / (4 A)
        K = g / (4 * A[:, None, None])
        dA = np.einsum("tcb,tbi->tci", K, X)
        D1, D2 = x1[T], x2[T]
        gl = np.einsum("tci,tci->tc", dA, D1)
        grad = np.bincount(T.ravel(), gl.ravel(), len(a))
        if order == 1:
            return A.sum(), grad
        # A^2 = (g11 g22 - g12^2)/4, so A_uv = ((A^2)_uv / 2 - A_u A_v) / A
        M = np.zeros((len(T), 3, 3))
        sg = np.array([[0, -1, 1], [1, 0, -1], [-1, 1, 0]], float)  # E[a] = sum_c sg[a, c] x_c
        dg = np.zeros((len(T), 3, 3, 3))
        for c in range(3):
            v = np.einsum("a,ti->tai", sg[:, c], D1[:, c])
            w = np.einsum("tai,tbi->tab", v, E)
            dg[:, c] = w + w.transpose(0, 2, 1)
        for c in range(3):
            for b in range(3):
                dd = np.einsum("ti,ti->t", D1[:, c], D1[:, b])
                h = (np.outer(sg[:, c], sg[:, b]) + np.outer(sg[:, b], sg[:, c]))[None] \
                    * dd[:, None, None]
                if b == c:
                    w = np.einsum("a,ti,tbi->tab", sg[:, c], D2[:, c], E)
                    h = h + w + w.transpose(0, 2, 1)
                P, Q = dg[:, c], dg[:, b]
                q2 = (h[:, 1, 1] * g[:, 2, 2] + g[:, 1, 1] * h[:, 2, 2] + P[:, 1, 1] * Q[:, 2, 2]
                      + Q[:, 1, 1] * P[:, 2, 2] - 2 * h[:, 1, 2] * g[:, 1, 2]
                      - 2 * P[:, 1, 2] * Q[:, 1, 2]) / 4
                M[:, c, b] = (q2 / 2 - gl[:, c] * gl[:, b]) / A
        i, j = np.repeat(T, 3, 1).ravel(), np.tile(T, (1, 3)).ravel()
        return A.sum(), grad, sp.csc_matrix((M.ravel(), (i, j)), shape=(len(a),) * 2)

    def newton(self, a, tol=1e-13, steps=60):
        """Riemannian Newton method for a critical point of the area (saddles included)."""
        hist = []
        for _ in range(steps):
            _, g, H = self.area(a, 2)
            hist.append(float(np.linalg.norm(g)))
            if hist[-1] < tol:
                break
            d = -sla.spsolve(H, g)
            a = a + d * min(1.0, 0.15 / np.abs(d).max())
        return a, hist

    def fem(self, x):
        """Cotangent stiffness and consistent mass matrices."""
        T, X = self.tri, x[self.tri]
        E = np.stack([X[:, 2] - X[:, 1], X[:, 0] - X[:, 2], X[:, 1] - X[:, 0]], 1)
        g = np.einsum("tai,tbi->tab", E, E)
        A = 0.5 * np.sqrt(g[:, 1, 1] * g[:, 2, 2] - g[:, 1, 2] ** 2)
        K = g / (4 * A[:, None, None])
        M = A[:, None, None] * (np.ones((3, 3)) + np.eye(3)) / 12
        i, j = np.repeat(T, 3, 1).ravel(), np.tile(T, (1, 3)).ravel()
        s = (len(x),) * 2
        return (sp.csr_matrix((K.ravel(), (i, j)), shape=s),
                sp.csr_matrix((M.ravel(), (i, j)), shape=s))


def interface(P, c):
    """Start surface: the points with dist(x, line e_ij) = c dist(x, line e_kl) (in sines)."""
    def dist(x, pair):
        n = P.N[list(pair)]
        y = x @ n.T
        return np.einsum("ti,ij,tj->t", y, np.linalg.inv(n @ n.T), y)
    lo, hi = np.zeros(len(P.p)), np.full(len(P.p), np.pi / 2)
    for _ in range(50):
        m = (lo + hi) / 2
        x = P.frame(m)[0]
        s = dist(x, P.split[0]) < c * c * dist(x, P.split[1])
        lo, hi = np.where(s, m, lo), np.where(s, hi, m)
    return (lo + hi) / 2


def relax(P, a, level, steps=50, tol=1e-12):
    """Damped Newton at fixed mean height. Returns (a, dA/dlevel), or None if it fails."""
    c = np.full(len(a), 1 / len(a))
    a = a + level - a.mean()
    for it in range(steps):
        _, g, H = P.area(a, 2)
        damp = 0.05 * max(0, 1 - it / 25) * np.abs(H.diagonal())
        lu = sla.splu((H + sp.diags(damp)).tocsc())
        y, z = lu.solve(g), lu.solve(c)
        mu = (c @ y) / (c @ z)
        if np.linalg.norm(g - mu * c) < tol:
            return (a, float(mu)) if 0 < a.min() and a.max() < np.pi / 2 else None
        d = mu * z - y
        a = a + d * min(1.0, 0.1 / np.abs(d).max())
    return None


def stable(P, a):
    """The area is a strict minimum at fixed height: at most one negative direction, and none
    in the hyperplane of mean zero."""
    H = P.area(a, 2)[2].toarray()
    Q = np.linalg.qr(np.c_[np.ones(len(a)), np.eye(len(a))[:, 1:]])[0][:, 1:]
    return bool(np.linalg.eigvalsh(Q.T @ H @ Q)[0] > 0)


def saddles(P):
    """Newton limits from all start surfaces that relax to a stable patch at their height."""
    out = []
    for c in np.geomspace(0.5, 2, 33):
        a = interface(P, c)
        r = relax(P, a, a.mean())
        if r and stable(P, r[0]):
            b, h = P.newton(r[0])
            if h[-1] < 1e-12 and 0 < b.min() and b.max() < np.pi / 2:
                out.append((b, h))
    return out


def sweep(P, a0, step=0.03, smallest=0.002):
    """Least area as a function of the height, continued both ways from the saddle a0."""
    out = {float(a0.mean()): (float(P.area(a0)), 0.0)}
    for sign in (1, -1):
        a, lv, h = a0, a0.mean(), step
        while h > smallest:
            r = relax(P, a, lv + sign * h)
            if r is None or not stable(P, r[0]):
                h /= 2
                continue
            a, lv = r[0], lv + sign * h
            out[float(lv)] = (float(P.area(a)), r[1])
    return [(lv, *out[lv]) for lv in sorted(out)]


def prolong(a, n):
    A = a.reshape(n + 1, n + 1)
    B = np.zeros((2 * n + 1,) * 2)
    B[::2, ::2] = A
    B[1::2, ::2] = (A[1:] + A[:-1]) / 2
    B[:, 1::2] = (B[:, 2::2] + B[:, :-1:2]) / 2
    return B.ravel()


def refine(name, split, a, n, levels):
    """Newton on successively halved grids, started from the solution a on the n x n grid."""
    P = Patch(name, split, n)
    seq = [(P, a)]
    for _ in range(levels):
        a = prolong(a, P.n)
        P = Patch(name, split, 2 * P.n)
        a, _ = P.newton(a)
        seq.append((P, a))
    return seq


def takahashi_residual(P, a):
    """Relative dual norm of -Delta x - 2 x over test functions that vanish on the patch boundary.

    By Takahashi's theorem the patch is minimal iff this is 0, so it checks the solution
    independently of the area functional."""
    x = P.frame(a)[0]
    K, M = P.fem(x)
    inner = np.zeros((P.n + 1,) * 2, bool)
    inner[1:-1, 1:-1] = True
    i = np.flatnonzero(inner.ravel())
    r, s = (K @ x - 2 * M @ x)[i], (2 * M @ x)[i]
    lu = sla.splu(K[i][:, i].tocsc())
    return float(np.sqrt((r * lu.solve(r)).sum() / (s * lu.solve(s)).sum()))


# ---------------------------------------------------------------- groups

def reflections(name):
    return [np.eye(4) - 2 * np.outer(n, n) for n in walls(name)[0]]


def key(x):
    return tuple(np.round(np.asarray(x).ravel() * 1e4).astype(int) + 0)


@lru_cache(None)
def group(name):
    """All matrices of W, by breadth-first search, and the table of right multiplications w r_i."""
    R = reflections(name)
    pt = unit(np.array([1.0, 1.37, 1.73, 2.11]) @ walls(name)[1])
    els, idx, todo = [np.eye(4)], {key(pt): 0}, 0
    right = []
    while todo < len(els):
        row = []
        for r in R:
            w = els[todo] @ r
            k = key(w @ pt)
            if k not in idx:
                idx[k] = len(els)
                els.append(w)
            row.append(idx[k])
        right.append(row)
        todo += 1
    return np.array(els), np.array(right), idx, pt


def qmul(p, q):
    a, b, c, d = np.moveaxis(np.asarray(p), -1, 0)
    e, f, g, h = np.moveaxis(np.asarray(q), -1, 0)
    return np.stack([a * e - b * f - c * g - d * h, a * f + b * e + c * h - d * g,
                     a * g - b * h + c * e + d * f, a * h + b * g - c * f + d * e], -1)


def left(q):
    """Matrix of x -> q x."""
    return np.stack([qmul(q, e) for e in np.eye(4)], 1)


def free_subgroup(name, order):
    """Index list of a subgroup of W of that order acting freely on S^3 (left translations)."""
    W, _, idx, pt = group(name)
    # w is an isoclinic (Clifford) translation iff w + w^T is a multiple of the identity
    S = W + W.transpose(0, 2, 1)
    iso = np.abs(S - S[:, :1, :1] * np.eye(4)).max((1, 2)) < 1e-6
    iso &= np.linalg.det(W) > 0
    cand = np.flatnonzero(iso)
    # left and right translations: the self-dual part of w - w^T vanishes for one kind
    B = W[cand] - W[cand].transpose(0, 2, 1)
    sd = np.abs(B[:, 0, 1] + B[:, 2, 3]) + np.abs(B[:, 0, 2] - B[:, 1, 3]) \
        + np.abs(B[:, 0, 3] + B[:, 1, 2])
    H = cand[sd < 1e-6]
    if len(H) != order:
        H = greedy(W, H, order, idx, pt)
    return H


def greedy(W, H, order, idx, pt):
    """A subgroup of the given order inside the group with index list H, from two generators."""
    for a in H:
        for b in H:
            G = {0}
            todo = [0]
            while todo and len(G) <= order:
                g = todo.pop()
                for h in (a, b):
                    k = idx[key(W[g] @ W[h] @ pt)]
                    if k not in G:
                        G.add(k)
                        todo.append(k)
            if len(G) == order:
                return np.array(sorted(G))
    raise ValueError("no such subgroup")


def cosets(name, H):
    """G\\W: representatives, and the action of right multiplication by the reflections."""
    W, right, idx, pt = group(name)
    lab = np.full(len(W), -1)
    rep = []
    for w in range(len(W)):
        if lab[w] < 0:
            for h in H:
                lab[idx[key(W[h] @ W[w] @ pt)]] = len(rep)
            rep.append(w)
    rep = np.array(rep)
    return rep, lab[right[rep]]


def glue(P, act):
    """Vertex labels of the surface made of the patches `coset x P`, glued along the walls."""
    c, m = len(act), len(P.p)
    ids = np.arange(c * m)
    rows, cols = [], []
    for w, side in P.side.items():
        rows.append((np.arange(c)[:, None] * m + side).ravel())
        cols.append((act[:, w][:, None] * m + side).ravel())
    r, q = np.concatenate(rows), np.concatenate(cols)
    g = sp.csr_matrix((np.ones(len(r)), (r, q)), shape=(c * m,) * 2)
    k, lab = sp.csgraph.connected_components(g, directed=False)
    return k, lab[ids].reshape(c, m)


def spectrum(P, a, act, k=12, shift=-0.5):
    """Lowest eigenvalues on (coset space) x patch; `act` trivial gives the invariant functions."""
    x = P.frame(a)[0]
    K, M = P.fem(x)
    nv, lab = glue(P, act)
    c, m = lab.shape
    Q = sp.csr_matrix((np.ones(c * m), (np.arange(c * m), lab.ravel())), shape=(c * m, nv))
    KK = Q.T @ sp.block_diag([K] * c, "csr") @ Q
    MM = Q.T @ sp.block_diag([M] * c, "csr") @ Q
    lu = sla.splu((KK - shift * MM).tocsc(), permc_spec="MMD_AT_PLUS_A", diag_pivot_thresh=0.0,
                  options={"SymmetricMode": True})
    inv = sla.LinearOperator(KK.shape, lu.solve, dtype=float)
    w, U = sla.eigsh(KK, k, MM, sigma=shift, OPinv=inv, ncv=max(60, 3 * k),
                      v0=np.ones(nv) + np.sin(np.arange(nv)))
    o = np.argsort(w)
    F = len(P.tri) * c
    return w[o], U[:, o], lab, nv - F // 2      # triangulated closed surface: chi = V - F/2


# ---------------------------------------------------------------- the Poincare ball

def ball_functionals(X, w, a):
    """E log s and E s^2 for s = (1-|a|^2)/|x-a|^2 and the probability weights w on S^3.

    s is the conformal factor of the Moebius map of S^3 that belongs to the point a of the ball, so
    E s^2 is the area of the moved surface divided by its area.
    """
    a = np.atleast_2d(a)
    s = (1 - (a * a).sum(1))[:, None] / (1 + (a * a).sum(1)[:, None] - 2 * a @ X.T)
    return np.log(s) @ w, s**2 @ w


def conformal_centre(X, w, a0, tol=1e-13, steps=500):
    """Riemannian gradient ascent of E log s in the Poincare ball, by Moebius steps.

    Moving a to the origin turns the gradient into the mean of the moved points."""
    a, path = np.array(a0, float), [np.array(a0, float)]
    for _ in range(steps):
        Y = mobius(-a, X)
        m = w @ Y
        if np.linalg.norm(m) < tol:
            break
        a = mobius(a, m[None])[0]
        path.append(a.copy())
    return a, np.array(path)


def mobius(a, X):
    """Moebius addition a + X in the unit ball: an isometry of hyperbolic space with 0 -> a."""
    ax, aa, xx = X @ a, a @ a, (X * X).sum(1)
    return ((1 + 2 * ax + xx)[:, None] * a + (1 - aa) * X) / (1 + 2 * ax + aa * xx)[:, None]


def invariant_degrees(top=40):
    """Multiplicity of the 2I-invariants among the harmonic polynomials of degree k on R^4.

    S^3/2I has the eigenvalues k(k+2) with multiplicity (k+1) m_k."""
    H = free_subgroup("H4", 120)
    th = np.arccos(np.clip(np.trace(group("H4")[0][H], axis1=1, axis2=2) / 4, -1, 1))
    out = {}
    for k in range(top + 1):
        near = np.sin(th) < 1e-6
        ch = np.where(near, (k + 1) * np.sign(np.cos(th)) ** k,
                      np.sin((k + 1) * th) / np.where(near, 1, np.sin(th)))
        m = ch.mean()
        assert abs(m - round(m)) < 1e-9
        if round(m):
            out[k] = round(m)
    return out


# ---------------------------------------------------------------- run

FREE = {"H4": ("Poincaré homology sphere S³/2I", 120), "F4": ("octahedral space S³/2T", 24),
        "B4": ("quaternionic space S³/Q₈", 8), "D4": ("quaternionic space S³/Q₈", 8),
        "A4": ("lens space, order 5", 5)}
JOBS = [(g, s) for g in DIAGRAMS for s in SPLITS if not (g == "D4" and s != SPLITS[0])]


def richardson(v):
    return float((4 * v[-1] - v[-2]) / 3)


def cyclic5(W, idx, pt):
    """A subgroup of order 5 of W(A4); its elements have no eigenvalue 1."""
    for w in range(1, len(W)):
        p = [np.linalg.matrix_power(W[w], k) for k in range(5)]
        if np.allclose(p[4] @ W[w], np.eye(4)) and not np.allclose(W[w], np.eye(4)):
            return np.array([idx[key(q @ pt)] for q in p])


def deck(name):
    """Index list of the free group of FREE[name]."""
    if name == "A4":
        W, _, idx, pt = group(name)
        return cyclic5(W, idx, pt)
    return free_subgroup(name, FREE[name][1])


def study(job):
    name, split = job
    t0 = time.time()
    P = Patch(name, split, 16)
    sad = saddles(P)
    a, hist = min(sad, key=lambda s: len(s[1]))
    seq = refine(name, split, a, 16, 3)
    R = ORDER[name]
    rec = {"group": name, "order": R, "split": split, "chi": euler(name, split),
           "genus": 1 - euler(name, split) // 2, "starts": len(sad),
           "spread": float(max(np.abs(b - a).max() for b, _ in sad)), "newton": hist,
           "sweepout": [(lv, A * R, mu * R) for lv, A, mu in sweep(P, a)],
           "index_invariant": int((np.linalg.eigvalsh(P.area(a, 2)[2].toarray()) < 0).sum())}
    one = np.zeros((1, 4), int)
    rec["area_levels"] = [float(Q.area(b)) * R for Q, b in seq]
    rec["invariant_levels"] = [float(spectrum(Q, b, one, 3)[0][1]) for Q, b in seq]
    rec["area"] = richardson(rec["area_levels"])
    rec["lambda_invariant"] = richardson(rec["invariant_levels"])
    rec["takahashi_levels"] = [takahashi_residual(Q, b) for Q, b in seq]
    Q, b = seq[-1]
    rec["wall_margin"] = float((Q.frame(b)[0] @ Q.N.T).min())
    rec["angle_range"] = [float(b.min()), float(b.max())]
    # the quotient by the free group
    H = deck(name)
    rep, act = cosets(name, H)
    space, order = FREE[name]
    lev = []
    for Q, b in seq[:3]:
        w, _, _, chi = spectrum(Q, b, act)
        lev.append(w.tolist())
    rec["quotient"] = {"space": space, "order": order, "chi": int(chi), "genus": 1 - int(chi) // 2,
                       "levels": lev, "lambda1": richardson([w[1] for w in lev])}
    A = rec["area"] / order
    g = rec["quotient"]["genus"]
    rec["quotient"]["yang_yau"] = rec["quotient"]["lambda1"] * A / (8 * np.pi * ((g + 3) // 2))
    rec["seconds"] = round(time.time() - t0, 1)
    rec["angles16"] = a.tolist()
    return rec


def whole(job):
    """Lowest eigenvalues of the closed surface in S^3 itself: no symmetry used, n x n grids."""
    name, split, a, n = job
    P = Patch(name, split, n)
    b = np.reshape(a, (17, 17))[:: 16 // n, :: 16 // n].ravel()
    w, _, _, chi = spectrum(P, b, group(name)[1], 6, shift=0.5)
    return {"group": name, "split": split, "n": n, "chi": int(chi), "eigenvalues": w.tolist()}


def dihedral_sector(job):
    """Lowest eigenvalues on the functions fixed by the two reflections r_0, r_1 (group of order
    2 m_01). Two coordinate functions are fixed, so 2 must occur; finer grids than in `whole`."""
    name, split, a, n = job
    R = reflections(name)
    W, _, idx, pt = group(name)
    H, todo = {0}, [0]
    while todo:
        g = todo.pop()
        for r in R[:2]:
            k = idx[key(W[g] @ r @ pt)]
            if k not in H:
                H.add(k)
                todo.append(k)
    a = np.array(a)
    if n < 16:
        P, b = Patch(name, split, n), a.reshape(17, 17)[:: 16 // n, :: 16 // n].ravel()
    else:
        P, b = refine(name, split, a, 16, int(np.log2(n // 16)))[-1]
    # images under H are permuted, so the glued space is a surface with boundary mirrors
    w = spectrum(P, b, cosets(name, sorted(H))[1], 6, shift=0.5)[0]
    return {"group": name, "split": split, "n": n, "sector": len(H), "eigenvalues": w.tolist()}


def orbit_measure(name, split, a, n=16):
    """Points and probability weights of the area measure of the closed surface."""
    P = Patch(name, split, n)
    x = P.frame(np.reshape(a, (17, 17))[:: 16 // n, :: 16 // n].ravel())[0]
    m = np.asarray(P.fem(x)[1].sum(0)).ravel()
    W = group(name)[0]
    X = np.einsum("wij,tj->wti", W, x).reshape(-1, 4)
    return X, np.tile(m / m.sum(), len(W)) / len(W)


def ball(job):
    """Hersch balancing and the area landscape on the Poincare ball for one surface."""
    name, split, a = job
    big = name == "H4"
    X, w = orbit_measure(name, split, a, 8 if big else 16)
    rng = np.random.default_rng(0)
    err, steps = [], []
    for _ in range(2 if big else 8):
        b = unit(rng.normal(size=4)) * rng.uniform(0.1, 0.9)
        c, path = conformal_centre(mobius(b, X), w, np.zeros(4))
        err.append(np.linalg.norm(c - b))
        steps.append(len(path) - 1)
    pts = unit(rng.normal(size=(240, 4))) * rng.uniform(0.05, 0.9, (240, 1))
    F, A = np.concatenate([np.stack(ball_functionals(X, w, p)) for p in np.split(pts, 60)], 1)
    return {"group": name, "split": split, "barycentre": float(np.abs(w @ X).max()),
            "second_moment": float(np.abs((X * w[:, None]).T @ X - np.eye(4) / 4).max()),
            "balancing_error": float(max(err)), "balancing_steps": int(max(steps)),
            "max_log": float(F.max()), "max_area_ratio": float(A.max())}


def main():
    """Parts: surfaces (first), then ball and whole, which read its output and can run together."""
    OUT.mkdir(exist_ok=True)
    part = sys.argv[1] if len(sys.argv) > 1 else "surfaces"
    if part == "surfaces":
        with ProcessPoolExecutor(4) as ex:
            res = list(ex.map(study, JOBS[::-1]))[::-1]
        for r in res:
            q = r["quotient"]
            print("Takahashi", ["%.1e" % t for t in r["takahashi_levels"]], end=" ")
            print(f"{r['group']} {r['split']} genus {r['genus']:5d} area {r['area']:9.4f} "
                  f"inv {r['lambda_invariant']:9.3f} index {r['index_invariant']} starts "
                  f"{r['starts']} | {q['space']}: genus {q['genus']} lambda1 {q['lambda1']:.4f} "
                  f"YY {q['yang_yau']:.3f} ({r['seconds']}s)", flush=True)
        data = {"surfaces": res, "invariant_degrees_2I": invariant_degrees()}
    else:
        res = json.loads((OUT / "surfaces.json").read_text())["surfaces"]
        jobs = [(r["group"], r["split"], r["angles16"]) for r in res]
        if part == "ball":
            with ProcessPoolExecutor(3) as ex:
                data = list(ex.map(ball, jobs))
        else:
            grids = {"H4": (4,), "F4": (4, 8)}
            a = [(*j, n) for j in jobs for n in grids.get(j[0], (8, 16))]
            b = [(*j, n) for j in jobs if j[0] == "H4" for n in (4, 8, 16)]
            with ProcessPoolExecutor(3) as ex:
                data = list(ex.map(whole, a)) + list(ex.map(dihedral_sector, b))
        for d in data:
            print(d, flush=True)
    (OUT / f"{part}.json").write_text(json.dumps(data))


if __name__ == "__main__":
    main()
