"""H/D for the kinked sections of HessianGap.lean on the three surfaces in S^3/2I.

s is a coordinate-type section with eigenvalue nu. F solves -Delta F = 3F on both sides, F = s on the
surface, and G is F minus its ambient coordinate part. B = |G|^2, D = |dG|^2, H = |Hess G|^2.
P1 elements on tetrahedra. H is measured without Reilly's identity: on every chamber and side, F is
fitted by exact local solutions of -Delta f = 3f, and the fit is differentiated.

    python3 numerics/poincare_kink.py [n ...]    # writes results_poincare/kink.json
"""
import json
import sys
from concurrent.futures import ProcessPoolExecutor
from itertools import permutations

import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as sla
from scipy.linalg import null_space
from scipy.special import hyp2f1

import poincare_gap as pg
import poincare_sphere as ps


def harmonics(l):
    """Exponents, and coefficients of a basis of the harmonic polynomials of degree l on R^3."""
    ex = [e for e in np.ndindex(*(l + 1,) * 3) if sum(e) == l]
    low = {e: i for i, e in enumerate(e for e in np.ndindex(*(l + 1,) * 3) if sum(e) == l - 2)}
    A = np.zeros((max(len(low), 1), len(ex)))
    for j, e in enumerate(ex):
        for a in range(3):
            if e[a] > 1:
                q = list(e)
                q[a] -= 2
                A[low[tuple(q)], j] += e[a] * (e[a] - 1)
    return np.array(ex), null_space(A)


def local_solutions(x, U, rad, deg):
    """Solutions g_l(c) S(y) of -Delta f = 3f on S^3, with (y, c) = U x and S harmonic of degree l <= deg.

    Values, gradients and second derivatives in the linear coordinates (y, c)."""
    y, c = x @ U[:3].T / rad, x @ U[3]
    pw = np.stack([y**k for k in range(deg + 1)])
    V, G, S = [], [], []
    I3 = np.eye(3, dtype=int)
    for l in range(deg + 1):
        ex, N = harmonics(l)

        def mon(o):
            v = 1.0
            for a in range(3):
                e, k = ex[:, a], np.ones(len(ex))
                for t in range(o[a]):
                    k = k * np.maximum(e - t, 0)
                v = v * (k[:, None] * pw[np.maximum(e - o[a], 0), :, a]) / rad ** o[a]
            return v.T @ N
        A, B, C, z = l - 1.0, l + 3.0, l + 1.5, (1 - c) / 2
        g0 = hyp2f1(A, B, C, z)[:, None]
        g1 = -0.5 * A * B / C * hyp2f1(A + 1, B + 1, C + 1, z)[:, None]
        g2 = (0.25 * A * B * (A + 1) * (B + 1) / C / (C + 1)
              * hyp2f1(A + 2, B + 2, C + 2, z)[:, None])
        s, d = mon(np.zeros(3, int)), [mon(I3[a]) for a in range(3)]
        h = np.zeros((4, 4) + s.shape)
        for a in range(3):
            h[a, 3] = h[3, a] = g1 * d[a]
            for b in range(3):
                h[a, b] = g0 * mon(I3[a] + I3[b])
        h[3, 3] = g2 * s
        V.append(g0 * s)
        G.append(np.stack([g0 * q for q in d] + [g1 * s]))
        S.append(h)
    return np.concatenate(V, 1), np.concatenate(G, 2), np.concatenate(S, 3)


def sphere_hessian(x, U, g, h):
    """Hessian on S^3, (point, 4, 4, basis), of functions of the linear coordinates U x."""
    r = np.einsum("ti,ai,atn->tn", x, U, g, optimize=True)
    pr = np.eye(4) - np.einsum("ti,tj->tij", x, x)
    PU = np.einsum("tij,aj->tai", pr, U)
    h = np.einsum("tai,abtn->tibn", PU, h, optimize=True)
    return np.einsum("tibn,tbj->tijn", h, PU, optimize=True) - pr[..., None] * r[:, None, None]


class Side:
    """One side of the surface in the chamber: layers from an edge to the surface."""

    def __init__(self, P, a, far):
        n = P.n
        s, t, k = np.meshgrid(*[np.arange(n + 1)] * 3, indexing="ij")
        raw = (s * (n + 1) + t) * (n + 1) + k
        # layer 0 is an edge of the chamber: one of the two grid directions collapses
        raw = np.where(k == 0, raw[:1] if far else raw[:, :1], raw)
        used, node = np.unique(raw, return_inverse=True)
        node = node.reshape(raw.shape)
        ang = a.reshape(n + 1, n + 1)[:, :, None] * np.ones(n + 1)
        ang = np.pi / 2 + (ang - np.pi / 2) * k / n if far else ang * k / n
        p, q = (v.reshape(n + 1, n + 1, 1, 4) for v in (P.p, P.q))
        x = ps.unit(np.cos(ang)[..., None] * p + np.sin(ang)[..., None] * q)
        self.x = np.zeros((len(used), 4))
        self.x[node.ravel()] = x.reshape(-1, 4)
        self.surf = node[:, :, n].ravel()
        (i, j), (kk, l) = P.split
        self.wall = {kk: node[0], l: node[-1], i: node[:, 0], j: node[:, -1]}
        if far:
            self.wall[kk], self.wall[l] = (np.append(self.wall[w], node[:, :, 0]) for w in (kk, l))
        else:
            self.wall[i], self.wall[j] = (np.append(self.wall[w], node[:, :, 0]) for w in (i, j))
        self.wall = {w: np.unique(v) for w, v in self.wall.items()}
        tets = []
        for perm in permutations(range(3)):
            o = np.zeros((4, 3), int)
            for r, ax in enumerate(perm):
                o[r + 1] = o[r]
                o[r + 1, ax] += 1
            tets.append(np.stack([node[tuple(slice(e, n + e) for e in c)].ravel() for c in o], 1))
        T = np.concatenate(tets)
        T = T[(np.diff(np.sort(T, 1), axis=1) > 0).all(1)]
        X = self.x[T]
        E = X[:, 1:] - X[:, :1]
        g = np.einsum("tai,tbi->tab", E, E)
        self.vol = np.sqrt(np.linalg.det(g)) / 6
        d = np.einsum("tab,tbi->tai", np.linalg.inv(g), E)
        self.dphi = np.concatenate([-d.sum(1, keepdims=True), d], 1)     # (tet, corner, 4)
        self.T = T
        r, c = np.repeat(T, 4, 1).ravel(), np.tile(T, (1, 4)).ravel()
        K = self.vol[:, None, None] * np.einsum("tai,tbi->tab", self.dphi, self.dphi)
        M = self.vol[:, None, None] * (np.ones((4, 4)) + np.eye(4)) / 20
        N = len(self.x)
        self.K = sp.csr_matrix((K.ravel(), (r, c)), shape=(N, N))
        self.M = sp.csr_matrix((M.ravel(), (r, c)), shape=(N, N))

    def dirichlet(self):
        """First Dirichlet eigenvalue of the lifted side. The ground state is reflection-invariant."""
        f = np.setdiff1d(np.arange(len(self.x)), self.surf)
        return float(sla.eigsh(self.K[f][:, f].tocsc(), 1, self.M[f][:, f].tocsc(), sigma=0,
                               return_eigenvectors=False)[0])

    def assemble(self, W, act, move):
        c, m = len(W), len(self.x)
        r = np.concatenate([(np.arange(c)[:, None] * m + v).ravel() for v in self.wall.values()])
        q = np.concatenate([(act[:, w][:, None] * m + v).ravel() for w, v in self.wall.items()])
        g = sp.csr_matrix((np.ones(len(r)), (r, q)), shape=(c * m,) * 2)
        nv, lab = sp.csgraph.connected_components(g, directed=False)
        first = np.unique(lab, return_index=True)[1]
        self.W, self.lab, self.nv, self.first = W, lab, nv, first
        self.X = np.einsum("wij,tj->wti", W, self.x)
        X = self.X.reshape(-1, 4)
        self.R = np.repeat(np.eye(4)[None], c * m, 0)
        for i in np.flatnonzero(first[lab] != np.arange(c * m)):
            self.R[i] = move(X[i], X[first[lab[i]]])
        self.err = float(np.abs(np.einsum("nij,nj->ni", self.R, X[first[lab]]) - X).max())
        self.S = sp.csr_matrix((np.ones(c * m), (lab, np.arange(c * m))), shape=(nv, c * m))

    def push(self, v):
        """Values at the glued vertices -> values at all copies, (copy, vertex, 4)."""
        return np.einsum("nij,nj->ni", self.R, v[self.lab]).reshape(self.X.shape)

    def pull(self, f):
        return self.S @ np.einsum("nji,nj->ni", self.R, f.reshape(-1, 4))

    def form(self, A, f):
        c, m, _ = f.shape
        return (A @ f.transpose(1, 0, 2).reshape(m, -1)).reshape(m, c, 4).transpose(1, 0, 2)

    def solve(self, s):
        """-Delta F = 3 F with F = s on the surface, by conjugate gradients."""
        A = self.K - 3 * self.M
        c, m = len(self.W), len(self.x)
        order = np.arange(c * m).reshape(c, m).T.ravel()        # vertex first: fast sparse products
        lab, R = self.lab[order], self.R[order]
        sub = np.flatnonzero(self.first[lab] != order)
        Rs, S = R[sub], self.S[:, order]
        on = np.zeros((c, m), bool)
        on[:, self.surf] = True
        f = np.zeros_like(self.X)
        f[:, self.surf] = s
        v0 = f.reshape(-1, 4)[self.first]
        free = ~on.ravel()[self.first][:, None]
        diag = (S @ np.repeat(A.diagonal(), c))[:, None]

        def op(v):
            w = v[lab]
            w[sub] = np.einsum("nij,nj->ni", Rs, w[sub])
            w = (A @ w.reshape(m, -1)).reshape(-1, 4)
            w[sub] = np.einsum("nji,nj->ni", Rs, w[sub])
            return free * (S @ w)
        u, r = np.zeros_like(v0), -op(v0)
        z = r / diag
        p, rz, r0 = z, (r * z).sum(), np.linalg.norm(r)
        for _ in range(3000):
            q = op(p)
            pq = (p * q).sum()
            assert pq > 0                       # positive definite: 3 is below the Dirichlet spectrum
            al = rz / pq
            u, r = u + al * p, r - al * q
            if np.linalg.norm(r) < 1e-7 * r0:
                break
            z = r / diag
            rz, old = (r * z).sum(), rz
            p = z + rz / old * p
        else:
            raise RuntimeError("no convergence")
        return self.push(v0 + u)

    def hessian(self, f, degs=(8, 10, 12)):
        """Integral of |Hess f|^2 for solutions of -Delta f = 3f, for each degree of the local fit."""
        nw = np.sqrt(np.bincount(self.T.ravel(), np.repeat(self.vol, 4), len(self.x)))
        cen = ps.unit(self.x.mean(0))
        U = np.vstack([np.linalg.svd(cen[None])[2][1:], cen])
        rad = np.linalg.norm(self.x @ U[:3].T, axis=1).max()
        V = local_solutions(self.x, U, rad, max(degs))[0]
        gram = np.zeros((V.shape[1],) * 2)                    # the quadratic form on coefficients
        for c in range(4):                                    # quadrature exact for degree 2
            wt = np.full(4, 0.1381966011250105)
            wt[c] = 0.5854101966249685
            for k in range(0, len(self.T), 600):
                t = slice(k, k + 600)
                x = ps.unit(np.einsum("a,tai->ti", wt, self.x[self.T[t]]))
                h = sphere_hessian(x, U, *local_solutions(x, U, rad, max(degs))[1:])
                h = (np.sqrt(self.vol[t] / 4)[:, None, None, None] * h).reshape(-1, len(gram))
                gram += h.T @ h
        out = []
        for d in degs:
            m = (d + 1) ** 2
            A = nw[:, None] * V[:, :m]
            sc = np.linalg.norm(A, axis=0)
            co = np.linalg.lstsq(A / sc, nw[:, None] * f.transpose(1, 0, 2).reshape(len(nw), -1),
                                 rcond=1e-9)[0] / sc[:, None]
            out.append(float((co * (gram[:m, :m] @ co)).sum()))
        return np.array(out)


def setup(r, n):
    name, split = r["group"], tuple(map(tuple, r["split"]))
    a = np.reshape(r["angles16"], (17, 17))[:: 16 // n, :: 16 // n].ravel()
    P, H, W = ps.Patch(name, split, n), ps.deck(name), ps.group(name)[0]
    rep, act = ps.cosets(name, H)
    sides = [Side(P, a, far) for far in (False, True)]
    for S in sides:
        S.assemble(W[rep], act, pg.translation(W[H]))
    return sides, W[H]


def study(r, n):
    split = tuple(map(tuple, r["split"]))
    sec = pg.sector(r["group"], split, r["angles16"], grids=(n,), vectors=True)[0]
    nu = sec["eigenvalues"][4]
    sides, H = setup(r, n)
    out = {"n": n, "nu": nu, "dirichlet": [S.dirichlet() for S in sides], 
           "volume": float(sum(S.vol.sum() for S in sides) * len(sides[0].W)),
           "section_error": max(S.err for S in sides)}
    quat = [np.stack([ps.qmul(e, q) for e in np.eye(4)], 1) for q in np.eye(4)]
    left_deck = max(np.abs(ps.left(h[:, 0]) - h).max() for h in H) < 1e-6
    quat = quat if left_deck else [ps.left(q) for q in np.eye(4)]
    s = sec["sections"][..., 4]
    F = [S.solve(s) for S in sides]

    def ip(f, g):
        return sum((f_ * S.form(S.M, g_)).sum() for S, f_, g_ in zip(sides, f, g))
    for q in quat:                              # remove the ambient coordinate sections
        Y = [S.X @ q.T for S in sides]
        co = ip(F, Y) / ip(Y, Y)
        F = [f - co * y for f, y in zip(F, Y)]
    B = ip(F, F)
    D = sum((f * S.form(S.K, f)).sum() for S, f in zip(sides, F))
    fit = sum(S.hessian(f) for S, f in zip(sides, F)) / D
    out.update({"D/B": float(D / B), "H/D fitted, degree 8 10 12": fit.tolist(),
                "H/D from Reilly": float((3 * B + 2 * (nu - 1) * (D - 3 * B)) / D)})
    return out


def job(arg):
    r, n = arg
    return r["quotient"]["genus"], study(r, n)


if __name__ == "__main__":
    grids = [int(v) for v in sys.argv[1:]] or [8, 16]
    res = json.loads((ps.OUT / "surfaces.json").read_text())["surfaces"]
    res = [r for r in res if r["group"] == "H4"]
    data = {}
    with ProcessPoolExecutor(3 if max(grids) < 16 else 2) as ex:
        for g, d in ex.map(job, [(r, n) for n in grids for r in res]):
            data.setdefault(str(g), []).append(d)
            print(f"genus {g} n={d['n']} nu={d['nu']:.3f} "
                  f"volume error {d['volume'] / (2 * np.pi**2 / 120) - 1:.1e} "
                  f"Dirichlet {np.round(d['dirichlet'], 2)}")
            print("   D/B %.2f" % d["D/B"], "| H/D from Reilly %.2f" % d["H/D from Reilly"],
                  "| fitted", np.round(d["H/D fitted, degree 8 10 12"], 2), flush=True)
    if max(grids) == 16:
        (ps.OUT / "kink.json").write_text(json.dumps(data))
