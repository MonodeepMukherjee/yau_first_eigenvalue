"""Rotations of S^3 against Yau's first eigenvalue conjecture: tests of three routes.

For a skew matrix A let K = A x be the Killing field on S^3, K^T its tangential part along a minimal surface with
normal N and u_A = <A x, N>.  With h = -dN and an eigenfunction -Lap f = lam f:

  (1) Lap u_A + (|A|^2 + 2) u_A = 0, so  int (|A|^2 + 2 - lam) u_A f = 0   for EVERY eigenvalue lam;
  (2) [Lap, K^T] f = 2 div(u_A h(grad f)), so  (lam_f - lam_g) int g K^T f = -2 int u_A h(grad f, grad g);
  (3) on a nodal domain O:  1/2 oint |grad f|^2 <K^T, eta> = int_O u_A h(grad f, grad f);
  (4) if lam <= 2 and u_A is not 0, then u_A changes sign on every nodal domain: both Gauss maps
      G+-(p) = self-dual / anti-self-dual part of x ^ N in S^2 surround the origin there.

All of this is local, so it holds for immersed surfaces too, where lam_1 < 2 occurs.

    python3 numerics/killing_yau.py        writes results_killing/killing.json   (parts: surfaces checks necks sectors)
"""
import json
import multiprocessing as mp
import os
import sys
from itertools import combinations
from pathlib import Path

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")               # one process per core instead

import gluing_yau as gy
import index_yau as iy
import lawson_tau as lt
import numpy as np
from scipy.integrate import solve_ivp
from scipy.linalg import eigh
from scipy.sparse import coo_matrix, diags
from scipy.sparse.csgraph import connected_components
from scipy.sparse.linalg import eigsh, spsolve

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "results_killing"
sys.path.insert(0, str(ROOT / "ten_models"))
PAIRS = list(combinations(range(4), 2))
SO4 = np.zeros((6, 4, 4))
for _i, (_a, _b) in enumerate(PAIRS):
    SO4[_i, _a, _b], SO4[_i, _b, _a] = -1, 1
# self-dual and anti-self-dual combinations of x ^ N in the order 01 02 03 12 13 23
DUAL = np.array([[[1, 0, 0, 0, 0, s], [0, 1, 0, 0, -s, 0], [0, 0, 1, s, 0, 0]] for s in (1, -1)], float)


# ------------------------------------------------------------------------------------------------- surfaces
def lawson(m, k, n):
    """xi_{m,k} as in index_yau.lawson, by continuation in the angle between q0 and q1 from the symmetric case;
    the direct start degenerates from genus 5 on."""
    m, k = max(m, k), min(m, k)
    p = [np.array([np.cos(t), np.sin(t), 0, 0]) for t in (0, np.pi / (k + 1))]
    angles = np.geomspace(np.pi / (k + 1), np.pi / (m + 1), 1 + int(np.ceil(30 * np.log((m + 1) / (k + 1)))))
    unit = lambda V: V / np.linalg.norm(V, axis=1)[:, None]
    beta = max(0.01, 1.4 * np.log((m + 1) / (k + 1)))                  # edges are finer near q0, q1, where the necks are
    fine = lambda u: np.sinh(beta * u) / np.sinh(beta)           # distance to q / (pi / 2)
    arc = lambda a, b, u: np.outer(np.sin(np.pi * u / 2), a) + np.outer(np.cos(np.pi * u / 2), b)
    s, t = (w.ravel() for w in np.meshgrid(np.linspace(0, 1, n + 1), np.linspace(0, 1, n + 1), indexing="ij"))
    i = np.arange((n + 1) ** 2).reshape(n + 1, n + 1)
    a, b, c, d = i[:-1, :-1].ravel(), i[1:, :-1].ravel(), i[1:, 1:].ravel(), i[:-1, 1:].ravel()
    T = np.concatenate([np.stack([a, b, c], 1), np.stack([a, c, d], 1)])
    free = np.flatnonzero((s > 0) & (s < 1) & (t > 0) & (t < 1))
    X = None
    for phi in angles:
        q = [np.array([0, 0, np.cos(r), np.sin(r)]) for r in (0, phi)]
        if X is None:
            X = ((1 - t)[:, None] * arc(p[0], q[0], fine(1 - s)) + t[:, None] * arc(p[1], q[1], fine(s))
                 + (1 - s)[:, None] * arc(p[0], q[1], fine(1 - t)) + s[:, None] * arc(p[1], q[0], fine(t))
                 - np.outer((1 - s) * (1 - t), p[0]) - np.outer(s * (1 - t), q[0])
                 - np.outer(s * t, p[1]) - np.outer((1 - s) * t, q[1]))
        else:                                                    # rotate each point of the (2, 3)-plane part
            r = np.arctan2(X[:, 3], X[:, 2]) * phi / old
            z = np.hypot(X[:, 2], X[:, 3])
            X[:, 2], X[:, 3] = z * np.cos(r), z * np.sin(r)
        X, old = unit(X), phi
        for it in range(200):
            N = gy.normals(X, T)
            g, H = gy.area_derivatives(X, T, N)
            u = np.zeros(len(X))
            u[free] = -spsolve(H[free][:, free].tocsc(), g[free])
            X = unit(X + min(1, 0.05 / np.abs(u).max()) * u[:, None] * N)
            if np.abs(u).max() < 1e-10:
                break
        else:
            raise RuntimeError("Newton did not converge")
    G, seen, todo = [np.eye(4)], set(), [np.eye(4)]
    gens = [iy.half_turn(x, y) for x in p for y in q]
    probe = X[free[len(free) // 3]]
    key = lambda g: tuple(np.round(g @ probe, 6) + 0.0)
    seen.add(key(G[0]))
    while todo:
        g = todo.pop()
        for h in (g @ e for e in gens):
            if key(h) not in seen:
                seen.add(key(h)), G.append(h), todo.append(h)
    Y = np.einsum("gij,vj->gvi", np.array(G), X).reshape(-1, 4)
    idx = gy.weld(Y)
    Z = np.zeros((idx.max() + 1, 4))
    Z[idx] = Y
    return Z, idx[(T[None] + len(X) * np.arange(len(G))[:, None, None]).reshape(-1, 3)]


def grid_torus(X, shift=0):
    """Triangles of a (P, Q) grid that is periodic in both directions; row P is row 0 shifted by `shift`."""
    P, Q = X.shape[:2]
    i, j = (w.ravel() for w in np.meshgrid(np.arange(P), np.arange(Q), indexing="ij"))
    v = lambda a, b: (a % P) * Q + (b + (a == P) * shift) % Q
    a, b, c, d = v(i, j), v(i + 1, j), v(i + 1, j + 1), v(i, j + 1)
    return X.reshape(-1, 4), np.vstack([np.c_[a, b, c], np.c_[a, c, d]])


def tau(m, k, n):
    """Lawson's immersed torus tau_{m,k} (m, k odd), parameters modulo (x, y) ~ (x + pi, y + pi)."""
    P, Q = 2 * round(n * m / 2), 2 * n
    x, y = np.meshgrid(np.pi * np.arange(P) / P, 2 * np.pi * np.arange(Q) / Q, indexing="ij")
    X = np.stack([np.cos(m * x) * np.cos(y), np.sin(m * x) * np.cos(y),
                  np.cos(k * x) * np.sin(y), np.sin(k * x) * np.sin(y)], 2)
    return grid_torus(X, -(Q // 2))


def cover(d, n):
    """The d-fold cover of the Clifford torus that unrolls the first circle."""
    a, b = np.meshgrid(2 * np.pi * np.arange(d * n) / n, 2 * np.pi * np.arange(n) / n, indexing="ij")
    return grid_torus(np.stack([np.cos(a), np.sin(a), np.cos(b), np.sin(b)], 2) / np.sqrt(2))


def otsuki(p, q, n):
    """The rotational torus whose profile curve closes after q oscillations and p turns, by arc length."""
    from m05_otsuki_winding import amplitude, profile
    S, om, r, th = profile(amplitude(p / q), 2, n)
    s = np.arange(q * n)
    R, H = r[s % n], th[s % n] + om * (s // n)
    ph = 2 * np.pi * np.arange(n) / n
    one = np.ones(n)
    return grid_torus(np.stack([np.outer(np.sin(R) * np.cos(H), one), np.outer(np.sin(R) * np.sin(H), one),
                                np.outer(np.cos(R), np.cos(ph)), np.outer(np.cos(R), np.sin(ph))], 2))


MAKE = dict(xi=lawson, tau=tau, cover=cover, otsuki=otsuki)


# ------------------------------------------------------------------------------------------------- geometry
class Surface:
    """Mesh with normals, shape operator, the six functions u_A and quadrature at the edge midpoints."""

    def __init__(self, X, T):
        self.X, self.T = X, T = X, gy.oriented(T)
        self.N = N = gy.normals(X, T)
        self.S, self.M, self.area = gy.fem(X, T)
        x = X[T]
        e1, e2 = x[:, 1] - x[:, 0], x[:, 2] - x[:, 0]
        g = np.stack([np.stack([(a * b).sum(1) for b in (e1, e2)], 1) for a in (e1, e2)], 1)
        gi = np.linalg.inv(g)
        E = np.stack([e1, e2], 1)
        self.dual = np.einsum("tij,tjd->tid", gi, E)                 # grad f = sum (f_i - f_0) dual_i
        n = N[T]
        dn = np.stack([n[:, 1] - n[:, 0], n[:, 2] - n[:, 0]], 1)
        h = -np.einsum("tid,tjd->tij", dn, E)                        # h(e_i, e_j) = -<dN(e_i), e_j>
        self.h = (h + h.transpose(0, 2, 1)) / 2
        self.up = np.einsum("tij,tjd->tid", gi, E)
        s = np.einsum("tij,tjk->tik", gi, self.h)
        self.A2 = np.einsum("tij,tji->t", s, s)
        self.H = np.einsum("tii->t", s)
        self.wedge = np.stack([X[:, a] * N[:, b] - X[:, b] * N[:, a] for a, b in PAIRS], 1)     # u_A for A = E_ab
        self.gauss = np.einsum("sij,vj->svi", DUAL, self.wedge)
        self.rows, self.nt = np.arange(len(T)), len(T)

    def grad(self, f):
        d = f[self.T]
        return np.einsum("ti...,tid->t...d", np.stack([d[:, 1] - d[:, 0], d[:, 2] - d[:, 0]], 1), self.dual)

    def weighted(self, w):
        """Mass matrix with a weight that is constant on triangles."""
        T = self.T
        r, c = np.repeat(T, 3, 1).ravel(), np.tile(T, (1, 3)).ravel()
        V = (self.area * w)[:, None, None] * (np.ones((3, 3)) + np.eye(3)) / 12
        return coo_matrix((V.ravel(), (r, c)), self.M.shape).tocsr()

    def spectrum(self, n):
        lam, F = eigsh(self.S.tocsc(), n, self.M.tocsc(), sigma=-0.05, v0=np.random.default_rng(0).normal(size=len(self.X)))
        o = np.argsort(lam)
        return lam[o], F[:, o]

    def bilinear(self, F):
        """For all eigenfunctions f, g and all A: P = int g K_A f and Q = int u_A h(grad f, grad g)."""
        mid = (self.X[self.T] + self.X[np.roll(self.T, -1, 1)]) / 2  # t, 3, 4
        G = self.grad(F)                                             # t, m, 4
        fm = (F[self.T] + F[np.roll(self.T, -1, 1)]) / 2             # t, 3, m
        w = self.area / 3
        a = np.einsum("tid,tmd->tim", np.stack([self.X[self.T[:, 1]] - self.X[self.T[:, 0]],
                                                self.X[self.T[:, 2]] - self.X[self.T[:, 0]]], 1), G)
        gi = np.einsum("tid,tjd->tij", self.dual, self.dual)
        c = np.einsum("tij,tjm->tim", gi, a)                         # contravariant components of grad f
        hh = np.einsum("tim,tij,tjn->tmn", c, self.h, c)
        ut = self.wedge[self.T].mean(1)
        Q = np.einsum("t,ta,tmn->amn", self.area, ut, hh)
        P = np.empty_like(Q)
        for i, A in enumerate(SO4):
            KF = np.einsum("tqd,tmd->tqm", mid @ A.T, G)
            P[i] = np.einsum("t,tqm,tqn->mn", w, KF, fm)             # P[A][f, g]
        return P, Q

    def domains(self, f):
        """Connected components of {f > 0} and {f < 0} as vertex sets."""
        e = np.vstack([self.T[:, [0, 1]], self.T[:, [1, 2]], self.T[:, [2, 0]]])
        e = e[f[e[:, 0]] * f[e[:, 1]] > 0]
        c = connected_components(coo_matrix((np.ones(len(e)), e.T), self.M.shape), directed=False)[1]
        big = np.flatnonzero(np.bincount(c) > max(8, 2e-4 * len(f)))
        return [np.flatnonzero(c == b) for b in big]


def sphere(n):
    i = np.arange(n) + 0.5
    z, t = 1 - 2 * i / n, np.pi * (1 + 5 ** 0.5) * i
    return np.stack([np.sqrt(1 - z * z) * np.cos(t), np.sqrt(1 - z * z) * np.sin(t), z], 1)


DIRS = {3: sphere(3000), 2: np.stack([np.cos(np.arange(720) * np.pi / 360), np.sin(np.arange(720) * np.pi / 360)], 1)}


def depth(P, B):
    """min over unit v of max <v, p>, v in the span B of the whole Gauss image (a great circle for the Clifford
    torus): positive iff 0 is interior to the convex hull there, and then the inradius."""
    return float((P @ B.T @ DIRS[len(B)].T).max(0).min())


# --------------------------------------------------------------------------------------------- one surface
def analyse(job):
    kind, p, n, nev = job
    X, T = MAKE[kind](*p, n)
    s = Surface(X, T)
    lam, F = s.spectrum(nev)
    F = F / np.sqrt(np.einsum("vi,vi->i", F, s.M @ F))
    U = s.wedge
    WA = s.weighted(s.A2)
    MU = s.M @ U
    # rank and approximate symmetries: int u_A^2 / int |K_A|^2
    KK = np.einsum("aij,vj,v->avi", SO4, X, np.sqrt(np.asarray(s.M.sum(1)).ravel()))
    gram = np.einsum("avi,bvi->ab", KK, KK)
    q, B = eigh(U.T @ MU, gram)
    act = B[:, q > 1e-3]
    u = U @ act
    nrm = np.sqrt(np.einsum("vi,vi->i", u, s.M @ u))
    u = u / nrm
    ray = np.einsum("vi,vi->i", u, s.S @ u)                          # Rayleigh quotients of the u_A
    # (1) orthogonality, relative to the size of the terms
    I0, I1 = u.T @ (s.M @ F), u.T @ (WA @ F)
    size = np.sqrt(np.einsum("vi,vi->i", u, WA @ u) + 2)[:, None] * np.sqrt(np.einsum("vi,vi->i", F, WA @ F) + 2)
    orth = np.abs(I1 + (2 - lam) * I0) / size
    # least Rayleigh quotient that the constraint at the value t leaves, in the span of the eigenfunctions
    room = []
    for t in np.linspace(0, 2, 21):
        C = (I1 + (2 - t) * I0)[:, 1:]
        Z = np.linalg.svd(C)[2][np.linalg.matrix_rank(C, 1e-3 * np.abs(size).max()):].T
        room.append(float(np.linalg.eigvalsh(Z.T @ (lam[1:, None] * Z))[0]))
    # (2) commutator
    m = min(nev, 24)
    P, Q = s.bilinear(F[:, :m])
    lhs = (lam[:m, None] - lam[None, :m]) * P
    P0 = np.abs(Q).max()
    comm = float(np.abs(lhs + 2 * Q).max() / P0) if P0 > 1e-6 else 0.0
    diag = float(np.abs(np.einsum("amm->am", Q)).max() / P0) if P0 > 1e-6 else 0.0
    # (4) Gauss maps on nodal domains
    dep = []
    span = []
    for c in (0, 1):
        _, sv, V = np.linalg.svd(s.gauss[c], full_matrices=False)
        span.append(V[sv > 0.03 * sv[0]])
    for i in range(1, nev):
        D = s.domains(F[:, i])
        dep.append([[depth(s.gauss[c][d], span[c]) for c in (0, 1)] for d in D])
    below = int(((lam > 1e-3) & (lam < 1.9)).sum())
    if kind == "xi":                                                 # second mesh, for extrapolation
        c = Surface(*lawson(*p, n // 2))
        ext = ((4 * lam - c.spectrum(nev)[0]) / 3).tolist()
    else:
        ext = None
    out = dict(kind=kind, p=list(p), n=n, lam_ext=ext, vertices=len(X), genus=int(round(gy.genus(X, s.T))),
               lam=lam.tolist(), below=below, area=float(s.area.sum()), rank=int((q > 1e-3).sum()),
               tangent=q.tolist(), rayleigh=ray.tolist(), orth=orth.max(0).tolist(), room=room,
               commutator=comm, eigen_stress=diag, depth=dep, supA2=float(s.A2.max()), meanH=float(np.abs(s.H).max()))
    print(f"{kind}{p} n={n} genus {out['genus']} lam1 {lam[1]:.4f} below2 {below} rank {out['rank']} "
          f"orth {orth.max():.1e} comm {comm:.1e} stress {diag:.1e} "
          f"tangent {q[0]:.3f}..{q[-1]:.3f} rayleigh {ray.min():.2f}..{ray.max():.2f}", flush=True)
    return out


def flux(job):
    """(3): both sides of the flux identity on every nodal domain of a few eigenfunctions."""
    kind, p, n, picks = job
    s = Surface(*MAKE[kind](*p, n))
    lam, F = s.spectrum(max(picks) + 2)
    rows = []
    for i in picks:
        f = F[:, i] / np.sqrt(F[:, i] @ (s.M @ F[:, i]))
        G = s.grad(f)
        a = np.stack([((s.X[s.T[:, j]] - s.X[s.T[:, 0]]) * G).sum(1) for j in (1, 2)], 1)
        gi = np.einsum("tid,tjd->tij", s.dual, s.dual)
        c = np.einsum("tij,tj->ti", gi, a)
        dens = np.einsum("ti,tij,tj->t", c, s.h, c)[:, None] * s.wedge[s.T].mean(1)
        v = f[s.T]
        # the part {f > 0} of a triangle, and the zero segment
        frac, seg, mid = np.zeros(s.nt), np.zeros(s.nt), np.zeros((s.nt, 4))
        pos = (v > 0).sum(1)
        frac[pos == 3] = 1
        for cnt, sg in ((1, 1), (2, -1)):
            t = np.flatnonzero(pos == cnt)
            w = sg * v[t]
            k = w.argmax(1)
            r = np.arange(len(t))
            i0, i1, i2 = s.T[t, k], s.T[t, (k + 1) % 3], s.T[t, (k + 2) % 3]
            f0, f1, f2 = f[i0], f[i1], f[i2]
            t1, t2 = f0 / (f0 - f1), f0 / (f0 - f2)
            fr = t1 * t2
            frac[t] = fr if cnt == 1 else 1 - fr
            A, B = (s.X[i0] + (t1 * (s.X[i1] - s.X[i0]).T).T, s.X[i0] + (t2 * (s.X[i2] - s.X[i0]).T).T)
            seg[t], mid[t] = np.linalg.norm(A - B, axis=1), (A + B) / 2
        inside = np.einsum("t,t,ta->a", s.area, frac, dens)
        g = np.linalg.norm(G, axis=1)
        # eta = -grad f / |grad f| points out of {f > 0}
        edge = np.array([-0.5 * (seg * g * ((mid @ A.T) * G).sum(1)).sum() for A in SO4])
        rows.append(dict(i=int(i), lam=float(lam[i]), inside=inside.tolist(), edge=edge.tolist(),
                         size=float((np.abs(dens).sum(1) * s.area).sum())))
    err = max(np.abs(np.subtract(r["inside"], r["edge"])).max() / r["size"] for r in rows)
    print(f"flux {kind}{p} n={n}: largest relative defect {err:.1e}", flush=True)
    return dict(kind=kind, p=list(p), n=n, rows=rows, error=float(err))


def necks(job):
    """xi_{g,1}: how close is each rotation to a symmetry, and where does u_A live?"""
    g, n = job
    s = Surface(*lawson(g, 1, n))
    m = np.asarray(s.M.sum(1)).ravel()
    # the necks lie along the great circle in the (2, 3)-plane: order the rotations 23, 02, 03, 12, 13, 01
    o = [PAIRS.index(e) for e in ((2, 3), (0, 2), (0, 3), (1, 2), (1, 3), (0, 1))]
    u = s.wedge[:, o]
    q = np.array([(u[:, i] ** 2 * m).sum() / (((s.X @ SO4[a].T) ** 2).sum(1) * m).sum() for i, a in enumerate(o)])
    WA = s.weighted(s.A2)
    um = u[s.T].mean(1) ** 2 * s.area[:, None]
    hot = s.A2 > 2                                                   # |A|^2 > 2 is negative Gauss curvature
    ray = np.einsum("vi,vi->i", u, s.S @ u) / np.einsum("vi,vi->i", u, s.M @ u)
    defect = np.sqrt((um * s.A2[:, None]).sum(0) / s.area.sum())     # L2 norm of u h, |K| normalized below
    r = dict(g=g, n=n, tangent=q.tolist(), rayleigh=ray.tolist(), defect=defect.tolist(),
             hot_area=float(s.area[hot].sum() / s.area.sum()), hot_energy=(um[hot].sum(0) / um.sum(0)).tolist(),
             area=float(s.area.sum()), supA2=float(s.A2.max()))
    print(f"xi_{g},1: tangent {q.round(4)}, Rayleigh of the first {ray[0]:.1f}, sup|A|^2 {s.A2.max():.1f}, "
          f"necks {r['hot_area']:.2f} of area, {r['hot_energy'][0]:.2f} of u^2, defect {defect[0]:.3f}", flush=True)
    return r


def extrapolated(rows):
    """Richardson extrapolation (second order) of the two meshes of every genus."""
    out = []
    for g in sorted({r["g"] for r in rows}):
        a, b = sorted((r for r in rows if r["g"] == g), key=lambda r: r["n"])
        rich = lambda x, y: ((4 * np.array(y) - np.array(x)) / 3).tolist()
        out.append(dict(b, **{k: rich(a[k], b[k]) for k in ("tangent", "rayleigh", "defect", "area")},
                        area_series=8 * np.pi * (1 - np.log(2) / (2 * g + 2)),
                        coarse=a["tangent"], fine=b["tangent"]))
        print(f"xi_{g},1 extrapolated: area/pi {out[-1]['area'] / np.pi:.4f} (series {out[-1]['area_series'] / np.pi:.4f}), tangent {np.round(out[-1]['tangent'], 4)}, "
              f"Rayleigh {out[-1]['rayleigh'][0]:.2f}, defect {out[-1]['defect'][0]:.4f}")
    return out


# ----------------------------------------------------------------------------------------- symmetric sectors
def sectors():
    """Lowest eigenvalue in each Fourier mode of a tangential Killing field: Otsuki tori (rotation of one plane,
    where lam >= 2 + k^2 - 1 for k >= 1) and tau_{m,k} (helical, where no such bound holds)."""
    from m05_otsuki_winding import amplitude, bands, profile
    ots = []
    for p, q in ((1, 1), (2, 3), (3, 5), (4, 7), (5, 9)):
        if p == q:                                                   # Clifford torus: lam = 2 j^2 + 2 k^2
            low = [2.0] + [2.0 * k * k for k in range(1, 6)]
            n0 = 0
            rmax = np.sqrt(0.5)
        else:
            S, om, r, th = profile(amplitude(p / q), 2, 128)
            low, w = [], np.cos(r)
            for k in range(6):
                ev = np.sort(np.concatenate([circle_bands(S, r, 2 * np.pi * j / q, k) for j in range(q)]))
                low.append(float(ev[ev > 1e-6][0]))
                if k == 0:
                    n0 = int(((ev > 1e-6) & (ev < 2 - 1e-6)).sum())
            rmax = float(np.cos(r).max())
        ots.append(dict(p=p, q=q, low=low, invariant_below=n0, rmax=rmax))
        print("otsuki", p, q, np.round(low, 4), "invariant modes below 2:", n0)
    ta = []
    for m, k in ((1, 1), (3, 1), (5, 1), (5, 3), (7, 5)):
        low = []
        for j in range(2 * m + 2):
            ev = lt.sector(m, k, j)
            low.append(float(ev[ev > 1e-6][0]))
        ta.append(dict(m=m, k=k, low=low))
        print("tau", m, k, np.round(low, 3))
    return dict(otsuki=ots, tau=ta)


def circle_bands(S, r, phase, k):
    """-(w u')'/w + k^2 u / w^2 with w = cos r, for u(s + S) = e^{i phase} u, Fourier collocation."""
    M = len(r)
    f = np.fft.fftfreq(M, 1 / M)
    F = np.exp(2j * np.pi * np.outer(np.arange(M), f) / M) / np.sqrt(M)
    D = (F * (1j * (2 * np.pi * f + phase) / S)) @ F.conj().T
    w = np.cos(r)
    A = D.conj().T @ (w[:, None] * D) + np.diag(k * k / w)
    return eigh((A + A.conj().T) / 2, np.diag(w), eigvals_only=True)[:6]


SURF = [("xi", (1, 1), 24, 24), ("xi", (2, 1), 40, 30), ("xi", (3, 1), 40, 30), ("xi", (4, 1), 40, 30),
        ("xi", (2, 2), 32, 30), ("xi", (3, 2), 28, 30),
        ("tau", (3, 1), 72, 30), ("tau", (5, 3), 72, 40), ("otsuki", (2, 3), 96, 30), ("otsuki", (3, 5), 96, 40),
        ("cover", (2,), 72, 24), ("cover", (3,), 72, 30)]
CONV = [("xi", (2, 1), n, 16) for n in (12, 24, 48)] + [("tau", (3, 1), n, 16) for n in (36, 72, 144)]


def main(parts):
    """Each part writes its own keys, so that parts can run side by side."""
    OUT.mkdir(exist_ok=True)
    with mp.Pool(4) as pool:
        D = {}
        if "surfaces" in parts:
            D["surfaces"] = pool.map(analyse, SURF, chunksize=1)
        if "checks" in parts:
            D["convergence"] = pool.map(analyse, CONV, chunksize=1)
            D["flux"] = pool.map(flux, [("xi", (2, 1), n, [6, 8, 10, 12]) for n in (12, 24, 48)]
                                 + [("tau", (3, 1), n, [1, 3, 7, 9]) for n in (36, 72, 144)], chunksize=1)
        if "necks" in parts:
            D["necks"] = extrapolated(pool.map(necks, [(g, n) for g in (10, 9, 8, 7, 6, 5, 4, 3, 2)
                                                       for n in (32, 64)], chunksize=1))
        if "sectors" in parts:
            D["sectors"] = sectors()
    f = OUT / "killing.json"
    old = json.loads(f.read_text()) if f.exists() else {}
    f.write_text(json.dumps({**old, **D}, indent=1) + "\n")


if __name__ == "__main__":
    main(sys.argv[1:] or ["surfaces", "checks", "necks", "sectors"])
