"""Immersed minimal surfaces with three sheets out of order, for which Yau's bound fails.

Over the Clifford torus take a sheet C on one side and two sheets A, B on the other.  Necks between C and A stand at
arg z1 in (2 pi / ka) Z, necks between C and B half-way between them; both at arg z2 in (2 pi / kb) Z.  A reflection of S^3
exchanges A and B, so they have the same height and cross.  Balance puts the heights at 1, 1 and -2 (up to a factor);
StackGap.lean predicts the eigenvalue 4/3 for the function +1 on A, -1 on B, 0 on C.

    python3 numerics/unordered_yau.py        writes results_gluing/unordered.json
"""
import json
import multiprocessing as mp
import sys

import gluing_yau as gy
import numpy as np
from doubling_yau import embed
from scipy.interpolate import interp1d
from scipy.optimize import brentq
from scipy.sparse import coo_matrix, diags
from scipy.sparse.linalg import eigsh, spsolve


def eta(y):
    q = np.exp(-2 * np.pi * y)
    return np.exp(-np.pi * y / 12) * np.prod([1 - q ** n for n in range(1, 40)])


def green(x, y, a, b):
    """2 pi G on the torus of sides a, b, minus its singular part log r + const: tends to 0 at the origin."""
    x, z = x - a * np.round(x / a), y - b * np.round(y / b)
    w, q = np.pi * (x + 1j * z) / a, np.exp(-np.pi * b / a)
    t = sum(2 * (-1) ** n * q ** ((n + 0.5) ** 2) * np.sin((2 * n + 1) * w) for n in range(8))
    return np.log(np.abs(t) / eta(b / a)) - np.pi * z ** 2 / (a * b) - np.log(2 * np.pi * eta(b / a) ** 2 * np.hypot(x, z) / a)


def predict(ka, kb):
    """Neck radius and height of the necks, from matching with Lap phi + 4 phi = 0."""
    a, b = np.sqrt(2) * np.pi / ka, np.sqrt(2) * np.pi / kb
    R = [2 * np.pi / (4 * x * b) + np.log(2 * np.pi * eta(b / x) ** 2 / x) for x in (a, a / 2)]
    tau = 2 * np.exp(-sum(R) / 2)
    return tau, tau * (R[0] - R[1]) / 2


def matched(ka, kb, n=60):
    """Eigenvalue of the mode (+1, 0, -1) from matching alone, without the surface.

    With 2 pi G_mu(x) for Lap + mu on the lattice of the necks of A, g(mu) its regular value at 0 and e(mu) its value
    half-way: the balance 2 g(4) + e(4) = 2 log(2 / tau) and the mode 2 g(lam) - e(lam) = 2 log(2 / tau)."""
    a, b = np.sqrt(2) * np.pi / ka, np.sqrt(2) * np.pi / kb
    i, j = np.meshgrid(np.arange(-n, n + 1), np.arange(-n, n + 1), indexing="ij")
    k2, sg = (2 * np.pi * i / a) ** 2 + (2 * np.pi * j / b) ** 2, (-1.0) ** i
    sg, k2 = sg[k2 > 0], k2[k2 > 0]
    r = np.log(2 * np.pi * eta(b / a) ** 2 / a)
    v = green(a / 2, 0, a, b) + np.log(np.pi * eta(b / a) ** 2)
    g = lambda m, c, s: c + 2 * np.pi / (a * b) * (1 / m - (s * m / (k2 * (k2 - m))).sum())
    return brentq(lambda m: 2 * g(m, r, 1) - g(m, v, sg) - 2 * g(4, r, 1) - g(4, v, sg), 1e-3, 4)


def rays(ka, kb, n):
    """Angles of the rays, with n per right angle; rays number i1 and i2 end in the corners of the two rectangles."""
    c1, c2 = np.arctan2(ka, kb), np.arctan2(2 * ka, kb)
    k = [max(3, round(n * d / (np.pi / 2))) for d in (c1, c2 - c1, np.pi / 2 - c2)]
    return np.r_[np.linspace(0, c1, k[0] + 1), np.linspace(c1, c2, k[1] + 1)[1:],
                 np.linspace(c2, np.pi / 2, k[2] + 1)[1:]], k[0], k[0] + k[1]


def piece(ka, kb, n):
    """Half a neck pair: quarter neck, upper part over [0, pi/ka] x [0, pi/kb], lower over [0, pi/2ka] x [0, pi/kb]."""
    ca, cb = np.pi / ka, np.pi / kb
    tau, t0 = predict(ka, kb)
    th, i1, i2 = rays(ka, kb, n)
    with np.errstate(divide="ignore"):
        Ru, Rl = [np.minimum(x / np.cos(th), cb / np.sin(th)) / np.sqrt(2) for x in (ca, ca / 2)]
    ns = max(4, int(np.ceil(np.arccosh(Ru.min() / tau) / (np.pi / 2 / n))))
    z = np.linspace(-1, 1, 2 * ns + 1)[:, None]
    s = np.where(z > 0, z * np.arccosh(Ru / tau), z * np.arccosh(Rl / tau))
    r = tau * np.cosh(s)
    x, y, S = r * np.cos(th), r * np.sin(th), np.sqrt(2)
    t = t0 + tau * s + np.where(z > 0, tau * green(x, y, 2 * ca / S, 2 * cb / S), -tau * green(x, y, ca / S, 2 * cb / S))
    X = embed(S * x.ravel(), S * y.ravel(), t.ravel())
    if n > 16:                                                         # start from the solution on a coarser mesh
        Z, _ = piece(ka, kb, max(14, n // 2))
        old, j1, j2 = rays(ka, kb, max(14, n // 2))
        par = lambda th, a, b: np.interp(th, [0, th[a], th[b], np.pi / 2], [0, 1, 2, 3])
        Z = interp1d(np.linspace(-1, 1, len(Z)), Z, axis=0)(z[:, 0])
        X = interp1d(par(old, j1, j2), Z, axis=1)(par(th, i1, i2)).reshape(-1, 4)
        for ray, j in ((0, 3), (-1, 1)):
            X.reshape(*s.shape, 4)[:, ray, j] = 0
        X /= np.linalg.norm(X, axis=1)[:, None]
    i = np.arange(len(X)).reshape(s.shape)
    p, q, u, v = i[:-1, :-1].ravel(), i[1:, :-1].ravel(), i[1:, 1:].ravel(), i[:-1, 1:].ravel()
    T = np.concatenate([np.stack([p, q, u], 1), np.stack([p, u, v], 1)])
    wa = lambda c: np.array([-np.sin(c), np.cos(c), 0, 0])
    wb = lambda c: np.array([0, 0, -np.sin(c), np.cos(c)])
    walls = [(wb(0), i[:, 0]), (wa(0), i[:, -1]), (wa(ca), i[-1, :i1 + 1]), (wb(cb), i[-1, i1:]),
             (wa(ca / 2), i[0, :i2 + 1]), (wb(cb), i[0, i2:])]
    for it in range(80):
        N = gy.normals(X, T)
        for w, j in walls * 3:
            N[j] -= np.outer(N[j] @ w, w)
        N /= np.linalg.norm(N, axis=1)[:, None]
        g, H = gy.area_derivatives(X, T, N)
        du = -spsolve(H.tocsc(), g)
        big = np.abs(du).max()
        X = X + (du * min(1, 0.3 * tau / big))[:, None] * N
        X /= np.linalg.norm(X, axis=1)[:, None]
        if big < 1e-10:
            return X.reshape(*s.shape, 4), T
    raise RuntimeError(f"{ka} x {kb}: no convergence, step {big:.1e}")


def height(X):
    return np.arctan2(np.hypot(X[..., 2], X[..., 3]), np.hypot(X[..., 0], X[..., 1])) - np.pi / 4


def cell(X, ka):
    """Eight copies of the piece: points, angles (a, b) not reduced, and a label 0, 1, 2 for the sheets C, A, B."""
    a, b, t = np.arctan2(X[..., 1], X[..., 0]), np.arctan2(X[..., 3], X[..., 2]), height(X)
    k = X.shape[0] // 2
    up = np.repeat(np.arange(X.shape[0]) > k, X.shape[1])
    out = []
    for m in (0, 1):
        for sa in (1, -1):
            for sb in (1, -1):
                aa = sa * a.ravel()
                out.append((np.pi / ka - aa if m else aa, sb * b.ravel(), t.ravel(), np.where(up, 1 + m, 0)))
    return [np.concatenate(o) for o in zip(*out)]


def surface(arg):
    ka, kb, n = arg
    X, T = piece(ka, kb, n)
    k = X.shape[0] // 2
    a, b, t, sheet = cell(X, ka)
    Y = embed(a, b, t)
    Q = np.concatenate([T + X[..., 0].size * i for i in range(8)])
    K, M, A = gy.fem(Y, Q)
    pa, pb = 2 * np.pi / ka, 2 * np.pi / kb
    wa, wb = np.floor((a + pa / 2 + 1e-7) / pa), np.floor((b + pb / 2 + 1e-7) / pb)
    idx = gy.weld(np.c_[embed(a - wa * pa, b - wb * pb, t), sheet])
    E = np.sort(np.concatenate([idx[Q[:, [0, 1]]], idx[Q[:, [1, 2]]], idx[Q[:, [2, 0]]]]), 1)
    E, times = np.unique(E, axis=0, return_counts=True)
    assert (times == 2).all()                                          # closed surface
    genus = 1 - ka * kb * (idx.max() + 1 - len(E) + len(Q)) / 2
    lam, best = [], None
    for p in range(ka // 2 + 1):
        for q in range(kb // 2 + 1):
            ph = np.exp(-2j * np.pi * (p * wa / ka + q * wb / kb))
            B = coo_matrix((ph, (np.arange(len(Y)), idx))).tocsc()
            v, U = eigsh(B.conj().T @ K @ B, 6, B.conj().T @ M @ B, sigma=-0.5)
            o = np.argsort(v)
            lam += list(v) * ((1 if 2 * p % ka == 0 else 2) * (1 if 2 * q % kb == 0 else 2))
            if p == q == 0:
                f = (B @ U[:, o[1]])
                f = (f / f[np.abs(f).argmax()]).real
                w = np.bincount(Q.ravel(), np.repeat(A / 3, 3))
                best = [float((f * w)[sheet == j].sum() / w[sheet == j].sum()) for j in (1, 0, 2)]
                first = float(v[o[1]])
    lam = sorted(lam)[:14]
    P = X.reshape(-1, 4)
    h = [float(np.median(height(X[k + k // 2:]))), float(np.median(height(X[:k - k // 2])))]
    tau, t0 = predict(ka, kb)
    ring = X[k]
    waist = float(np.hypot(np.arctan2(ring[:, 1], ring[:, 0]), np.arctan2(ring[:, 3], ring[:, 2])).mean() / np.sqrt(2))
    out = dict(ka=ka, kb=kb, n=n, genus=genus, lam=lam, first=first, matched=matched(ka, kb), mode=best, heights=h, waist=waist, waist_pred=tau,
               area=float(8 * ka * kb * gy.fem(P, T)[2].sum() / (2 * np.pi ** 2)))
    print(ka, kb, n, "genus %g" % genus, "lam", np.round(lam[:10], 4), "first %.4f (%.4f)" % (first, out["matched"]), "mode A,C,B", np.round(best, 3),
          "heights", np.round(h, 4), "waist %.4f (%.4f) area %.4f" % (waist, tau, out["area"]), flush=True)
    return out


JOBS = [(3, 4), (3, 5), (3, 6), (4, 6), (4, 8), (5, 8), (5, 10)]

if __name__ == "__main__":
    with mp.Pool(4) as pool:
        S = pool.map(surface, [(*j, n) for j in JOBS[::-1] for n in (24, 14)], chunksize=1)
    S.sort(key=lambda r: (r["ka"] * r["kb"], r["n"]))
    (gy.OUT / "unordered.json").write_text(json.dumps(S, indent=1) + "\n")
