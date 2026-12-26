"""Is there one constant c > 0 with T >= c W for harmonic functions on one side of every embedded minimal surface?  No.

The great sphere doubled with m necks on a great circle and one at each pole (Kapouleas) is computed by Newton's method, m even.
On the thin side the harmonic function tan(s), s = distance to the great sphere, has T/W = 2 int tan^3 h / int tan h, h = height.

    python3 numerics/doubled_sphere.py        writes results_hessian/doubled_sphere.json
"""
import json
import multiprocessing as mp
import time

import even_gap as eg
import gluing_yau as gy
import hessian_resonance as hr
import numpy as np
import thickness_bound as tb
from scipy.optimize import brentq
from scipy.sparse.linalg import eigsh, spsolve


def q1(z):
    """Legendre function: (Lap + 2) Q_1(<x, p>) = 0 off p and -p, Q_1 = -log(r / 2) - 1 + ... near both."""
    z = np.clip(z, -1 + 1e-15, 1 - 1e-15)
    return z * np.arctanh(z) - 1


def waists(m):
    """Predicted radii of the necks on the circle and at the poles, from the heights  tau log(2 r / tau)  near each neck."""
    S = -sum(q1(np.cos(2 * np.pi * j / m)) for j in range(1, m // 2))
    q = np.exp(brentq(lambda t: S + np.exp(t) - m / 2 * np.exp(-t) - t, -6, 6))
    a = 2 * np.exp(-(1 - np.log(2) + S + q))
    return a, q * a


def cell(m, n):
    """The part 0 <= phi <= pi/m, x_3 >= 0, x_4 >= 0 of the surface: vertices X, triangles T, residual."""
    c = np.pi / m
    ta, tb = waists(m)
    # around the neck on the circle: rays in Mercator coordinates (phi, y), out to the square of side c
    al = np.linspace(0, np.pi / 2, n + 1)
    R = c / np.maximum(np.cos(al), np.sin(al))
    ns = max(4, int(np.ceil(np.arccosh(c / ta) / (np.pi / 2 / n))))
    r = ta * np.cosh(np.linspace(0, 1, ns + 1)[:, None] * np.arccosh(R / ta))
    A = np.stack([r * np.cos(al), r * np.sin(al)], -1)
    # from there to the pole, r = 2 atan(exp(-y))
    top = A[-1, n // 2:, 0]
    r0 = 2 * np.arctan(np.exp(-c))
    nb = max(4, int(np.ceil(np.arccosh(r0 / tb) / (2 * c / n))))
    nb = min(nb, 4 * n)
    rb = tb * np.cosh(np.linspace(1, 0, nb + 1) * np.arccosh(r0 / tb))
    B = np.stack(np.broadcast_arrays(top[None], -np.log(np.tan(rb / 2))[:, None]), -1)

    def tris(p, q, off):
        i = off + np.arange(p * q).reshape(p, q)
        a, b, d, e = i[:-1, :-1].ravel(), i[1:, :-1].ravel(), i[1:, 1:].ravel(), i[:-1, 1:].ravel()
        left = (np.arange(q - 1) < (q - 1) // 2)[None].repeat(p - 1, 0).ravel()[:, None]
        return np.concatenate([np.where(left, np.stack([a, b, d], 1), np.stack([a, b, e], 1)),
                               np.where(left, np.stack([a, d, e], 1), np.stack([b, d, e], 1))])
    T = np.concatenate([tris(ns + 1, n + 1, 0), tris(nb + 1, len(top), A.size // 2)])
    P = np.concatenate([A.reshape(-1, 2), B.reshape(-1, 2)])
    f, th = P[:, 0], np.pi / 2 - 2 * np.arctan(np.exp(-P[:, 1]))
    p = np.stack([np.cos(th) * np.cos(f), np.cos(th) * np.sin(f), np.sin(th)], 1)
    h = np.zeros(len(P))
    for j in range(m // 2):
        h -= ta * q1(p @ [np.cos(2 * np.pi * j / m), np.sin(2 * np.pi * j / m), 0])
    h -= tb * q1(p[:, 2])
    for t, d in ((ta, np.hypot(P[:, 0], P[:, 1])), (tb, np.pi / 2 - th)):
        d = np.maximum(d, t)
        h += t * (np.arccosh(d / t) - np.log(2 * d / t))
    waist = np.zeros(len(P), bool)
    waist[:n + 1] = waist[-len(top):] = True
    h = np.where(waist, 0, np.maximum(h, 1e-3 * ta))
    X = np.concatenate([p * np.cos(h)[:, None], np.sin(h)[:, None]], 1)
    e = np.eye(4)
    w = np.array([-np.sin(c), np.cos(c), 0, 0])
    walls = [(e[1], np.abs(X @ e[1]) < 1e-12), (e[2], np.abs(X @ e[2]) < 1e-12), (w, np.abs(X @ w) < 1e-12), (e[3], waist)]
    idx = gy.weld(X)
    Y = np.zeros((idx.max() + 1, 4))
    Y[idx] = X
    walls = [(v, np.unique(idx[j])) for v, j in walls]
    X, T = Y, idx[T]
    for it in range(200):
        N = gy.normals(X, T)
        for v, j in walls * 4:
            N[j] -= np.outer(N[j] @ v, v)
        N /= np.linalg.norm(N, axis=1)[:, None]
        g, H = gy.area_derivatives(X, T, N)
        du = -spsolve(H.tocsc(), g)
        X = X + (du * min(1, 0.3 * min(ta, tb) / np.abs(du).max()))[:, None] * N
        X /= np.linalg.norm(X, axis=1)[:, None]
        if np.abs(du).max() < 1e-11:
            break
    else:
        raise RuntimeError("m = %d: step %.1e" % (m, np.abs(du).max()))
    return X, T


def closed(m, n):
    """The closed surface: X, T, base vertices, isometries (as in even_gap)."""
    P, T = cell(m, n)
    G = [gy.rot(2 * np.pi * i / m, 0) @ np.diag([1.0, a, b, d]) for i in range(m) for a in (1, -1) for b in (1, -1) for d in (1, -1)]
    Y = np.concatenate([P @ g.T for g in G])
    idx = gy.weld(Y)
    X = np.zeros((idx.max() + 1, 4))
    X[idx] = Y
    tri = idx[np.concatenate([T + len(P) * i for i in range(len(G))])]
    base = np.unique(idx[:len(P)])
    return X, tri, base, eg.isometries(X, base, G)


def thin(job):
    """T/W of tan(s) on the thin side, and the shape of the surface."""
    m, n = job
    t0 = time.time()
    X, T = cell(m, n)
    s = np.arcsin(X[:, 3])
    p = hr._unit(X[:, :3])
    x = p[T]
    signed = np.einsum("fi,fi->f", np.cross(x[:, 1] - x[:, 0], x[:, 2] - x[:, 0]), x.sum(1))
    graph = bool((signed > 0).all() or (signed < 0).all())
    ar = np.linalg.norm(np.cross(x[:, 1] - x[:, 0], x[:, 2] - x[:, 0]), axis=1) / 2
    t = np.tan(s)[T]
    q = np.einsum("qa,fa->fq", hr._B, t)
    W, C = (ar * (q @ hr._W)).sum(), (ar * (q ** 3 @ hr._W)).sum()
    on = X[:, 3] < 1e-12
    r = np.arccos(np.clip(np.stack([X[on][:, 0], X[on][:, 2]]), -1, 1)).min(0)
    pole = X[on][:, 2] > 0.7
    # the mode that is odd in x_3 and x_4: first Dirichlet eigenvalue of {x_3 > 0, x_4 > 0}; larger than 2 = the one of {x_4 > 0}
    K, M, _ = gy.fem(X, T)
    low = {}
    for name, free in (("x4", ~on), ("x3x4", ~on & (X[:, 2] > 1e-12))):
        low[name] = float(eigsh(K[free][:, free], 1, M[free][:, free], sigma=0, return_eigenvectors=False)[0])
    out = dict(odd=low, m=m, n=n, genus=m + 1, graph=graph, height=float(s.max()), lowest=float(s[~on].min()), waist=[float(r[~pole].mean()), float(r[pole].mean())],
               predicted=[float(v) for v in waists(m)], ratio=float(2 * C / W), pointwise=float(6 * np.tan(s.max()) ** 2),
               area=float(8 * m * gy.fem(X, T)[2].sum() / (4 * np.pi)), seconds=round(time.time() - t0, 1))
    print(out, flush=True)
    return out


def slab(A, modes):
    """Smallest T/W of g + s h, s -> 0, on thin slabs over a flat minimal torus with second fundamental form A, in Fourier modes."""
    best = []
    for k in modes:
        k = np.array(k, float)
        # g = a e^{ikx}, h = b e^{ikx};  Hess = -k k^T a + b A,  mixed = i k b - i A k a,  f_ss = |k|^2 a
        rows = [(-k[i] * k[j], A[i, j]) for i in range(2) for j in range(2)]
        rows += [(-np.sqrt(2) * 1j * (A @ k)[i], np.sqrt(2) * 1j * k[i]) for i in range(2)] + [(k @ k, 0)]
        L = np.array(rows)
        Tq = (L.conj().T @ L).real
        Wq = np.diag([k @ k, 1.0])
        if k @ k == 0:
            best.append((Tq[1, 1], tuple(k)))
        else:
            best.append((np.linalg.eigvals(np.linalg.solve(Wq, Tq)).real.min(), tuple(k)))
    return float(min(best)[0])


def sides(job):
    kind, m, n, K = job
    t0 = time.time()
    M = closed(m, n) if kind == "sphere" else eg.doubled(m, n)[:4]
    r = dict(kind=kind, m=m, n=n, K=K, **tb.sides(*M, K))
    r["seconds"] = round(time.time() - t0, 1)
    print(kind, m, n, "V", r["V"], "one side", [round(s["kappa"], 4) for s in r["sides"]], "both %.3f" % r["both"], "lam", np.round(r["lam"][:6], 3), r["seconds"], flush=True)
    return r


if __name__ == "__main__":
    clifford = slab(np.diag([1.0, -1]), [np.sqrt(2) * np.array([a, b]) for a in range(-6, 7) for b in range(-6, 7)])
    print("slab over the Clifford torus: %.4f, 6 - 3 sqrt(2) = %.4f" % (clifford, 6 - 3 * np.sqrt(2)))
    with mp.Pool(4) as pool:
        S = pool.map_async(sides, [("sphere", 6, 12, 60), ("torus", 5, 8, 60), ("sphere", 10, 8, 60), ("sphere", 8, 8, 60), ("sphere", 4, 12, 60),
                                   ("torus", 4, 8, 60), ("sphere", 6, 8, 60), ("sphere", 4, 8, 60)], chunksize=1)
        R = pool.map(thin, [(m, n) for m in (4, 6, 8, 12, 20, 30, 40, 60, 80) for n in (16, 32)], chunksize=1)
        S = S.get()
    (hr.OUT / "doubled_sphere.json").write_text(json.dumps(dict(slab=clifford, thin=R, sides=S), indent=1) + "\n")
