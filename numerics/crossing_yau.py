"""What Reilly's formula sees when a minimal surface in S^3 crosses itself.

Let f = S phi be the layer potential (-Lap - mu)^{-1}(phi dSigma) of hessian_resonance.py, W = <S phi, phi>,
F = int f^2, T = int |trace-free Hess f|^2 off Sigma.  Where sheets A, B cross along a curve gamma at the angle theta,
f has a kink on A along gamma, and the two-sided identity gets an extra term:
    2 <-Lap S phi, phi> - 2 W = T + 2 mu (1 - mu/3) F + 2 X,      X = int_gamma phi_A phi_B sin(theta).
(The kinks give 4 X, the corners of the regions -2 X.)  Without crossings X = 0.  For an eigenfunction u the density phi = u gives (2 lam - 2) W = T + 2 X at mu = 0.
This is checked on pairs of great spheres; X is computed on Lawson's tori and on the surfaces of unordered_yau.py.

    python3 numerics/crossing_yau.py            writes results_gluing/crossing.json (four minutes)
    python3 numerics/crossing_yau.py exact      only the exact tests and Lawson's tori (seconds)
"""
import json
import multiprocessing as mp
import sys
import time
from pathlib import Path

import gluing_yau as gy
import hessian_resonance as hr
import numpy as np
import unordered_yau as uy
from scipy.integrate import quad, solve_ivp
from scipy.linalg import eigh
from scipy.spatial import cKDTree

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import lawson_spectrum as L  # noqa: E402


# ------------------------------------------------------------------------------------- two great spheres
def two_spheres(alpha, n=400):
    """phi = +1 and -1 on two great spheres at the angle alpha, mu = 0.  All terms by quadrature.

    f = p(r_A) - p(r_B), r the signed distance: (cos^2 r p')' = (2/pi) cos^2 r, p'(0+) = -1/2.  <-Lap f, phi> = 0."""
    d1 = lambda r: np.sign(r) * (-0.5 + (np.abs(r) + np.sin(np.abs(r)) * np.cos(r)) / np.pi) / np.cos(r) ** 2
    d2 = lambda r: 2 / np.pi + 2 * np.tan(r) * d1(r)
    p = lambda r: quad(d1, 0, abs(r), epsabs=1e-12)[0]
    # W = 2 (int_A p(r_A) - int_B p(r_A)); on B, sin r_A = sin(alpha) t with t uniform on [-1, 1]
    W = -2 * 4 * np.pi * quad(lambda t: p(np.arcsin(np.sin(alpha) * t)), 0, 1, epsabs=1e-10)[0]
    # x = (s cos w, s sin w, sqrt(1 - s^2) ...): normals at the angles 0 and alpha in the plane of w
    s, ws = np.polynomial.legendre.leggauss(n)
    s, ws = (s + 1) / 2, ws / 2
    T = 0
    cuts = np.sort(np.mod(np.r_[np.pi / 2, 3 * np.pi / 2, alpha + np.pi / 2, alpha + 3 * np.pi / 2], 2 * np.pi))
    g, wg = np.polynomial.legendre.leggauss(60)
    for lo, hi in zip(cuts, np.r_[cuts[1:], cuts[0] + 2 * np.pi]):
        w, ww = lo + (hi - lo) * (g + 1) / 2, wg * (hi - lo) / 2
        S, Om = np.meshgrid(s, w, indexing="ij")
        a, b = S * np.cos(Om), S * np.cos(Om - alpha)
        ra, rb = np.arcsin(a), np.arcsin(b)
        ca2, cb2 = 1 - a * a, 1 - b * b
        dot = (np.cos(alpha) - a * b) ** 2 / (ca2 * cb2)             # (grad r_A . grad r_B)^2
        ha, ta, hb, tb = d2(ra), -np.tan(ra) * d1(ra), d2(rb), -np.tan(rb) * d1(rb)
        aa, bb = ha ** 2 + 2 * ta ** 2, hb ** 2 + 2 * tb ** 2
        ab = (ha - ta) * (hb - tb) * dot + (ha - ta) * tb + ta * (hb - tb) + 3 * ta * tb
        T += 2 * np.pi * ((aa + bb - 2 * ab) * S * ws[:, None] * ww[None]).sum()
    X = -2 * np.pi * np.sin(alpha)
    return dict(alpha=alpha, W=W, T=T, X=X, residual=-2 * W - T - 2 * X)


def linear_density(alpha, c, mu=0.0):
    """phi = x_3 on the great sphere {a.x = 0} and c x_3 on {b.x = 0}, at the angle alpha; -Lap phi = 2 phi on both.

    f = G(|a.x|) x_3 + c G(|b.x|) x_3 with (1 - s^2) G'' - 5 s G' + (mu - 3) G = 0, G'(0+) = -1/2, regular at s = 1."""
    e = 1e-6
    rhs = lambda s, y: [y[1], (5 * s * y[1] + (3 - mu) * y[0]) / (1 - s * s)]
    d1 = (mu - 3) / 5                                                   # G'(1) = (mu - 3) G(1) / 5
    sol = solve_ivp(rhs, (1 - e, 0), [1 - e * d1, d1 - e * (7 * d1 * 0 + (mu - 8) * d1 / 7)], rtol=1e-12, atol=1e-13,
                    dense_output=True, method="DOP853")
    k = -0.5 / sol.y[1, -1]
    G = lambda s: k * sol.sol(np.minimum(np.abs(s), 1 - e))[0]
    G1 = lambda s: np.sign(s) * k * sol.sol(np.minimum(np.abs(s), 1 - e))[1]
    G2 = lambda s: (5 * s * G1(s) + (3 - mu) * G(s)) / (1 - s * s)
    # W: on B, a.x = sin(alpha) t with t uniform on [-1, 1] and the mean of x_3^2 given t equal to (1 - t^2) / 2
    cross = quad(lambda t: G(np.sin(alpha) * t) * (1 - t * t), 0, 1, epsabs=1e-12)[0] * 2 * np.pi
    W = (1 + c * c) * G(0.0) * 4 * np.pi / 3 + 2 * c * cross
    X = c * np.sin(alpha) * np.pi                                       # int over the great circle of x_3^2 = pi
    # x = (r cos w, r sin w, sqrt(1 - r^2) cos p, sqrt(1 - r^2) sin p), volume r dr dw dp
    g, wg = np.polynomial.legendre.leggauss(80)
    r, wr = (g + 1) / 2, wg / 2
    cuts = np.sort(np.mod(np.r_[np.pi / 2, 3 * np.pi / 2, alpha + np.pi / 2, alpha + 3 * np.pi / 2], 2 * np.pi))
    p, wp = 2 * np.pi * np.arange(8) / 8, 2 * np.pi / 8                 # exact for these trigonometric degrees
    A, B, E = np.array([1.0, 0, 0, 0]), np.array([np.cos(alpha), np.sin(alpha), 0, 0]), np.array([0, 0, 1.0, 0])
    T = F = 0
    for lo, hi in zip(cuts, np.r_[cuts[1:], cuts[0] + 2 * np.pi]):
        w, ww = lo + (hi - lo) * (g + 1) / 2, wg * (hi - lo) / 2
        R, Om, Ph = [q.ravel() for q in np.meshgrid(r, w, p, indexing="ij")]
        weight = (r[:, None, None] * wr[:, None, None] * ww[None, :, None] * np.full(8, wp)).ravel()
        x = np.stack([R * np.cos(Om), R * np.sin(Om), np.sqrt(1 - R * R) * np.cos(Ph), np.sqrt(1 - R * R) * np.sin(Ph)], 1)
        H, f, rad = np.zeros((len(x), 4, 4)), 0, 0
        for v, m in ((A, 1), (B, c)):
            s, z = x @ v, x[:, 2]
            H += m * ((G2(s) * z)[:, None, None] * np.outer(v, v) + G1(s)[:, None, None] * (np.outer(v, E) + np.outer(E, v)))
            f, rad = f + m * G(s) * z, rad + m * (G1(s) * s + G(s)) * z
        I = np.eye(4) - x[:, :, None] * x[:, None, :]
        H = I @ H @ I - rad[:, None, None] * I                          # Hessian on the sphere
        tr = np.einsum("pii->p", H)
        assert np.abs(tr + mu * f).max() < 1e-5
        T += (weight * ((H * H).sum((1, 2)) - tr * tr / 3)).sum()
        F += (weight * f * f).sum()
    return dict(alpha=alpha, c=c, mu=mu, W=W, T=T, F=F, X=X, residual=2 * W - T - 2 * mu * (1 - mu / 3) * F - 2 * X)


def lawson_torus(m, k, n=360):
    """X_u = int u_A u_B sin(theta) for all eigenfunctions with 0 < lam < 1 of tau_{m,k}, m and k odd.

    u = cos(jx) phi(y) on R^2 / <(pi, pi), (0, 2 pi)>.  Over the circle y = 0 lie m sheets x + 2 pi s / m, which cross at
    the angles 2 pi k s / m; over y = pi / 2 lie k sheets."""
    h = np.pi / n
    y = np.arange(n) * h
    w = lambda y: np.sqrt((m * np.cos(y)) ** 2 + (k * np.sin(y)) ** 2)
    pairs = lambda M, K, j: sum(np.cos(2 * np.pi * j * d / M) * abs(np.sin(2 * np.pi * K * d / M)) for d in range(1, M))
    out = []
    for j in range(2 * m):
        A, i, q = np.diag(j * j / w(y) * h), np.arange(n), (np.arange(n) + 1) % n
        c = w(y + h / 2) / h
        s = np.where(q == 0, (-1.0) ** j, 1) * c
        np.add.at(A, (i, i), c), np.add.at(A, (q, q), c), np.add.at(A, (i, q), -s), np.add.at(A, (q, i), -s)
        lam, V = eigh(A, np.diag(w(y) * h))
        for r in np.flatnonzero((lam > 1e-6) & (lam < 0.999)):
            X = np.pi / 2 * (V[0, r] ** 2 * m * pairs(m, k, j) + V[n // 2, r] ** 2 * k * pairs(k, m, j))
            out.append(dict(m=m, k=k, j=j, lam=float(lam[r]), X=float(X * (2 if j == 0 else 1))))
    return out


# ------------------------------------------------------------------------------------- out-of-order surfaces
def closed(ka, kb, n):
    """Mesh with sheet labels, the vertices of one piece, the isometries as permutations, and the mirror A <-> B."""
    X, T = uy.piece(ka, kb, n)
    a, b, t, sheet = uy.cell(X, ka)
    m = X[..., 0].size
    Q = np.concatenate([T + m * i for i in range(8)])
    G = [(i, j) for i in range(ka) for j in range(kb)]
    Y = np.concatenate([np.c_[uy.embed(a + 2 * np.pi * i / ka, b + 2 * np.pi * j / kb, t), sheet] for i, j in G])
    idx = gy.weld(Y)
    Z = np.zeros((idx.max() + 1, 5))
    Z[idx] = Y
    tri = idx[np.concatenate([Q + len(a) * g for g in range(len(G))])]
    tree = cKDTree(Z)
    ref = lambda sa, sb: np.diag([1, sa, 1, sb]).astype(float)
    mir = gy.rot(np.pi / ka, 0) @ ref(-1, 1)

    def perm(g, swap):
        lab = np.where(swap & (Z[:, 4] > 0), 3 - Z[:, 4], Z[:, 4])
        d, p = tree.query(np.c_[Z[:, :4] @ g.T, lab])
        assert d.max() < 1e-6
        return p
    perms = [perm(gy.rot(2 * np.pi * i / ka, 2 * np.pi * j / kb) @ (mir if s else np.eye(4)) @ ref(sa, sb), bool(s))
             for i, j in G for s in (0, 1) for sa in (1, -1) for sb in (1, -1)]
    return Z[:, :4], Z[:, 4], tri, idx[:m], T, perms, perm(mir, True)


def angle(ka, kb, n=32):
    """sin(theta) along the crossing curve as a function of arg z2 in [0, pi/kb], from a fine mesh of the piece."""
    P, T = uy.piece(ka, kb, n)
    P = P.reshape(-1, 4)
    e, N, h = np.array([-np.sin(np.pi / 2 / ka), np.cos(np.pi / 2 / ka), 0, 0]), gy.normals(P, T), uy.height(P)
    s = P @ e
    t = T[(h[T] > h.min() / 3).all(1) & (s[T] > 0).any(1) & (s[T] <= 0).any(1)]
    d = np.abs(N[t].mean(1) @ e) / np.linalg.norm(N[t].mean(1), axis=1)
    b = np.arctan2(P[t][..., 3], P[t][..., 2]).mean(1)
    o = np.argsort(b)
    return lambda x: np.interp(x, b[o], (2 * d * np.sqrt(1 - d * d))[o])


def crossing(X, base, T, perms, mirror, ka, kb):
    """The bilinear form X(phi, psi) = int_gamma phi_A psi_B sin(theta), symmetrised, as a function of vertex arrays."""
    P, e = X[base], np.array([-np.sin(np.pi / 2 / ka), np.cos(np.pi / 2 / ka), 0, 0])
    s = P @ e
    up = uy.height(P) > uy.height(P).min() / 3                        # the crossing lies on the sheets A, B
    rows, wts, sins = [], [], []
    sine = angle(ka, kb)
    for t in T:
        if not up[t].all() or (s[t] > 0).all() or (s[t] <= 0).all():
            continue
        cut = [(t[i], t[(i + 1) % 3]) for i in range(3) if (s[t[i]] > 0) != (s[t[(i + 1) % 3]] > 0)]
        c = [(i, j, s[i] / (s[i] - s[j])) for i, j in cut]
        q = [P[i] * (1 - x) + P[j] * x for i, j, x in c]
        m = q[0] + q[1]
        rows.append(c), wts.append(np.linalg.norm(q[0] - q[1])), sins.append(sine(np.arctan2(m[3], m[2])))
    c, w = np.array(rows), np.array(wts) * np.array(sins)
    i, j, x = c[..., 0].astype(int), c[..., 1].astype(int), c[..., 2]

    def form(U):
        out = 0
        for g in perms:
            f, h = U[g[base]], U[g[mirror[base]]]
            fa = f[i] * (1 - x)[..., None] + f[j] * x[..., None]      # segment, end, column
            hb = h[i] * (1 - x)[..., None] + h[j] * x[..., None]
            out = out + sum(np.einsum("s,sp,sq->pq", w * c0, fa[:, a], hb[:, b])
                            for a, b, c0 in ((0, 0, 1 / 3), (1, 1, 1 / 3), (0, 1, 1 / 6), (1, 0, 1 / 6)))
        return (out + out.T) / 4                                       # every point of gamma was met twice
    return form, float(np.sum(wts) * len(perms) / 2)


def sampled_T(X, T, phi, points=1500, delta=(0.03, 0.05), raw=False):
    """int |trace-free Hess S_3 phi|^2 by differentiating the kernel at random points of S^3, without the identity.

    Points closer than delta to the surface are left out; the density of T there is taken from the next layer."""
    q = hr._unit(np.einsum("qa,fad->fqd", hr._B, X[T])).reshape(-1, 4)
    wq = (L.fem_area(X, T)[:, None] * hr._W).ravel() * np.einsum("qa,fa->fq", hr._B, phi[T]).ravel()
    x = np.random.default_rng(1).normal(size=(points, 4))
    x /= np.linalg.norm(x, axis=1)[:, None]
    d = cKDTree(q).query(x)[0]
    r = np.linspace(1e-3, np.pi - 1e-3, 200001)
    g = np.cos(2 * r) * (np.pi - r) / (4 * np.pi ** 2 * np.sin(r))
    g1 = np.gradient(g, r)
    k = np.gradient(g1, r) - g1 / np.tan(r)                            # Hess = k (dr^2 - g/3) + trace
    k[0] = k[1]
    v = np.zeros(points)
    for i in np.flatnonzero(d > min(delta)):
        c = np.clip(q @ x[i], -1, 1)
        s = np.sqrt(np.maximum(1 - c * c, 1e-12))
        e = (q - c[:, None] * x[i]) / s[:, None]
        w = wq * np.interp(np.arccos(c), r, k)
        H = (e * w[:, None]).T @ e - w.sum() / 3 * (np.eye(4) - np.outer(x[i], x[i]))
        v[i] = (H * H).sum()
    if raw:
        return d, v
    vol, out = 2 * np.pi ** 2, []
    for lo in delta:
        far, near = d > lo, (d > lo) & (d < 2 * lo)
        s = np.where(far, v, v[near].mean())
        out.append((float(vol * s.mean()), float(vol * s.std() / np.sqrt(points))))
    return out


def study(job):
    ka, kb, n, K = job
    t0 = time.time()
    X, lab, T, base, Tb, perms, mirror = closed(ka, kb, n)
    F = L.fem(X, T)
    lam, U = L.lowest(F["K"], F["M"], K + 1)
    form, length = crossing(X, base, Tb, perms, mirror, ka, kb)
    C = form(U)
    SU = hr.single_layer(X, T, F["A"], U, [0.0, 3.0], np.unique(base), perms)
    MU = F["M"] @ U
    S0, S3 = [(lambda G: (G + G.T) / 2)(MU.T @ V) for V in SU]
    asym = max(float(np.abs(MU.T @ V - (MU.T @ V).T).max() / np.abs(MU.T @ V).max()) for V in SU)
    ov = L.coord_overlap(X, F["M"], U)
    coord = np.sort(np.argsort(-ov)[:4])
    rest = np.setdiff1d(np.arange(1, K + 1), coord)
    R = np.ix_(rest, rest)
    A = (lam[:, None] + lam[None]) * S3 - 2 * S3                       # = T + 2 X, as a form in phi
    w0 = eigh(((lam[:, None] + lam[None]) * S0 - 2 * S0)[1:, 1:], S0[1:, 1:], eigvals_only=True)
    w, V = eigh(A[R], S3[R])
    wt = eigh((A - 2 * C)[R], S3[R], eigvals_only=True)
    i = rest[0]                                                        # the first eigenfunction as a density
    r = np.r_[0, rest]
    M = np.linalg.inv(S3[np.ix_(r, r)])
    cstar = eigh(np.diag(lam[rest] - 2), (M + M.T)[1:, 1:] / 2, eigvals_only=True)[0]
    out = dict(ka=ka, kb=kb, n=n, K=K, V=len(X), genus=2 * ka * kb + 1, lam1=float(lam[1]), gamma=length,
               kappa0=float(w0[0]), kappa_res=float(w[0]), c_star=float(cstar), asym=asym, S3_min=float(np.linalg.eigvalsh(S3[R])[0]),
               first=dict(W=float(S3[i, i]), lhs=float(A[i, i]), X=float(C[i, i]), T=float(A[i, i] - 2 * C[i, i])),
               min_T_over_W=float(wt[0]), T_spec=wt[:4].tolist(), minimiser_X_over_W=float(V[:, 0] @ C[R] @ V[:, 0]),
               seconds=round(time.time() - t0, 1))
    if (ka, kb, n) == (3, 5, 12):
        out["first"]["T_sampled"] = sampled_T(X, T, U[:, i])
    print({k: (round(v, 4) if isinstance(v, float) else v) for k, v in out.items()}, flush=True)
    return out


if __name__ == "__main__":
    ctl = [two_spheres(a) for a in (np.pi / 2, np.pi / 3, 0.5)]
    for c in ctl:
        print({k: round(float(v), 6) for k, v in c.items()}, flush=True)
    lin = [linear_density(*a) for a in ((np.pi / 2, -1), (np.pi / 2, 1), (1.0, -1), (1.0, 0.5), (0.6, -2), (1.0, -1, -2.0),
                                        (0.7, 0.4, 1.5))]
    for c in lin:
        print({k: round(float(v), 6) for k, v in c.items()}, flush=True)
    tori = sum((lawson_torus(*a) for a in ((3, 1), (5, 1), (5, 3), (7, 1), (7, 3), (7, 5), (9, 1), (9, 7))), [])
    print(len(tori), "eigenfunctions of Lawson's tori with lam < 1; largest X:", max(t["X"] for t in tori), flush=True)
    path = gy.OUT / "crossing.json"
    if sys.argv[1:] == ["exact"]:
        old = json.loads(path.read_text())
        old.update(spheres=ctl, linear=lin, tori=tori)
        path.write_text(json.dumps(old, indent=1, default=float) + "\n")
        sys.exit()
    jobs = [tuple(map(int, a.split(","))) for a in sys.argv[1:]] or [(4, 6, 10, 80), (3, 5, 12, 80), (3, 5, 8, 80), (4, 6, 8, 80)]
    with mp.Pool(min(4, len(jobs))) as pool:
        S = pool.map(study, jobs, chunksize=1)
    if len(sys.argv) == 1:
        path.write_text(json.dumps(dict(spheres=ctl, linear=lin, tori=tori, surfaces=S), indent=1, default=float) + "\n")
