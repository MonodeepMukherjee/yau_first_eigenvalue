"""What Reilly's formula sees when a minimal surface in S^3 crosses itself.

Let f = S phi be the layer potential (-Lap - mu)^{-1}(phi dSigma) of hessian_resonance.py, W = <S phi, phi>,
F = int f^2, T = int |trace-free Hess f|^2 off Sigma.  Where sheets A, B cross along a curve gamma at the angle theta,
f has a kink on A along gamma, and the two-sided identity gets an extra term:
    2 <-Lap S phi, phi> - 2 W = T + 2 mu (1 - mu/3) F + 2 X,      X = int_gamma phi_A phi_B sin(theta).
(The kinks give 4 X, the corners of the regions -2 X.)  Without crossings X = 0.  This is checked on two great spheres, and X is computed on the surfaces of unordered_yau.py.

    python3 numerics/crossing_yau.py        writes results_gluing/crossing.json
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
from scipy.integrate import quad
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


def sampled_T(X, T, phi, points=1500, delta=(0.03, 0.05)):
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
    jobs = [tuple(map(int, a.split(","))) for a in sys.argv[1:]] or [(4, 6, 10, 80), (3, 5, 12, 80), (3, 5, 8, 80), (4, 6, 8, 80)]
    with mp.Pool(min(4, len(jobs))) as pool:
        S = pool.map(study, jobs, chunksize=1)
    if len(sys.argv) == 1:
        (gy.OUT / "crossing.json").write_text(json.dumps(dict(spheres=ctl, surfaces=S), indent=1, default=float) + "\n")
