"""Polyhedral attack on Yau's first eigenvalue conjecture: numerical side.

    python3 numerics/polyhedral_yau.py      # writes results_polyhedral/polyhedral.json (< 1 min)

* `coxeter`      stationary polyhedral surfaces in S^3 from rank-4 reflection groups
* `duoprism`     join of two arbitrary convex polygons (polyhedral Clifford torus)
* `arcs`, `body` O(p+1) x O(q+1)-invariant minimal hypersurfaces, pinching and polar body
* `isoparametric` Alexandrov-Fenchel bound for isoparametric minimal hypersurfaces
* `k6`           stationary net with the two-piece property and lambda_1 < 1
"""
import json
import math
from collections import Counter
from pathlib import Path

import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
from scipy.sparse import coo_matrix, diags
from scipy.sparse.linalg import eigsh

ROOT = Path(__file__).resolve().parent.parent
GROUPS = {"A4": (3, 3, 3), "B4": (4, 3, 3), "F4": (3, 4, 3), "H4": (5, 3, 3)}


# ------------------------------------------------------------------- Coxeter skew polyhedra
def walls(p, q, r):
    """Unit normals of the chamber of the reflection group [p, q, r], as rows."""
    m = np.full((4, 4), 2.0)
    for i, k in enumerate((p, q, r)):
        m[i, i + 1] = m[i + 1, i] = k
    G = -np.cos(np.pi / m)
    np.fill_diagonal(G, 1)
    return np.linalg.cholesky(G)


def coxeter(name, split=((0, 1), (2, 3)), u=None):
    """Surface made of the 2-faces F_ab, a in split[0], b in split[1], of conv(W u).

    Returns vertices, edges (4 types), faces per type, and the weights omega_i = c_i/d_i for
    which the edge net is stationary (d = distances to the walls, G c = d)."""
    N = walls(*GROUPS[name])
    D = np.linalg.inv(N)                       # columns: dual basis (vertices of the chamber)
    if u is None:
        u = (D / np.linalg.norm(D, axis=0)).sum(1)
    u = u / np.linalg.norm(u)
    refl = [np.eye(4) - 2 * np.outer(n, n) for n in N]
    key = lambda x: tuple(np.round(x, 6) + 0.0)
    # group elements act simply transitively: store matrices, right multiplication = edges
    elems, index, nbr = [np.eye(4)], {key(u): 0}, []
    i = 0
    while i < len(elems):
        row = []
        for R in refl:
            g = elems[i] @ R
            k = key(g @ u)
            if k not in index:
                index[k] = len(elems)
                elems.append(g)
            row.append(index[k])
        nbr.append(row)
        i += 1
    V, nbr = np.array(elems) @ u, np.array(nbr)
    d = N @ u
    omega = np.linalg.solve(N @ N.T, d) / d
    faces = {}
    for a in split[0]:
        for b in split[1]:
            seen, out = np.zeros(len(V), bool), []
            for v in range(len(V)):
                if seen[v]:
                    continue
                cyc, w, t = [], v, a
                while True:
                    cyc.append(w)
                    w, t = nbr[w, t], a + b - t
                    if w == v and t == a:
                        break
                seen[cyc] = True
                out.append(cyc)
            faces[a, b] = np.array(out)
    return V, nbr, faces, omega


def vertex_matrix(V, nbr, omega):
    n, cos = len(V), np.einsum("ik,ijk->ij", V, V[nbr])
    A = coo_matrix(((np.tile(omega, n)), (np.repeat(np.arange(n), 4), nbr.ravel())), (n, n)).tocsr()
    return diags((cos * omega).sum(1)) - A


def coxeter_report(name, split):
    V, nbr, faces, omega = coxeter(name, split)
    M = vertex_matrix(V, nbr, omega)
    e = np.array([(v, w) for v in range(len(V)) for w in nbr[v] if v < w])
    sides = Counter()
    for F in faces.values():
        for c in F:
            for x, y in zip(c, np.roll(c, -1)):
                sides[min(x, y), max(x, y)] += 1
    nf = sum(len(F) for F in faces.values())
    chi = len(V) - len(e) + nf
    if len(V) < 1200:
        ev = np.linalg.eigvalsh(M.toarray())[:8]
    else:
        ev = np.sort(eigsh(M, 8, sigma=-0.01 * abs(M).max(), which="LM",
                           return_eigenvectors=False))
        low = eigsh(M, 1, which="SA", return_eigenvectors=False, tol=1e-6)
        ev = np.sort(np.r_[low, ev[ev > low[0] + 1e-3]])[:8]
    return dict(group=name, split=str(split), order=len(V), edges=len(e), faces=nf, chi=chi,
                genus=1 - chi // 2, closed_surface=set(sides.values()) == {2},
                stationary_residual=float(abs(M @ V).max()), lowest_eigenvalues=ev,
                negative=int((ev < -1e-7).sum()), nullity=int((abs(ev) < 1e-7).sum()))


# ------------------------------------------------------------------- general polytope K = P * Q
def polygon(rng, n):
    """Support numbers of a random convex n-gon with normals `a` and the origin inside."""
    while True:
        a = np.sort(rng.uniform(0, 2 * np.pi, n))
        gap = np.diff(np.r_[a, a[0] + 2 * np.pi])
        if gap.max() < np.pi - 0.2 and gap.min() > 0.05:
            h = rng.uniform(0.7, 1.3, n)
            s, c = np.sin(gap), np.cos(gap)
            length = (np.roll(h, -1) - h * c) / s + (np.roll(h, 1) - h * np.roll(c, 1)) \
                / np.roll(s, 1)
            if length.min() > 0.02:
                return a, h, gap, length


def duoprism(rng, n, m):
    """Edge net of conv(P u Q) dual to the duoprism P° x Q°, lifted from vertices of norm r.

    A vertex is (p_j, q_k), p, q the vertices of two convex polygons; the net is balanced by the
    stress of the join. The vertex form in the scaled functions f/|x| is solved for directly."""
    def ring(a, h, gap, length):
        # vertices of the polygon and the lengths of its sides / support numbers
        p = np.array([[np.cos(a), np.sin(a)], [np.cos(np.roll(a, -1)), np.sin(np.roll(a, -1))]])
        A = p.transpose(2, 0, 1)
        return np.linalg.solve(A, np.stack([h, np.roll(h, -1)], 1)[..., None])[..., 0]
    P, Q = ring(*polygon(rng, n)), ring(*polygon(rng, m))
    # positive ring stress: sum_nb w (p_nb - p) = -mu p with the same mu for both polygons
    def stress(P):
        n = len(P)
        cr = lambda x, y: x[:, 0] * y[:, 1] - x[:, 1] * y[:, 0]
        nx = np.roll(P, -1, 0)
        w = 1 / cr(P, nx)                       # w_j on side (j, j+1): Maxwell-Cremona lift
        pv = np.roll(P, 1, 0)
        s = w[:, None] * nx + np.roll(w, 1)[:, None] * pv
        lam = (s * P).sum(1) / (P * P).sum(1)
        assert abs(s - lam[:, None] * P).max() < 1e-9
        return w, lam
    (wp, lp), (wq, lq) = stress(P), stress(Q)
    # 1d areas: the net has form  A_Q(k) * C_P + A_P(j) * C_Q,  A = w_- + w_+ - lam > 0
    ap, aq = wp + np.roll(wp, 1) - lp, wq + np.roll(wq, 1) - lq
    ring_m = lambda w, lam: np.diag(lam) - np.diag(w[:-1], 1) - np.diag(w[:-1], -1) \
        - np.eye(len(w), k=len(w) - 1) * w[-1] - np.eye(len(w), k=1 - len(w)) * w[-1]
    M = np.kron(ring_m(wp, lp), np.diag(aq)) + np.kron(np.diag(ap), ring_m(wq, lq)) \
        + np.kron(np.diag(ap), np.diag(aq))
    X = np.c_[np.repeat(P, m, 0), np.tile(Q, (n, 1))]
    return M, X, ap, aq


def k6(t):
    """Eigenvalues of the vertex form of two orthogonal triangles, omega_1 = omega_2 = 1."""
    J = np.ones((3, 3))
    return np.linalg.eigvalsh(-np.block([[J, t * J], [t * J, J]]))


# ------------------------------------------------------------------- invariant arcs
def rhs(s, y, m1, m2):
    x, T = y[:3], y[3:]
    nu = np.array([x[1] * T[2] - x[2] * T[1], x[2] * T[0] - x[0] * T[2],
                   x[0] * T[1] - x[1] * T[0]])
    return np.r_[T, -x + (m1 * nu[0] / x[0] + m2 * nu[1] / x[1]) * nu]


def shoot(eps, m1, m2, dense=False):
    """Leave the axis x_1 = 0 at (0, sin eps, cos eps) and stop at the equator."""
    k0, h = m2 / np.tan(eps) / (1 + m1), 1e-4 * min(eps, 1)
    x, T = np.array([0, np.sin(eps), np.cos(eps)]), np.array([1.0, 0, 0])
    acc = -x + k0 * np.array([0, np.cos(eps), -np.sin(eps)])
    x1 = x + h * T + h * h / 2 * acc
    x1 /= np.linalg.norm(x1)
    T1 = T + h * acc
    T1 -= T1 @ x1 * x1
    T1 /= np.linalg.norm(T1)
    stop = lambda s, y, *a: y[2]
    stop.terminal, stop.direction = True, -1
    return solve_ivp(rhs, (h, 6), np.r_[x1, T1], args=(m1, m2), rtol=1e-10, atol=1e-12,
                     events=stop, dense_output=dense, method="DOP853")


def arcs(m1, m2, kind, n=60):
    """Closed embedded arcs below the Clifford angle. kind 'mirror': symmetric in x_3, ends on one
    axis (S^{m1+1} x S^{m2}); 'exchange' (m1 = m2): ends on both axes (Hsiang's hyperspheres)."""
    E = np.geomspace(5e-3, 0.98 * np.arctan(np.sqrt(m2 / (1 + m1))), n)

    def g(e):
        y = shoot(e, m1, m2).y[:, -1]
        return y[3] if kind == "mirror" else y[0] - y[1]
    v = [g(e) for e in E]
    return [brentq(g, E[i], E[i + 1], xtol=1e-12) for i in range(n - 1) if v[i] * v[i + 1] < 0]


def body(eps, m1, m2, n_pts=801):
    """Curvatures, pinching functions and generating curves P, Q of the polar body."""
    n, r = m1 + m2 + 1, shoot(eps, m1, m2, True)
    s = np.linspace(r.t[0], r.t[-1], n_pts)
    Y = r.sol(s)
    x, T = Y[:3], Y[3:]
    nu = np.cross(x.T, T.T).T
    c1, c2 = -nu[0] / x[0], nu[1] / x[1]
    k = m2 * c2 - m1 * c1
    f1, f2 = c1 - k, c2 + k
    w = (c1 ** m1 * c2 ** m2) ** (-1 / n)
    mu, eta = w * m1 * f1 / (n * x[0] * c1), w * m2 * f2 / (n * x[1] * c2)
    ds = np.diff(s)
    cum = lambda g: np.r_[0, np.cumsum((g[1:] + g[:-1]) / 2 * ds)]
    p3 = cum(-x[1] * mu)
    p3 -= p3[-1]
    q3 = p3 - w * nu[2]
    # check of P' = mu (0, x3, -x2), Q' = eta (x3, 0, -x1) by finite differences
    sl = slice(20, -20)
    err = max(abs(np.gradient(w * nu[1], s) - mu * x[2])[sl].max(),
              abs(np.gradient(-w * nu[0], s) - eta * x[2])[sl].max(),
              abs(np.gradient(q3, s) + eta * x[0])[sl].max())
    al, be = w * m1 * f1 / n, w * m2 * f2 / n
    t, gw = np.polynomial.legendre.leggauss(24)
    t, gw = (t[:, None] + 1) / 2, gw / 2
    o1, o2, ta = (1 - t) * w * c1, t * w * c2, t * al + (1 - t) * be
    c = math.factorial(m1) * math.factorial(m2) / math.factorial(n)
    S = [w * (gw @ g) / c for g in (o1 ** m1 * o2 ** m2, ta * o1 ** (m1 - 1) * o2 ** m2,
                                    ta * o1 ** m1 * o2 ** (m2 - 1))]
    return dict(s=s, x=x, T=T, c1=c1, c2=c2, kappa=k, f1=f1, f2=f2, P=(w * nu[1], p3),
                Q=(-w * nu[0], q3), stress_error=float(max(abs(z - 1).max() for z in S)),
                derivative_error=float(err), pinch=(c1 * n / (c1 + c2)) - m2)


def isoparametric(g, m1, m2):
    """n / lambda_max of the stress of the hull of the two focal manifolds."""
    n, th = g * (m1 + m2) // 2, np.pi / g
    mult = np.array([m1 if i % 2 == 0 else m2 for i in range(g)])
    t = brentq(lambda t: sum(m / np.tan(t - i * th) for i, m in enumerate(mult)), 1e-9, th - 1e-9)
    lam, s = 1 / np.tan(t - np.arange(g) * th), th - t
    Hp, Hm = 1 - np.tan(t) * lam, 1 + np.tan(s) * lam
    x, w = np.polynomial.legendre.leggauss(40)
    x, w = (x + 1) / 2, w / 2
    E = np.array([[np.prod((y * Hp + (1 - y) * Hm) ** (mult - (np.arange(g) == i)))
                   for i in range(g)] for y in x])
    S = w @ E
    return n, float(S @ mult / S.max())


def pinching_map(m1, m2, n_eps=60, n_s=200):
    """min(kappa + c2, c1 - kappa) up to the equator for all start angles below Clifford."""
    E = np.linspace(0.02, 0.995, n_eps) * np.arctan(np.sqrt(m2 / (1 + m1)))
    out, low = [], np.inf
    for e in E:
        b = body(e, m1, m2, n_s)
        low = min(low, (b["f1"] / (b["c1"] + b["c2"])).min(), (b["f2"] / (b["c1"] + b["c2"])).min())
        out.append(b["pinch"])
    return E, np.array(out), float(low)


def main():
    S1, S2, S3 = ((0, 1), (2, 3)), ((0, 3), (1, 2)), ((0, 2), (1, 3))
    cox = [coxeter_report(g, s) for g, s in
           [(g, s) for g in ("A4", "B4", "F4") for s in (S1, S2)] + [("A4", S3), ("H4", S1)]]
    rng, duo = np.random.default_rng(7), []
    for _ in range(300):
        M, X, *_ = duoprism(rng, *rng.integers(3, 9, 2))
        ev = np.linalg.eigvalsh(M) / abs(M).max()
        duo.append((abs(M @ X).max() / abs(M).max(), (ev < -1e-9).sum(), (abs(ev) < 1e-9).sum()))
    duo = np.array(duo)
    A = []
    for m1, m2, kind in ((1, 1, "mirror"), (2, 1, "mirror"), (1, 2, "mirror"), (2, 2, "mirror"),
                         (1, 1, "exchange"), (2, 2, "exchange")):
        for e in arcs(m1, m2, kind):
            b = body(e, m1, m2)
            A.append(dict(m1=m1, m2=m2, kind=kind, eps=e, min_f1=b["f1"].min(),
                          min_f2=b["f2"].min(), min_c=min(b["c1"].min(), b["c2"].min()),
                          stress_error=b["stress_error"], derivative_error=b["derivative_error"]))
    iso = [dict(g=g, m1=a, m2=b, n=isoparametric(g, a, b)[0], bound=isoparametric(g, a, b)[1])
           for g, a, b in ((2, 1, 1), (2, 1, 2), (2, 2, 3), (3, 1, 1), (3, 2, 2), (3, 4, 4),
                           (3, 8, 8), (4, 1, 1), (4, 1, 2), (4, 2, 2), (4, 1, 5), (4, 4, 5),
                           (4, 3, 4), (6, 1, 1), (6, 2, 2))]
    out = dict(coxeter=cox, duoprism=dict(samples=len(duo), max_residual=duo[:, 0].max(),
                                          index=sorted(set(duo[:, 1].astype(int).tolist())),
                                          nullity=sorted(set(duo[:, 2].astype(int).tolist()))),
               k6={str(t): k6(t) for t in (0.5, 0.9, 1.0, 1.1)}, arcs=A, isoparametric=iso,
               pinching={f"{a},{b}": pinching_map(a, b, 25)[2]
                         for a, b in ((1, 1), (2, 1), (1, 2), (3, 3))})
    f = ROOT / "results_polyhedral" / "polyhedral.json"
    f.parent.mkdir(exist_ok=True)
    f.write_text(json.dumps(out, indent=1, default=lambda o: o.tolist()) + "\n")
    return out


if __name__ == "__main__":
    r = main()
    for c in r["coxeter"]:
        print({k: (np.round(v, 6).tolist() if k == "lowest_eigenvalues" else v)
               for k, v in c.items()})
    for k in ("duoprism", "k6", "pinching"):
        print(k, r[k])
    for a in r["arcs"] + r["isoparametric"]:
        print(a)
