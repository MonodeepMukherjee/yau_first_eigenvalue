"""lambda_1 of O(k1) x O(k2)-invariant minimal hypersurfaces of S^{k1+k2}, n = k1 + k2 - 1.

x = (r1 xi, r2 eta, z) with xi, eta unit vectors; the profile curve (r1, r2, z)(s) lies in a
quarter of S^2.  With m_i = k_i - 1, unit tangent T and normal nu it satisfies
    T' = -gamma + kappa nu,   kappa = m1 nu1/r1 + m2 nu2/r2,
and an eigenfunction U(s) Y_l1(xi) Y_l2(eta) of -Lap solves, with V = r1^m1 r2^m2,
    -(V U')'/V + (mu1/r1^2 + mu2/r2^2) U = lam U,   mu_i = l_i (l_i + m_i - 1).
Claims tested (see results_cohom1/COHOMOGENEITY_ONE_REPORT.md):
  arcs   (ends on r1 r2 = 0): if z changes sign j times, exactly j - 1 invariant eigenvalues lie
         in (0, n), and every other sector starts at n or above; so lam_1 = n iff j = 1;
  closed curves symmetric under z -> -z that cross the cone m2 r1^2 = m1 r2^2 once in z > 0:
         lam_1 = n, and Perdomo's criterion w'(T) > 0 holds (see period_derivative).
Curves are found by shooting.  Reflections and, for k1 = k2, the half-turn about r1 = r2, z = 0
extend a piece to the whole curve:
  P: passes through r1 = r2, z = 0      -> S^n (Hsiang's hyperspheres when embedded)
  E: meets z = 0 orthogonally           -> S^{k1-1} x S^{k2}
  D: meets r1 = r2 orthogonally         -> S^n (immersed in all cases found)
  A: two pieces from r2 = 0 and r1 = 0 matched on z = 0   -> S^n, any k1, k2
  T: from z = 0 to z = 0, orthogonally  -> S^{k1-1} x S^{k2-1} x S^1 (Carlotto-Schulz)
Usage: python3 numerics/cohomogeneity_one.py    (about half a minute on 4 cores)
"""
import os
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import json
import pathlib
from multiprocessing import Pool

import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq, root
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import eigsh

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = ROOT / "results_cohom1"
SWAP, FLIP = np.array([[0, 1, 0], [1, 0, 0], [0, 0, 1.0]]), np.diag([1, 1, -1.0])
EPS = 1e-5


# --------------------------------------------------------------------------- profile curves
def rhs(m):
    def f(_, y):
        a, b, c, p, q, r = y
        n0, n1, n2 = b * r - c * q, c * p - a * r, a * q - b * p
        k = m[0] * n0 / a + m[1] * n1 / b
        return [p, q, r, k * n0 - a, k * n1 - b, k * n2 - c]
    return f


def side_start(m, a, j):
    """Leave the side r_j = 0 (j = 0, 1) orthogonally at z = sin a; second-order series."""
    g, T = np.zeros(3), np.zeros(3)
    g[1 - j], g[2], T[j] = np.cos(a), np.sin(a), 1
    nu = np.cross(g, T)
    acc = -g + m[1 - j] * nu[1 - j] / g[1 - j] / (1 + m[j]) * nu
    e = EPS * np.cos(a)  # the curve bends on the scale cos a near the pole
    return np.r_[g + e * T + e ** 2 / 2 * acc, T + e * acc]


def flow(m, y0, event, count, smax=20.0):
    """Integrate until the count-th zero of event; None if a side is hit first."""
    ev = lambda s, y: event(y)  # noqa: E731
    ev.terminal = count
    side = lambda s, y: min(y[0], y[1]) - 1e-9  # noqa: E731
    side.terminal, side.direction = True, -1
    sol = solve_ivp(rhs(m), [0, smax], y0, method="DOP853", rtol=1e-11, atol=1e-13,
                    events=[ev, side], dense_output=True)
    return sol if len(sol.t_events[0]) >= count else None


class Curve:
    """A(s) on [0, sA], then R B(L - s) on [sA, L]; caps of length EPS cos a are cut off."""

    def __init__(self, m, kind, A, B, R, closed=False):
        self.m, self.kind, self.A, self.B, self.R, self.closed = m, kind, A, B, R, closed
        self.sA, self.sB = A.t[-1], B.t[-1]
        self.L = self.sA + self.sB
        self.nodes = np.unique(np.r_[A.t, self.L - B.t[::-1]].round(13))

    def __call__(self, s):
        s = np.atleast_1d(s)
        out, k = np.empty((6, len(s))), s <= self.sA
        if k.any():
            out[:, k] = self.A.sol(s[k])
        if not k.all():
            y = self.B.sol(self.L - s[~k])
            out[:3, ~k], out[3:, ~k] = self.R @ y[:3], -self.R @ y[3:]
        return out

    def points(self, n=1500):
        return self(np.linspace(0, self.L, n))[:3].T

    def neck(self):
        """Least local minimum of r1, r2 in the interior; about 0 if the curve meets a side."""
        out = [1.0]
        for q in self(self.nodes)[:2]:
            out += list(q[1:-1][(q[1:-1] < q[:-2]) & (q[1:-1] < q[2:])])
        return min(out)


def zeros_of(g, xs):
    """Roots of g between consecutive samples (nan = no value); skips jumps."""
    v, out = np.array([g(x) for x in xs]), []
    for i in np.where(v[:-1] * v[1:] < 0)[0]:
        try:
            x = brentq(g, xs[i], xs[i + 1], xtol=1e-14, rtol=1e-14)
        except ValueError:  # the curve runs into a side in between: a jump, not a root
            continue
        if abs(g(x)) < 1e-6:
            out.append(x)
    return out


Z, DIAG = (lambda y: y[2]), (lambda y: y[0] - y[1])  # noqa: E731


def find_arcs(m, kind, count, ts):
    """Arcs from r2 = 0 at height a = pi/2 - exp(-t), closed up by a symmetry of the quarter."""
    event = DIAG if kind == "D" else Z

    def piece(t):
        return flow(m, side_start(m, np.pi / 2 - np.exp(-t), 1), event, count)

    def g(t):
        sol = piece(t)
        if sol is None:
            return np.nan
        y = sol.y[:, -1]
        if kind == "P":
            return y[0] - y[1]
        # tangent component along the mirror z = 0 or r1 = r2
        tan = np.array([-y[1], y[0], 0]) if kind == "E" else np.array([-y[2], -y[2], 2 * y[0]])
        return y[3:] @ tan / np.linalg.norm(tan)
    R = dict(P=FLIP @ SWAP, E=FLIP, D=SWAP)[kind]
    return [Curve(m, kind, *([piece(t)] * 2), R) for t in zeros_of(g, ts)]


def find_matched(m, ts):
    """Hyperspheres for any (m1, m2) crossing z = 0 once: match (angle, direction) on z = 0."""
    def end(j, t, sgn):
        sol = flow(m, side_start(m, sgn * (np.pi / 2 - np.exp(-t)), j), Z, 1)
        y = sol.y[:, -1]
        return sol, np.array([np.arctan2(y[1], y[0]), np.arctan2(y[4] * y[0] - y[3] * y[1], -sgn
                                                                 * y[5])])
    a, b = (np.array([end(j, t, s)[1] for t in ts]) for j, s in ((1, 1), (0, -1)))
    b[:, 1] *= -1  # the second piece is traversed backwards
    out = []
    for i in range(len(ts) - 1):
        for k in range(len(ts) - 1):
            M = np.c_[a[i + 1] - a[i], b[k] - b[k + 1]]
            if abs(np.linalg.det(M)) < 1e-16:
                continue
            x = np.linalg.solve(M, b[k] - a[i])
            if (x < 0).any() or (x > 1).any():
                continue
            h = ts[1] - ts[0]
            r = root(lambda p: end(1, p[0], 1)[1] - end(0, p[1], -1)[1] * [1, -1],
                     [ts[i] + x[0] * h, ts[k] + x[1] * h], tol=1e-13)
            if np.abs(r.fun).max() < 1e-8 and all(np.abs(r.x - q).max() > 1e-6 for q, _ in out):
                A, B = end(1, r.x[0], 1)[0], end(0, r.x[1], -1)[0]
                out.append((r.x, Curve(m, "A", A, B, np.eye(3))))
    return [c for _, c in out]


def find_tori(m, bs):
    """Closed curves from (cos b, sin b, 0), upwards, back to z = 0 orthogonally."""
    def piece(b):
        y0 = np.array([np.cos(b), np.sin(b), 0, 0, 0, 1.0])
        k = m[1] / np.tan(b) - m[0] * np.tan(b)  # first step: leave the event surface z = 0
        nu = np.array([np.sin(b), -np.cos(b), 0])
        acc = np.r_[y0[3:], -y0[:3] - k * nu]
        h = 1e-7
        y0 = y0 + h * acc
        return flow(m, y0, Z, 1)

    def g(b):
        sol = piece(b)
        if sol is None:
            return np.nan
        y = sol.y[:, -1]
        return y[4] * y[0] - y[3] * y[1]
    out = []
    for b in zeros_of(g, bs):
        A = piece(b)
        c = Curve(m, "T", A, A, FLIP, closed=True)
        if A.t[-1] > 1e-3 and all(abs(c.L - q.L) > 1e-6 for q in out):  # both ends give the curve
            out.append(c)
    return out


# --------------------------------------------------------------------------- spectrum
XG, WG = np.polynomial.legendre.leggauss(8)
XG, WG = (XG + 1) / 2, WG / 2
_n = np.array([0, 1 / 3, 2 / 3, 1])
_C = np.linalg.inv(np.vander(_n, 4, increasing=True))  # cubic Lagrange basis on [0, 1]
PHI = np.vander(XG, 4, increasing=True) @ _C
DPHI = np.c_[np.zeros_like(XG), np.ones_like(XG), 2 * XG, 3 * XG ** 2] @ _C


def spectrum(c, l=(0, 0), nev=6, hmax=None):
    """Lowest eigenvalues in the sector l, cubic elements; also (s, U) at the element nodes."""
    hmax = hmax or min(0.02, c.L / 200)
    x = np.unique(np.concatenate([np.linspace(p, q, 2 + int((q - p) / hmax))
                                  for p, q in zip(c.nodes[:-1], c.nodes[1:]) if q - p > 1e-9]))
    x = x[np.r_[True, np.diff(x) > 1e-9]]
    h, ne = np.diff(x), len(x) - 1
    r = c((x[:-1, None] + h[:, None] * XG).ravel()).reshape(6, ne, -1)[:2]
    V = r[0] ** c.m[0] * r[1] ** c.m[1]
    V = V / V.max()
    mu = [q * (q + p - 1) for q, p in zip(l, c.m)]
    pot = V * (mu[0] / r[0] ** 2 + mu[1] / r[1] ** 2)
    K = np.einsum("eg,g,gi,gj,e->eij", V, WG, DPHI, DPHI, 1 / h)
    K += np.einsum("eg,g,gi,gj,e->eij", pot, WG, PHI, PHI, h)
    M = np.einsum("eg,g,gi,gj,e->eij", V, WG, PHI, PHI, h)
    dof = 3 * np.arange(ne)[:, None] + np.arange(4)
    nd = 3 * ne + 1
    if c.closed:
        dof, nd = dof % (3 * ne), 3 * ne
    i, j = np.repeat(dof, 4, 1).ravel(), np.tile(dof, 4).ravel()
    K, M = (coo_matrix((q.ravel(), (i, j)), (nd, nd)).tocsc() for q in (K, M))
    keep = np.arange(nd)
    if not c.closed and any(l):  # U = 0 where the sphere carrying a harmonic collapses
        ends = c(np.array([0, c.L]))[:2]
        keep = keep[[not ((k == 0 and any(l[q] and ends[q, 0] < 1e-3 for q in (0, 1)))
                          or (k == nd - 1 and any(l[q] and ends[q, 1] < 1e-3 for q in (0, 1))))
                     for k in keep]]
    w, U = eigsh(K[np.ix_(keep, keep)], nev, M[np.ix_(keep, keep)], sigma=-0.5, which="LM")
    o = np.argsort(w)
    full = np.zeros((nd, nev))
    full[keep] = U[:, o]
    return w[o], x, np.r_[full, full[:1]][::3][:ne + 1]


def period_derivative(c):
    """w'(T) on a closed curve of length T, where (V w')' + n V w = 0 and w = 1, w' = 0 at s = 0
    on the mirror z = 0.  Perdomo's criterion: lam_1 = n iff w'(T) > 0 (if z has two zeros)."""
    def f(s, w):
        y = c(s)[:, 0]
        dlogV = c.m[0] * y[3] / y[0] + c.m[1] * y[4] / y[1]
        return [w[1], -dlogV * w[1] - (1 + sum(c.m)) * w[0]]
    return float(solve_ivp(f, [0, c.L], [1, 0], rtol=1e-9, atol=1e-11,
                           max_step=c.L / 200).y[1, -1])


# --------------------------------------------------------------------------- geometry checks
def sign_changes(v, closed=False):
    s = np.sign(v[np.abs(v) > 1e-9])
    return int((s[1:] != s[:-1]).sum()) + int(closed and s[0] != s[-1])


def embedded(c, n=1400):
    """No self-crossing of the profile polyline, in the stereographic projection from -(1,1,0)."""
    P = c.points(n)
    d = 1 + (P[:, 0] + P[:, 1]) / np.sqrt(2)
    Q = np.c_[(P[:, 0] - P[:, 1]) / np.sqrt(2), P[:, 2]] / d[:, None]
    a, b = Q[:-1], Q[1:]

    def side(p, q, r):
        return (q[..., 0] - p[..., 0]) * (r[..., 1] - p[..., 1]) - (
            q[..., 1] - p[..., 1]) * (r[..., 0] - p[..., 0])
    A, B, C, D = a[:, None], b[:, None], a[None], b[None]
    X = (side(A, B, C) * side(A, B, D) < 0) & (side(C, D, A) * side(C, D, B) < 0)
    i, j = np.where(np.triu(X, 2))
    return not (len(i) > 0 and not (c.closed and ((i == 0) & (j == len(a) - 1)).all()))


def analyse(c):
    m, n = c.m, 1 + sum(c.m)
    s = np.linspace(0, c.L, 6001)
    y = c(s)
    cone = np.sqrt(m[1]) * y[0] - np.sqrt(m[0]) * y[1]
    lam, x, U = spectrum(c)
    sect = {f"{l[0]},{l[1]}": float(spectrum(c, l, 2)[0][0])
            for l in ((1, 0), (0, 1), (1, 1), (2, 0), (0, 2))}
    pos = lam[lam > 1e-6]
    tol = 1e-5 * n
    below = pos[pos < n - tol]
    # section principle: an eigenfunction with lam < n changes sign on z = 0
    zc = c(x)[2]
    k = np.where(zc[:-1] * zc[1:] < 0)[0]
    if c.closed:  # closed curves start on z = 0
        k = np.r_[0, np.searchsorted(x, c.sA) - 1]
    sec = [bool(U[k, 1 + i].min() < 0 < U[k, 1 + i].max()) for i in range(len(below))]
    first = min(pos[0], *sect.values())
    return dict(k=[q + 1 for q in m], n=n, kind=c.kind, length=float(c.L),
                start=c(np.array([0.0]))[:3, 0].tolist(), embedded=embedded(c),
                z_sign_changes=sign_changes(y[2], c.closed),
                cone_sign_changes=sign_changes(cone, c.closed), lambda1=float(first),
                invariant=pos.tolist(), sectors=sect, below_n=len(below),
                multiplicity_n=int((np.abs(pos - n) < tol).sum()
                                   + sum((abs(sect[q] - n) < tol) * d for q, d in
                                         (("1,0", m[0] + 1), ("0,1", m[1] + 1)))),
                period_derivative=period_derivative(c) if c.closed else None,
                changes_sign_on_section=sec)


def job(a):
    what, m, arg = a
    if what == "T":
        cs = find_tori(m, arg)
    elif what == "A":
        cs = find_matched(m, arg)
    else:
        cs = find_arcs(m, what[0], int(what[1]), arg)
    # a curve that meets a side in between is a shorter arc run back and forth (necks of the
    # genuine curves are above 1e-2, those of the retraced arcs below 1e-6)
    return [analyse(c) for c in cs if c.neck() > 1e-4]


def theta0(m):
    return np.arctan(np.sqrt(m[1] / m[0]))  # angle of the cone m2 r1^2 = m1 r2^2


def torus_range(m):
    """Starting angles below the cone; for large m the curve closes up on it like m^{-1/2}."""
    return theta0(m) - np.minimum(0.75, 2.5 / np.sqrt(sum(m))) * np.linspace(0.02, 1, 40)


TS = np.arange(-0.4, 6.6, 0.1)  # start at height z0 = cos(exp(-t)), from 0.08 upwards
JOBS = ([("P1", (1, 1), TS), ("P2", (1, 1), TS[:35]), ("E1", (1, 1), TS[:30]),
         ("E2", (1, 1), TS[:35]), ("D3", (1, 1), TS[:35]), ("D4", (1, 1), TS[:35]),
         ("P1", (2, 2), TS[:55]), ("P2", (2, 2), TS[:35]), ("E2", (2, 2), TS[:35]),
         ("D3", (2, 2), TS[:35]), ("A", (1, 2), TS[:50]), ("A", (2, 3), TS[:45]),
         ("P1", (3, 3), TS), ("A", (3, 3), TS[:45]), ("A", (3, 4), TS[:45])]
        + [("T", m, torus_range(m)) for m in
           ((1, 1), (2, 2), (3, 3), (9, 9), (99, 99), (1, 2), (1, 3), (2, 5))])

if __name__ == "__main__":
    OUT.mkdir(exist_ok=True)
    with Pool(4) as pool:
        found = pool.map(job, JOBS, chunksize=1)
    recs = [r for q in found for r in q]
    for (what, m, _), q in zip(JOBS, found):
        if not q:
            print(f"{what} k={[i + 1 for i in m]}: no curve besides the equator")
    for r in recs:
        print(f"{r['kind']} k={r['k']} n={r['n']:3d} L={r['length']:.5f} z0={r['start'][2]:.5f} "
              f"emb={r['embedded']!s:5} z#={r['z_sign_changes']} cone#={r['cone_sign_changes']} "
              f"lam1={r['lambda1']:.7f} below={r['below_n']} mult={r['multiplicity_n']} "
              f"w'(T)={r['period_derivative'] or np.nan:.4f} "
              f"inv={np.round(r['invariant'][:3], 5)} "
              f"sect={np.round(list(r['sectors'].values()), 4)} sec={r['changes_sign_on_section']}")
    (OUT / "cohomogeneity_one.json").write_text(json.dumps(recs))
