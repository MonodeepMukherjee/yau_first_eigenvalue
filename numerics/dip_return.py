"""Certificates for closed profile curves without a mirror symmetry (B3, O(a)xO(b)xO(c), ...).

The curve is a fixed point of the return map to a plane c . x = 0 through a centre p. Unknowns are
the position angle a on that plane and the direction angle b. With F = (position error, direction
error) after one return:

  existence   interval Newton: x0 - DF(X)^-1 F(x0) lies in the interior of the box X, where DF(X)
              comes from the validated variational equations. So F has exactly one zero in X;
  embedded    the polar angle about p is strictly monotone and the curve crosses c . x = 0 once in
              between, so it winds once around p;
  spectrum    M(mu) is the monodromy matrix of U' = W, W' = -mu U - (log V)' W, with det M = 1.
              |tr M(mu)| < 2 means that no solution is periodic up to a factor, so the Pruefer
              angle never turns by exactly 2 pi: if one solution turns by less (more) than 2 pi,
              all do, and lam_1^inv > mu (< mu). If tr M(mu) > 2, some solution is periodic up to
              a positive factor and turns by a multiple of 2 pi; if another one turns by more than
              pi, that multiple is not 0, and lam_1^inv <= mu. The first case is needed when the
              eigenvalue is double, where tr M only touches 2.
"""
import math
import time

import flint
from flint import arb

import dip_core as D
import dip_hunt as H
import dip_rigorous as R


BOX = 1e-23        # radius of the interval Newton box
REM = 1e-38        # remainder per step: the integrator noise must stay far below BOX


class Dual:
    """v + d1 e1 + d2 e2 with e_i e_j = 0: exact first derivatives of the vector field."""
    __slots__ = ("v", "d")

    def __init__(self, v, d):
        self.v, self.d = v, d

    @staticmethod
    def of(x):
        return x if isinstance(x, Dual) else Dual(x, (0, 0))

    def __add__(self, o):
        o = Dual.of(o)
        return Dual(self.v + o.v, tuple(a + b for a, b in zip(self.d, o.d)))
    __radd__ = __add__

    def __sub__(self, o):
        o = Dual.of(o)
        return Dual(self.v - o.v, tuple(a - b for a, b in zip(self.d, o.d)))

    def __mul__(self, o):
        o = Dual.of(o)
        return Dual(self.v * o.v, tuple(a * o.v + self.v * b for a, b in zip(self.d, o.d)))
    __rmul__ = __mul__

    def __truediv__(self, o):
        o = Dual.of(o)
        q = self.v / o.v
        return Dual(q, tuple((a - q * b) / o.v for a, b in zip(self.d, o.d)))


class Variational:
    """The profile equation for (g, T) with its derivatives in two parameters: 18 components."""

    def __init__(self, field):
        self.f = field

    def __call__(self, y):
        out = self.f([Dual(y[i], (y[6 + i], y[12 + i])) for i in range(6)])
        return [q.v for q in out] + [q.d[0] for q in out] + [q.d[1] for q in out]


class Spectral(R.Field):
    """(g, T), then for each mu: a Pruefer angle and two solutions (U, W)."""

    def __init__(self, roots, mult, mus):
        super().__init__(roots, mult)
        self.mu = [(arb(x), arb(x).sqrt()) for x in mus]

    def __call__(self, y):
        out = super().__call__(y[:6])
        g, T = y[:3], y[3:6]
        a = None
        for r, m in self.r:
            q = sum((T[i] * c for i, c in r[1:]), T[r[0][0]] * r[0][1]) * m \
                / sum((g[i] * c for i, c in r[1:]), g[r[0][0]] * r[0][1])
            a = q if a is None else a + q
        for k, (mu, s) in enumerate(self.mu):
            th, u1, w1, u2, w2 = y[6 + 5 * k:11 + 5 * k]
            sn, cs = th.sin_cos()
            out += [s - a * sn * cs, w1, -mu * u1 - a * w1, w2, -mu * u2 - a * w2]
        return out


class ReturnMap:
    def __init__(self, fam):
        self.fam, self.roots = fam, R.exact_roots(fam)
        self.mult = [int(m) for m in fam.m]
        p = [arb(float(x)) for x in D.critical_point(fam)]
        c = R.cross(p, [arb(0.2), arb(0.33), arb(0.91)])       # exact, so c . p = 0
        q = R.cross(c, p)
        unit = lambda v: [x / R.dot(v, v).sqrt() for x in v]
        self.P, self.C, self.Q = unit(p), unit(c), unit(q)

    def frame(self, a, b):
        """(g, tangent of the plane, T, dT/db) at the parameters (a, b)."""
        (sa, ca), (sb, cb) = a.sin_cos(), b.sin_cos()
        g = [ca * p + sa * q for p, q in zip(self.P, self.Q)]
        e = [ca * q - sa * p for p, q in zip(self.P, self.Q)]
        T = [cb * c + sb * x for c, x in zip(self.C, e)]
        Tb = [cb * x - sb * c for c, x in zip(self.C, e)]
        return g, e, T, Tb, sb

    def landing(self, f, y, length, watch=None):
        """Interval Newton for the crossing time near `length`; gives (state, field, time)."""
        y, steps = R.run(f, y, length, watch)
        d = arb(1e-9)
        fw, bw = R.apriori(f, y, d), R.apriori(R.Reverse(f), y, d)
        if fw is None or bw is None:
            raise ArithmeticError("no window at the return")
        B = [p.union(q) for p, q in zip(fw, bw)]
        slope = R.dot(self.C, B[3:6])
        if not slope > 0:
            raise ArithmeticError("return not transversal")
        dt = -R.dot(self.C, y[:3]) / slope
        if not abs(dt) < d:
            raise ArithmeticError("return outside the window")
        v = f(B)
        return [p + dt * q for p, q in zip(y, v)], dt, B, steps

    def value(self, a, b, T):
        g, e, t, _, _ = self.frame(a, b)
        end, dt, _, _ = self.landing(R.Field(self.roots, self.mult), g + t, T)
        return [R.dot(end[:3], e), R.dot(end[3:6], R.cross(g, t))], dt

    def derivative(self, a, b, T):
        """F and DF over the box (a, b), from the variational equations."""
        g, e, t, tb, sb = self.frame(a, b)
        zero = [arb(0)] * 3
        ta = [-sb * x for x in g]                              # d/da of the start direction
        f = Variational(R.Field(self.roots, self.mult))
        end, _, _, _ = self.landing(f, g + t + e + ta + zero + tb, T)
        v = f(end)
        c = R.cross(g, t)
        ca, cb = [p + q for p, q in zip(R.cross(e, t), R.cross(g, ta))], R.cross(g, tb)
        J = [[None, None], [None, None]]
        for k in range(2):
            dy = end[6 + 6 * k:12 + 6 * k]
            tau = -R.dot(self.C, dy[:3]) / R.dot(self.C, v[:3])      # change of the return time
            dg = [p + tau * q for p, q in zip(dy[:3], v[:3])]
            dT = [p + tau * q for p, q in zip(dy[3:], v[3:6])]
            J[0][k] = R.dot(dg, e) - (R.dot(end[:3], g) if k == 0 else 0)
            J[1][k] = R.dot(dT, c) + R.dot(end[3:6], ca if k == 0 else cb)
        return J


def solve2(J, r):
    det = J[0][0] * J[1][1] - J[0][1] * J[1][0]
    if det.contains(0):
        raise ArithmeticError("the return map may be degenerate")
    return [(J[1][1] * r[0] - J[0][1] * r[1]) / det, (J[0][0] * r[1] - J[1][0] * r[0]) / det]


def candidate(fam):
    """Floating-point embedded closed curve: parameters (a, b), length and eigenvalue."""
    flint.ctx.prec = R.PREC
    m = ReturnMap(fam)
    best = None
    for y, L in H.newton_curves(fam, 8, 5):
        r = H.closed_record(fam, y, L, "newton")
        if r["embedded"] and (best is None or r["separation"] > best[0]["separation"]):
            best = r, y
    if best is None:
        return None
    r, y = best
    H.add_closed_eigenvalue(fam, r)
    f = lambda v: [float(x) for x in v]
    P, C, Q = f(m.P), f(m.C), f(m.Q)
    # the point where the curve crosses the plane upwards on the side found by the search
    ev = D.np.empty((1, 8))
    D.flow(y, 2 * r["L"], fam.roots, fam.m, 1.0, D.TOL, D.np.array([C]), False, 1, 1, ev)
    g, T = ev[0, 2:5], ev[0, 5:8]
    a = math.atan2(g @ Q, g @ P)
    e = D.np.array(Q) * math.cos(a) - D.np.array(P) * math.sin(a)
    return a, math.atan2(T @ e, T @ C), r["L"], r["lam"]


def certify(fam):
    old, R.REM = R.REM, REM
    try:
        return _certify(fam)
    finally:
        R.REM = old


def _certify(fam):
    flint.ctx.prec = R.PREC
    t0 = time.time()
    rec = {"name": f"{fam.name} return map", "kind": fam.kind, "mult": list(fam.mult), "n": fam.n,
           "want": "embedded", "method": "return map", "ok": False}
    try:
        c = candidate(fam)
        if c is None:
            raise ArithmeticError("no floating-point candidate")
        m = ReturnMap(fam)
        a, b, T, lam = arb(c[0]), arb(c[1]), arb(c[2]), c[3]
        J = [[x.mid() for x in row] for row in m.derivative(a, b, T)]
        for _ in range(3):                                     # refinement, not part of the proof
            r, dt = m.value(a, b, T)
            d = solve2(J, r)
            a, b, T = (a - d[0]).mid(), (b - d[1]).mid(), (T + dt).mid()
        r, _ = m.value(a, b, T)
        X = (a + arb(0, BOX), b + arb(0, BOX))
        d = solve2(m.derivative(*X, T), r)
        if not (X[0].contains_interior(a - d[0]) and X[1].contains_interior(b - d[1])):
            raise ArithmeticError("interval Newton does not contract")
        A, B0 = a - d[0], b - d[1]
        rec["newton_box"] = [R.show(A, 22), R.show(B0, 22)]

        # one run over the whole box: shape and spectrum
        g, _, t, _, _ = m.frame(A, B0)
        mus = [arb(lam) * (1 - arb(10) ** -8), arb(lam) * (1 + arb(10) ** -8)]
        f = Spectral(m.roots, m.mult, mus)
        turn = 1 if float(R.dot(m.P, R.cross(g, t)).mid()) > 0 else -1
        phase = [0]                                            # 0: side c.g > 0, 1: side c.g < 0

        def watch(B, k, last):
            if not R.dot(m.P, R.cross(B[:3], B[3:6])) * turn > 0:
                return False
            s, v = R.dot(m.C, B[:3]), R.dot(m.C, B[3:6])
            if k == 0 or last:
                return bool(v > 0) and phase[0] == (0 if k == 0 else 1)
            if phase[0] == 0 and not s > 0:
                if not v < 0:
                    return False
                phase[0] = 1                                   # the only crossing in between
                return True
            return bool(s > 0) if phase[0] == 0 else bool(s < 0) or bool(v < 0)

        y0 = g + t
        for _ in mus:
            y0 = y0 + [arb(0), arb(1), arb(0), arb(0), arb(1)]
        end, dt, win, steps = m.landing(f, y0, T, watch)
        if not (R.dot(m.P, R.cross(win[:3], win[3:6])) * turn > 0 and R.dot(end[:3], g) > 0):
            raise ArithmeticError("end window not certified")
        pi = arb.pi()
        (t1, u1, _, _, z1), (t2, u2, _, _, z2) = end[6:11], end[11:16]
        if not (abs(u1 + z1) < 2 and t1 < 2 * pi):
            raise ArithmeticError("lower bound not certified")
        tr = u2 + z2
        if not ((tr > 2 and t2 > pi) or (abs(tr) < 2 and t2 > 2 * pi)):
            raise ArithmeticError("upper bound not certified")
        n = fam.n
        rec.update(lam_inv=[R.show(x, 12) for x in mus], ratio_lo=float((mus[0] / n).lower()),
                   ratio_hi=float((mus[1] / n).upper()), traces=[R.show(u1 + z1, 12),
                                                                 R.show(u2 + z2, 12)],
                   conclusion="> n" if mus[0] > n else "undecided", steps=steps,
                   period=R.show(T + dt, 18), embedded_certified=True)
        rec["ok"] = rec["conclusion"] == "> n"
    except ArithmeticError as e:
        rec["error"] = str(e)
    rec["seconds"] = round(time.time() - t0, 1)
    return rec
