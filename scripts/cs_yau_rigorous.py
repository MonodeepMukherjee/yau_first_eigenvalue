"""Rigorous (interval) certificate of Perdomo's Yau criterion for Carlotto-Schulz hypertori.

Stage A of docs/TARGET_CARLOTTO_SCHULZ.md. Validated integration by the interval Taylor
series method (Moore): a priori enclosure by Picard iteration, then a Taylor polynomial of
order N with Lagrange remainder evaluated on the enclosure.

Trust base: IEEE-754 + - * / (outward-rounded here with nextafter), and libm sin/cos
assumed accurate to < 2 ulp (each result is widened by 4 ulp).

Certificate for a given n (all steps rigorous):
  1. Shooting bracket: for r0 = ra and r0 = rb the profile from (r0, pi/4, -pi/2) reaches
     r = pi/2 with sin(alpha) of opposite signs, so some r0* in [ra, rb] closes the curve.
  2. Interval run with r0 in [ra, rb]: first crossing time t* in [t1, t2] and the
     crossing state (pi/2, theta*, alpha*=0) with theta* in Theta0, for EVERY such root.
  3. Profile + Yau ODE from (pi/2, Theta0, 0, z=1, z'=0) over [0, 4 t*]: enclosure of
     z' on the whole window of possible end times. Positive => criterion holds.
Cited, not checked here: Perdomo's reduction (lambda_1 = 2n-1 iff z'(T) > 0 from data at
T/4), the period T = 4 t*, and that the Carlotto-Schulz profile is the root in [ra, rb].

Usage: python3 scripts/cs_yau_rigorous.py [n] [r0_guess]
"""
import math
import sys
from math import inf, nextafter


def _dn(x, k=1):
    for _ in range(k):
        x = nextafter(x, -inf)
    return x


def _up(x, k=1):
    for _ in range(k):
        x = nextafter(x, inf)
    return x


class TM:  # forward declaration; redefined below
    pass


class I:
    """Closed interval [lo, hi] with outward rounding."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        self.lo = float(lo)
        self.hi = float(lo if hi is None else hi)
        if not self.lo <= self.hi:
            raise ValueError(f"bad interval [{self.lo}, {self.hi}]")

    @staticmethod
    def of(x):
        return x if isinstance(x, I) else I(x)

    def __add__(s, o):
        if isinstance(o, TM):
            return NotImplemented
        o = I.of(o)
        return I(_dn(s.lo + o.lo), _up(s.hi + o.hi))
    __radd__ = __add__

    def __neg__(s):
        return I(-s.hi, -s.lo)

    def __sub__(s, o):
        if isinstance(o, TM):
            return NotImplemented
        return s + (-I.of(o))

    def __rsub__(s, o):
        return I.of(o) - s

    def __mul__(s, o):
        if isinstance(o, TM):
            return NotImplemented
        o = I.of(o)
        p = (s.lo * o.lo, s.lo * o.hi, s.hi * o.lo, s.hi * o.hi)
        return I(_dn(min(p)), _up(max(p)))
    __rmul__ = __mul__

    def __truediv__(s, o):
        if isinstance(o, TM):
            return NotImplemented
        o = I.of(o)
        if o.lo <= 0 <= o.hi:
            raise ZeroDivisionError(f"divide by interval containing 0: {o}")
        q = (s.lo / o.lo, s.lo / o.hi, s.hi / o.lo, s.hi / o.hi)
        return I(_dn(min(q)), _up(max(q)))

    def contains(s, o):
        return s.lo <= o.lo and o.hi <= s.hi

    def hull(s, o):
        return I(min(s.lo, o.lo), max(s.hi, o.hi))

    def inflate(s, rel, ab):
        w = (s.hi - s.lo) * rel + ab * (1 + abs(s.lo) + abs(s.hi))
        return I(_dn(s.lo - w), _up(s.hi + w))

    @property
    def mid(s):
        return 0.5 * (s.lo + s.hi)

    @property
    def wid(s):
        return s.hi - s.lo

    def __repr__(s):
        return f"[{s.lo:.15g}, {s.hi:.15g}]"


PI = I(math.pi, _up(math.pi))  # math.pi < pi < next float
HALF_PI = PI * 0.5


def isin(x):
    if isinstance(x, TM):
        return x.sincos()[0]
    if x.wid > 6.0:
        return I(-1, 1)
    a, b = math.sin(x.lo), math.sin(x.hi)
    lo, hi = _dn(min(a, b), 4), _up(max(a, b), 4)
    k0 = math.floor(x.lo / (2 * math.pi)) - 2
    for k in range(k0, k0 + 5):
        top = PI * (0.5 + 2 * k)
        bot = PI * (-0.5 + 2 * k)
        if top.hi >= x.lo and top.lo <= x.hi:
            hi = 1.0
        if bot.hi >= x.lo and bot.lo <= x.hi:
            lo = -1.0
    return I(max(lo, -1.0), min(hi, 1.0))


def icos(x):
    if isinstance(x, TM):
        return x.sincos()[1]
    return isin(x + HALF_PI)


# ---------- univariate Taylor models: P(delta) + R, delta in [-1, 1] ----------
def _rerr(x):
    """Bound on the rounding error of one float operation with result x."""
    return abs(x) * 2.3e-16 + 1e-300


_EVEN, _ODD = I(0, 1), I(-1, 1)


def _ipow(x, k):
    acc = I(1)
    for _ in range(k):
        acc = acc * x
    return acc


class TM:
    """Taylor model in one parameter delta in [-1, 1]: sum c_k delta^k + R.

    Coefficients are floats; every rounding and truncation error goes into the
    interval remainder R, so the model always encloses the true function.
    """
    D = 4
    __slots__ = ("c", "R")

    def __init__(s, c, R):
        s.c = (list(c) + [0.0] * (TM.D + 1))[:TM.D + 1]
        s.R = R

    @staticmethod
    def from_interval(x):
        m = x.mid
        r = 0.5 * (x.hi - x.lo)
        e = _rerr(m) + _rerr(r) + _rerr(x.hi) + _rerr(x.lo)
        return TM([m, r], I(-e, e))  # m + r*delta covers [lo, hi] up to e

    def poly_range(s):
        acc = I(s.c[0])
        for k in range(1, TM.D + 1):
            if s.c[k]:
                acc = acc + I(s.c[k]) * (_ODD if k % 2 else _EVEN)
        return acc

    def bound(s):
        return s.poly_range() + s.R

    lo = property(lambda s: s.bound().lo)
    hi = property(lambda s: s.bound().hi)
    mid = property(lambda s: s.bound().mid)
    wid = property(lambda s: s.bound().wid)

    def __repr__(s):
        return f"TM{s.bound()}"

    def __add__(s, o):
        if isinstance(o, TM):
            c = [a + b for a, b in zip(s.c, o.c)]
            E = sum(_rerr(x) for x in c)
            return TM(c, s.R + o.R + I(-E, E))
        o = I.of(o)
        m = o.mid
        c = list(s.c)
        c[0] = c[0] + m
        E = _rerr(c[0])
        return TM(c, s.R + (o - m) + I(-E, E))
    __radd__ = __add__

    def __neg__(s):
        return TM([-x for x in s.c], -s.R)

    def __sub__(s, o):
        return s + (-o if isinstance(o, TM) else -I.of(o))

    def __rsub__(s, o):
        return (-s) + o

    def __mul__(s, o):
        D = TM.D
        if isinstance(o, TM):
            p = [0.0] * (2 * D + 1)
            A = [0.0] * (2 * D + 1)
            for i, a in enumerate(s.c):
                if not a:
                    continue
                for j, b in enumerate(o.c):
                    p[i + j] += a * b
                    A[i + j] += abs(a * b)
            g = (2 * D + 4) * 1.2e-16
            E = sum(g * A[k] for k in range(D + 1)) * 1.01 + 1e-300
            R = I(-E, E)
            for k in range(D + 1, 2 * D + 1):
                if p[k] or A[k]:
                    ek = g * A[k] * 1.01
                    R = R + (I(p[k]) + I(-ek, ek)) * (_ODD if k % 2 else _EVEN)
            R = R + s.poly_range() * o.R + o.poly_range() * s.R + s.R * o.R
            return TM(p[:D + 1], R)
        o = I.of(o)
        m = o.mid
        c = [x * m for x in s.c]
        E = sum(_rerr(x) for x in c)
        return TM(c, s.R * o + s.poly_range() * (o - m) + I(-E, E))
    __rmul__ = __mul__

    def __truediv__(s, o):
        if isinstance(o, TM):
            return s * o.recip()
        return s * (I(1) / I.of(o))

    def __rtruediv__(s, o):
        return s.recip() * I.of(o)

    def _series(s, coeffs, rem):
        """sum coeffs[k] * h^k + rem, with h = s - c0 (Horner in TM arithmetic)."""
        h = s - s.c[0]
        acc = TM([0.0], I(0)) + coeffs[-1]
        for a in reversed(coeffs[:-1]):
            acc = acc * h + a
        return acc + rem

    def recip(s):
        D, c = TM.D, I(s.c[0])
        H = (s - s.c[0]).bound()
        X = c + H
        if X.lo <= 0 <= X.hi:
            raise ZeroDivisionError("TM reciprocal of a range containing 0")
        ci = I(1) / c
        coeffs = [_ipow(ci, k + 1) * (-1) ** k for k in range(D + 1)]
        rem = _ipow(H, D + 1) / _ipow(X, D + 2) * (-1) ** (D + 1)
        return s._series(coeffs, rem)

    def sincos(s):
        D, c = TM.D, I(s.c[0])
        H = (s - s.c[0]).bound()
        sc, cc = isin(c), icos(c)
        ds = [sc, cc, -sc, -cc]
        dc = [cc, -sc, -cc, sc]
        fact = [I(math.factorial(k)) for k in range(D + 2)]
        mag = max(abs(H.lo), abs(H.hi))
        hb = _ipow(I(0, mag), D + 1).hi
        rem = I(-hb, hb) / fact[D + 1]
        sin_t = s._series([ds[k % 4] / fact[k] for k in range(D + 1)], rem)
        cos_t = s._series([dc[k % 4] / fact[k] for k in range(D + 1)], rem)
        return sin_t, cos_t


def bnd(x):
    return x.bound() if isinstance(x, TM) else x


# ---------- truncated power series with interval coefficients ----------
ZERO = I(0)


def s_add(a, b):
    return [x + y for x, y in zip(a, b)]


def s_sub(a, b):
    return [x - y for x, y in zip(a, b)]


def s_scal(a, c):
    return [x * c for x in a]


def s_mul(a, b):
    L = min(len(a), len(b))
    out = []
    for k in range(L):
        acc = ZERO
        for j in range(k + 1):
            acc = acc + a[j] * b[k - j]
        out.append(acc)
    return out


def s_div(a, b):
    c = []
    for k in range(min(len(a), len(b))):
        acc = a[k]
        for j in range(1, k + 1):
            acc = acc - b[j] * c[k - j]
        c.append(acc / b[0])
    return c


def s_sincos(u):
    s, c = [isin(u[0])], [icos(u[0])]
    for k in range(1, len(u)):
        ss, cc = ZERO, ZERO
        for j in range(1, k + 1):
            ss = ss + (u[j] * j) * c[k - j]
            cc = cc + (u[j] * j) * s[k - j]
        s.append(ss / k)
        c.append(-cc / k)
    return s, c


def field(y, n):
    """Series of the vector field; y = [r, th, a] or [r, th, a, z, w]."""
    r, th, a = y[:3]
    sr, cr = s_sincos(r)
    sa, ca = s_sincos(a)
    s2, c2 = s_sincos(s_scal(th, 2))
    cot2 = s_div(c2, s2)
    cotr = s_div(cr, sr)
    da = s_sub(s_scal(s_div(s_mul(ca, cot2), sr), 2 * n - 2),
               s_scal(s_mul(sa, cotr), 2 * n - 1))
    out = [ca, s_div(sa, sr), da]
    if len(y) == 5:
        z, w = y[3], y[4]
        dlog = s_add(s_scal(s_mul(ca, cotr), 4), s_scal(s_div(s_mul(sa, cot2), sr), 4))
        dw = s_sub(s_scal(s_mul(dlog, w), -(n - 1) / 2), s_scal(z, 2 * n - 1))
        out += [w, dw]
    return out


def taylor(y0, n, N):
    ys = [[v] for v in y0]
    for k in range(N):
        fs = field(ys, n)
        for i, f in enumerate(fs):
            ys[i].append(f[k] / (k + 1))
    return ys


# ---------- validated step ----------
def apriori(Y, h, n):
    """Box B containing the solution on [0, h] from any point of Y, or None."""
    Y = [bnd(y) for y in Y]
    H = I(0, h)
    f0 = [f[0] for f in field([[v] for v in Y], n)]
    B = [y.hull(y + H * f).inflate(0.2, 1e-13) for y, f in zip(Y, f0)]
    for _ in range(8):
        try:
            fB = [f[0] for f in field([[v] for v in B], n)]
        except ZeroDivisionError:
            return None
        Bn = [y + H * f for y, f in zip(Y, fB)]
        if all(b.contains(c) for b, c in zip(B, Bn)):
            return Bn
        B = [b.hull(c).inflate(0.2, 1e-13) for b, c in zip(B, Bn)]
    return None


REM_TOL = 1e-15


def step(Y, h, n, N, strict=True, tau=None):
    """Validated step: (Y(tau) enclosure, a priori box on [0, h]) or None.

    tau defaults to h; an interval tau inside [0, h] gives the enclosure on that window.
    With strict, reject the step if the Lagrange remainder exceeds REM_TOL.
    """
    B = apriori(Y, h, n)
    if B is None:
        return None
    cY = taylor(Y, n, N - 1)
    cB = taylor(B, n, N)
    hI = I(h) if tau is None else tau
    hN = _ipow(hI, N)
    out = []
    for i in range(len(Y)):
        rem = cB[i][N] * hN
        if strict and rem.wid > REM_TOL * (1 + abs(bnd(cY[i][0]).mid)):
            return None
        acc = cB[i][N]
        for k in range(N - 1, -1, -1):
            acc = acc * hI + cY[i][k]
        out.append(acc)
    return out, B


class Run:
    def __init__(self, Y, n, N=14, h=0.02):
        self.Y, self.n, self.N, self.h = Y, n, N, h
        self.t = I(0)
        self.steps = 0

    def advance(self, hmax):
        h0 = h = min(self.h, hmax)
        while True:
            res = step(self.Y, h, self.n, self.N)
            if res is not None:
                break
            h *= 0.5
            if h < 1e-14:
                raise RuntimeError("step size underflow")
        self.Y, B = res
        self.t = self.t + I(h)
        self.steps += 1
        self.h = min(h * 1.3, 0.05) if h == h0 else h
        return h, B


def cross(Y0, n):
    """Integrate the profile until r first exceeds pi/2.

    Returns (t1, t2, B): crossing time in [t1, t2] and B encloses the crossing state.
    Raises if first-crossing or monotonicity cannot be certified.
    """
    run = Run(Y0, n)
    p2 = HALF_PI
    while True:
        r, a = run.Y[0], run.Y[2]
        tau = (p2.mid - r.mid) / max(math.cos(a.mid), 1e-3)
        if tau < max(1e-9, 50 * r.wid):
            break
        h, B = run.advance(0.9 * tau)
        if run.Y[0].hi >= p2.lo:
            raise RuntimeError("overshoot before crossing step")
        if not (B[0].hi < p2.lo or icos(B[2]).lo > 0):
            raise RuntimeError("cannot certify r < pi/2 before crossing")
    t1 = run.t
    hc = tau + 4 * run.Y[0].wid + 1e-12
    for _ in range(60):
        res = step(run.Y, hc, n, run.N, strict=False)
        if res is not None and res[0][0].lo > p2.hi:
            Yend, B = res
            if icos(B[2]).lo <= 0:
                raise RuntimeError("r not monotone on crossing step")
            return t1, t1 + I(hc), B, run.steps
        hc *= 2
    raise RuntimeError("crossing step failed")


def start(r0):
    return [TM.from_interval(I.of(r0)), PI * 0.25, -HALF_PI]


def certify(n, r0_guess, eps=1e-6):
    ra, rb = r0_guess - eps, r0_guess + eps
    sa = isin(cross(start(I(ra)), n)[2][2])
    sb = isin(cross(start(I(rb)), n)[2][2])
    print(f"n={n}: sin(alpha) at crossing, r0={ra!r}: {sa}")
    print(f"      sin(alpha) at crossing, r0={rb!r}: {sb}")
    bracket = (sa.hi < 0 < sb.lo) or (sb.hi < 0 < sa.lo)
    if not bracket:
        print("  [FAIL] no certified sign change; refine r0_guess")
        return False
    t1, t2, B, ns = cross(start(I(ra, rb)), n)
    tq = I(t1.lo, t2.hi)
    print(f"  root r0* in [{ra!r}, {rb!r}] certified")
    print(f"  T/4 in {tq}  theta* in {B[1]}  ({ns} steps)")
    T = tq * 4
    run = Run([HALF_PI, TM.from_interval(B[1]), I(0), I(1), I(0)], n)
    while run.t.hi < T.lo:
        run.advance(T.lo - run.t.hi)
    win = I(max(0.0, _dn(T.lo - run.t.hi)), _up(T.hi - run.t.lo))
    res = step(run.Y, win.hi, n, run.N, strict=False, tau=win)
    if res is None:
        print("  [FAIL] final window step failed")
        return False
    W = bnd(res[0][4])  # z' on the whole window of possible end times
    print(f"  z'(5T/4) in {W}  (width {W.wid:.2e}, {run.steps} steps)")
    ok = W.lo > 0
    print("  [PASS] Yau criterion certified" if ok else "  [FAIL] enclosure not positive")
    return ok


if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 2
    g = float(sys.argv[2]) if len(sys.argv) > 2 else 1.2321505472
    sys.exit(0 if certify(n, g) else 1)
