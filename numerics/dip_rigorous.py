#!/usr/bin/env python3
"""Interval-arithmetic certificates for the dip hunt: "no dip" and "dip" as computer-assisted facts.

Ball arithmetic by Arb (python-flint) at PREC bits. The profile equation of dip_core.py and the
Pruefer angle of -(V U')' = lam V U are integrated by the interval Taylor method: a Picard iteration
gives a box B that contains the solution on the step, and the Taylor polynomial of order N is
corrected by the Lagrange remainder evaluated on B.

For a family with a symmetry plane mu . x = 0, a curve that leaves the plane orthogonally at the
angle t and comes back to it at length T with residual r(t) = g' . (g x mu) = 0 closes up by
reflection, with period 2T. For each curve the script proves:

  1. existence   r(t-) and r(t+) have opposite signs, and for every t in [t-, t+] the crossing in
                 the final window is transversal. So some t* in [t-, t+] gives a closed curve;
  2. embedded    for every t in [t-, t+] the half curve stays on one side of the plane and its polar
                 angle about a point of the plane is strictly monotone (only for "embedded" curves);
  3. spectrum    lo < lam_1^inv < hi, by Pruefer angles of the even and the odd problem on [0, T].
                 With a fixed vector e3 = mu, lam = n is the first odd eigenvalue (eigenfunction
                 g . e3), and the even angle at lam = n shows that nothing lies in (0, n].

Statements 2 and 3 hold for every t in [t-, t+], hence for t*. "dip" curves are immersed controls,
where hi < n: the certifier would recognise a counterexample. Curves without a symmetry plane
("return map") are treated in dip_return.py.

Usage: python3 numerics/dip_rigorous.py [--jobs 4] [name ...]
Writes results_dip/certificates.json.
"""
import argparse
import json
import math
import os
import pathlib
import time
from multiprocessing import Pool

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import flint  # noqa: E402
import numpy as np  # noqa: E402
from flint import arb, arb_series  # noqa: E402

import dip_core as D  # noqa: E402
import dip_hunt as H  # noqa: E402

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = ROOT / "results_dip" / "certificates.json"
PREC = 192          # working precision in bits
ORDER = 28          # Taylor order
REM = 1e-33         # largest Lagrange remainder accepted per step
HALF = arb(10) ** -22   # half width of the bracket [t-, t+]


# ------------------------------------------------------------------ exact data of the families
def exact_roots(fam):
    """Root normals as balls. Unit length is not needed: V only changes by a constant."""
    if fam.kind == "A3" or fam.kind == "B3":
        return [[arb(int(round(c * math.sqrt(2)))) if np.count_nonzero(r) > 1 else arb(int(c))
                 for c in r] for r in fam.roots]
    g = {"A1": 0, "A2": 3, "B2": 4, "G2": 6}[fam.kind[:2]]
    if fam.kind.startswith("A1"):
        return [[arb(int(round(c))) for c in r] for r in fam.roots]
    out = []
    for j in range(g):
        s, c = (arb(j) / g).sin_cos_pi()
        out.append([-s, c, arb(0)] if j == 0 else [s, -c, arb(0)])
    if len(fam.roots) > g:
        out.append([arb(0), arb(0), arb(1)])
    return out


def exact_mirror(fam, k):
    mu = fam.mirrors[k]
    if fam.kind[:2] in ("A2", "B2", "G2") and abs(mu[2]) < 0.5:
        g = {"A2": 3, "B2": 4, "G2": 6}[fam.kind[:2]]
        s, c = (arb(1) / (2 * g)).sin_cos_pi()
        return [-s, c, arb(0)]
    if np.count_nonzero(np.abs(mu) > 1e-9) == 1:
        return [arb(int(round(c))) for c in mu]
    r = arb(2).sqrt() / 2                       # an exchange of two coordinates
    return [arb(int(np.sign(c))) * r if abs(c) > 1e-9 else arb(0) for c in mu]


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def cross(a, b):
    return [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]


def ball(lo, hi):
    return arb(lo).union(arb(hi))


# ------------------------------------------------------------------ vector field and steps
class Field:
    """Profile equation, with one Pruefer angle for each entry of `lams`."""

    def __init__(self, roots, mult, lams=()):
        self.r = [([(k, c) for k, c in enumerate(a) if not c.is_zero()], int(m))
                  for a, m in zip(roots, mult)]
        self.s = [arb(x).sqrt() for x in lams]

    def __call__(self, y):
        g, T = y[:3], y[3:6]
        nu = cross(g, T)
        k = a = None
        for r, m in self.r:
            d = sum((g[i] * c for i, c in r[1:]), g[r[0][0]] * r[0][1])
            p = sum((nu[i] * c for i, c in r[1:]), nu[r[0][0]] * r[0][1]) * m / d
            k = p if k is None else k + p
            if self.s:
                q = sum((T[i] * c for i, c in r[1:]), T[r[0][0]] * r[0][1]) * m / d
                a = q if a is None else a + q
        out = list(T) + [k * nu[i] - g[i] for i in range(3)]
        for th, s in zip(y[6:], self.s):
            sn, cs = th.sin_cos()
            out.append(s - a * sn * cs)
        return out


def taylor(f, y, order):
    """Taylor coefficients 0..order of the solution through y (balls or boxes)."""
    cap = flint.ctx.cap
    try:
        flint.ctx.cap = order + 1
        const = [arb_series([v], order + 1) for v in y]
        s = const
        for k in range(1, order + 1):
            # s is correct below x^k, so f(s) is too, and its integral is correct up to x^k
            flint.ctx.cap = k
            d = f([arb_series(q.coeffs(), k) for q in s])
            flint.ctx.cap = order + 1
            s = [p + q.integral() for p, q in zip(const, d)]
            if min(q.prec for q in s) < k + 1:
                raise RuntimeError("a Taylor coefficient was truncated")
        return [[q[i] for i in range(order + 1)] for q in s]
    finally:
        flint.ctx.cap = cap


def apriori(f, y, h):
    """A box that contains the solution on [0, h] from every point of y, or None."""
    H0 = ball(0, h)
    try:
        d = f(y)
        B = [v + H0 * w * arb(1, 0.3) for v, w in zip(y, d)]
        for _ in range(12):
            new = [v + H0 * w for v, w in zip(y, f(B))]
            if not all(q.is_finite() for q in new):
                return None
            if all(b.contains(q) for b, q in zip(B, new)):
                return new
            B = [b.union(q) for b, q in zip(B, new)]
            B = [b + arb(0, float(b.rad()) * 0.2 + 1e-30) for b in B]
    except ZeroDivisionError:
        return None
    return None


def step(f, y, h):
    """Enclosures (y(h), box over [0, h]) or None if the step is too long."""
    B = apriori(f, y, h)
    if B is None:
        return None
    rem = [c[ORDER] for c in taylor(f, B, ORDER)]
    hN = h ** ORDER
    if not all((r * hN).is_finite() and float((r * hN).rad()) + abs(float((r * hN).mid())) < REM
               for r in rem):
        return None
    out = []
    for c, r in zip(taylor(f, y, ORDER - 1), rem):
        acc = r
        for q in reversed(c):
            acc = acc * h + q
        out.append(acc)
    return out, B


def run(f, y, length, watch=None):
    """Integrate over the exact length. A step is shortened until watch(box, k, last) holds too."""
    t, h, k = arb(0), 0.02, 0
    while True:
        left = length - t
        last = float(left) <= h * 1.0001
        hh = left if last else arb(h)
        res = step(f, y, hh)
        if res is None or (watch and not watch(res[1], k, last)):
            h = 0.7 * min(h, float(left))
            if h < 1e-7:
                raise ArithmeticError("step size underflow (or a geometric check fails)")
            continue
        y, B = res
        if last:
            return y, k + 1
        t, k = t + hh, k + 1
        h = min(h * 1.15, 0.1)


# ------------------------------------------------------------------ one curve
class Curve:
    def __init__(self, fam, mirror, t, T):
        self.fam = fam
        self.roots, self.mu = exact_roots(fam), exact_mirror(fam, mirror)
        self.mult = [int(m) for m in fam.m]
        # orthonormal frame (u, w) of the mirror plane, computed from exact vectors
        e = [arb(int(c)) for c in np.eye(3)[int(np.argmin(np.abs(fam.mirrors[mirror])))]]
        u = cross(self.mu, e)
        nrm = dot(u, u).sqrt()
        self.u = [c / nrm for c in u]
        self.w = cross(self.mu, self.u)
        self.t, self.T = t, T

    def start(self, t, angles=()):
        s, c = t.sin_cos()
        return [c * a + s * b for a, b in zip(self.u, self.w)] + list(self.mu) + list(angles)

    def crossing(self, t, watch=None, lams=(), angles=()):
        """State at the return to the mirror near length T, for every start in the ball t."""
        f = Field(self.roots, self.mult, lams)
        y, steps = run(f, self.start(t, angles), self.T, watch)
        # the crossing: one interval Newton step in a window [T - d, T + d]
        d = 1e-9
        fw, bw = apriori(f, y, arb(d)), apriori(Reverse(f), y, arb(d))
        if fw is None or bw is None:
            raise ArithmeticError("no window at the crossing")
        B = [p.union(q) for p, q in zip(fw, bw)]
        slope = dot(self.mu, B[3:6])
        if slope.contains(0):
            raise ArithmeticError("crossing not transversal")
        dt = -dot(self.mu, y[:3]) / slope
        if not (abs(dt) < arb(d)):
            raise ArithmeticError("crossing outside the window")
        end = [v + dt * w for v, w in zip(y, f(B))]
        return end, dt, B, steps

    def residual(self, t):
        end, dt, _, _ = self.crossing(t)
        return dot(end[3:6], cross(end[:3], self.mu)), dt

    def refine(self):
        """Sharpen t and T beyond double precision (secant method, not part of the proof)."""
        t0, t1 = arb(self.t), arb(self.t) + arb(10) ** -13
        r0, r1 = self.residual(t0)[0].mid(), self.residual(t1)[0].mid()
        for _ in range(2):
            t2 = (t1 - r1 * (t1 - t0) / (r1 - r0)).mid()
            r2, dt = self.residual(t2)
            t0, r0, t1, r1 = t1, r1, t2, r2.mid()
            self.T = (self.T + dt).mid()
            if abs(float(r1)) < 1e-26:
                break
        self.t = t1


class Reverse:
    def __init__(self, f):
        self.f = f

    def __call__(self, y):
        return [-v for v in self.f(y)]


def show(x, digits=15):
    return x.str(digits, radius=True)


def certify(job):
    """All checks for one curve. Returns a JSON-ready record; `ok` only if every check passed."""
    name, fam, mirror, t, T, lam, want = job
    flint.ctx.prec = PREC
    t0 = time.time()
    rec = {"name": name, "kind": fam.kind, "mult": list(fam.mult), "n": fam.n, "want": want,
           "ok": False}
    try:
        c = Curve(fam, mirror, t, arb(T))
        c.refine()
        lo, hi = c.t - HALF, c.t + HALF
        rl, rh = c.residual(lo)[0], c.residual(hi)[0]
        if not ((rl < 0 and rh > 0) or (rl > 0 and rh < 0)):
            raise ArithmeticError("no sign change of the residual")
        rec["residuals"] = [show(rl, 5), show(rh, 5)]
        box = lo.union(hi)

        # centre for the polar angle: a point of the mirror plane, between start and end
        ps = [arb(float(x.mid())) for x in c.start(c.t)[:3]]
        pe = [arb(float(x.mid())) for x in c.crossing(c.t)[0][:3]]
        ab = (dot(ps, c.u) + dot(pe, c.u), dot(ps, c.w) + dot(pe, c.w))
        ctr = [ab[0] * a + ab[1] * b for a, b in zip(c.u, c.w)]
        # orientation, from the start point; the checks below prove that it never changes
        turn = 1 if float(dot(ctr, cross(ps, c.mu)).mid()) > 0 else -1

        def watch(B, k, last):
            """Half curve on one side of the mirror, polar angle about ctr strictly monotone."""
            if k == 0:
                side = dot(c.mu, B[3:6]) > 0           # leaves the plane
            elif last:
                side = dot(c.mu, B[3:6]) < 0           # comes back once
            else:
                side = dot(c.mu, B[:3]) > 0
            return bool(side) and bool(dot(ctr, cross(B[:3], B[3:6])) * turn > 0)

        n = fam.n
        # the first odd eigenvalue is exactly n if the mirror is orthogonal to a fixed vector
        exact = want == "embedded" and fam.fixed and abs(fam.mirrors[mirror][2]) > 0.5
        gap = arb(10) ** -9
        lams = [arb(n)] if exact else [arb(lam) * (1 - gap), arb(lam) * (1 + gap)]
        half = arb.pi() / 2
        ang = [arb(0), -half] * len(lams)
        end, dt, B, steps = c.crossing(box, watch if want == "embedded" else None,
                                       [x for x in lams for _ in (0, 1)], ang)
        if want == "embedded" and not (dot(c.mu, B[3:6]) < 0 and dot(ctr, cross(B[:3], B[3:6]))
                                       * turn > 0):
            raise ArithmeticError("end window not certified")
        above = lambda e, o: bool(e < 2 * half and o < half)     # no eigenvalue in (0, lam]
        below = lambda e, o: bool(e > 2 * half or o > half)      # some eigenvalue in (0, lam)
        A = end[6:]
        if exact:
            if not A[0] < 2 * half:
                raise ArithmeticError("even eigenvalue at or below n not excluded")
            rec.update(lam_inv=f"{n} exactly", ratio_lo=1.0, ratio_hi=1.0, conclusion="= n",
                       even_angle_over_pi=show(A[0] / (2 * half), 10))
        else:
            if not (above(A[0], A[1]) and below(A[2], A[3])):
                raise ArithmeticError("eigenvalue not enclosed")
            l0, l1 = lams
            rec.update(lam_inv=[show(l0, 12), show(l1, 12)], ratio_lo=float((l0 / n).lower()),
                       ratio_hi=float((l1 / n).upper()),
                       conclusion="> n" if l0 > n else "< n" if l1 < n else "undecided")
        good = {"embedded": ("> n", "= n"), "dip": ("< n",)}[want]
        rec.update(t=show(box, 22), period=show(2 * (c.T + dt), 18), steps=steps,
                   embedded_certified=want == "embedded", ok=rec["conclusion"] in good)
    except ArithmeticError as e:
        rec["error"] = str(e)
    rec["seconds"] = round(time.time() - t0, 1)
    return rec


# ------------------------------------------------------------------ candidates from floating point
def candidates(fam, want, grid=60):
    """Floating-point closed curves through a mirror plane, in the coordinates used above."""
    flint.ctx.prec = PREC
    opt = {"tmax": 16.0, "kmax": 12} if fam.kind == "A1+R2" else {}
    if want == "dip":
        opt.setdefault("kmax", 4)
    out = []
    for y0, L in H.mirror_curves(fam, grid, **opt):
        if fam.fixed == 1 and abs(y0[5]) < 0.5:
            continue                         # with a fixed vector e3, use the mirror x3 = 0
        r = H.closed_record(fam, y0, L, "mirror")
        if (want == "embedded") != r["embedded"] or L > 12:
            continue
        H.add_closed_eigenvalue(fam, r)
        if want == "dip" and (r["ratio"] > 0.9 or r["closure"] > 1e-9):
            continue
        k = next(i for i, m in enumerate(fam.mirrors) if abs(m @ y0[3:6]) > 1 - 1e-9)
        c = Curve(fam, k, 0.0, arb(L / 2))
        t = math.atan2(sum(float(a) * b for a, b in zip(c.w, y0[:3])),
                       sum(float(a) * b for a, b in zip(c.u, y0[:3])))
        if not any(abs(L / 2 - q[2]) < 1e-7 for q in out):
            out.append((k, t, L / 2, r["lam"]))
    return sorted(out, key=lambda q: q[2])[:6]


def jobs():
    r2, a3 = D.rank_two, D.type_a3
    emb = [r2(2, 1, 1, 1, ""), r2(2, 2, 2, 2, ""), r2(2, 3, 3, 3, ""), r2(2, 1, 1, 2, ""),
           r2(2, 4, 4, 1, ""), r2(3, 1, 1, 1, ""), r2(3, 2, 2, 2, ""), r2(3, 8, 8, 1, ""),
           r2(4, 1, 1, 1, ""), r2(4, 2, 2, 3, ""), r2(6, 1, 1, 1, ""), r2(6, 2, 2, 1, ""),
           a3(1, ""), a3(2, ""), a3(4, ""),
           r2(2, 1, 1, 0, ""), r2(2, 1, 2, 0, ""), r2(2, 3, 3, 0, ""), r2(3, 1, 1, 0, ""),
           r2(3, 2, 2, 0, ""), r2(3, 4, 4, 0, ""), r2(3, 8, 8, 0, ""), r2(4, 1, 1, 0, ""),
           r2(4, 1, 2, 0, ""), r2(4, 2, 2, 0, ""), r2(4, 4, 5, 0, ""), r2(4, 6, 9, 0, ""),
           r2(6, 1, 1, 0, ""), r2(6, 2, 2, 0, "")]
    dip = [D.rotational(1), D.rotational(2), r2(2, 1, 1, 0, ""), r2(3, 1, 1, 0, ""),
           r2(2, 1, 1, 1, ""), a3(1, "")]
    free = [r2(2, 1, 1, 1, ""), r2(2, 1, 2, 3, ""), D.type_b3(1, 1, ""), D.type_b3(1, 2, ""),
            D.type_b3(2, 1, ""), D.type_b3(2, 2, "")]
    return ([(f, "embedded") for f in emb] + [(f, "dip") for f in dip]
            + [(f, "return map") for f in free])


def work(job):
    """Certify the first candidate that passes; unstable immersed curves may need another one."""
    fam, want = job
    name = f"{fam.name} {want}"
    if want == "return map":
        import dip_return                       # curves without a symmetry plane
        return dip_return.certify(fam)
    r = {"name": name, "ok": False, "error": "no floating-point candidate"}
    for c in candidates(fam, want) or candidates(fam, want, 400):
        r = certify((name, fam, *c, want))
        if r["ok"]:
            break
    return r


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=os.cpu_count())
    ap.add_argument("names", nargs="*", help="only curves whose name contains one of these")
    a = ap.parse_args()
    todo = [j for j in jobs() if not a.names or any(s in f"{j[0].name} {j[1]}" for s in a.names)]
    t0, res = time.time(), []
    with Pool(a.jobs) as pool:
        for r in pool.imap(work, todo):
            print(f"[{'PASS' if r['ok'] else 'FAIL'}] {r['name']:24s} "
                  + (r["error"] if "error" in r else
                     f"n={r['n']:3d} lam_inv/n in [{r['ratio_lo']:.10f}, {r['ratio_hi']:.10f}] "
                     f"{r['conclusion']}  ({r['steps']} steps, {r['seconds']}s)"), flush=True)
            res.append(r)
    if not a.names:
        OUT.parent.mkdir(exist_ok=True)
        OUT.write_text(json.dumps({"precision_bits": PREC, "order": ORDER, "certificates": res,
                                   "seconds": round(time.time() - t0)}, indent=1))
        print(f"wrote {OUT}")
    print(f"{sum(r['ok'] for r in res)}/{len(res)} certified in {time.time() - t0:.0f} s")
    return 0 if all(r["ok"] for r in res) else 1


if __name__ == "__main__":
    raise SystemExit(main())
