#!/usr/bin/env python3
"""Dip hunt: does the lowest invariant eigenvalue of a symmetric minimal hypersurface fall below n?

Searches the profile curves of G-invariant minimal hypersurfaces of spheres for every polar G with
a two-dimensional orbit space (see dip_core.py for the set-up), and computes the lowest positive
G-invariant eigenvalue of each. An embedded curve with ratio lam/n < 1 would be a counterexample to
Yau's conjecture.

Searches, per family:
  arcs      shoot orthogonally from each wall; a bounce off a wall changes side between two
            neighbouring starts exactly when an orthogonal hit (an arc) lies between them;
  neck      closed curves that run along an embedded arc and back through two thin necks: the
            doublings of the hypersurface of that arc;
  mirror    closed curves that meet a symmetry plane of V orthogonally (one parameter);
  newton    closed curves without any assumed symmetry (fixed points of a Poincare map in two
            parameters).

Usage: python3 numerics/dip_hunt.py [--quick]     writes results_dip/dip_hunt.json
"""
import argparse
import json
import math
import os
import pathlib
import time
from multiprocessing import Pool

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import numpy as np  # noqa: E402
from scipy.optimize import brentq  # noqa: E402

import dip_core as D  # noqa: E402

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = ROOT / "results_dip" / "dip_hunt.json"
T_MAX = 3.5          # longest arc or half closed curve followed
K_MAX = 10           # most bounces or section crossings followed
RIGID = 1e-8         # smallest rigidity of an arc, see dip_core.polish_arc
COARSE = 1e-9        # tolerance of the grid scans; every root is refined at full precision
N_IMMERSED = 12      # immersed arcs analysed per family (the shortest ones); a control group


# ------------------------------------------------------------------ the list of groups
def rank_two_groups(big):
    """(g, m1, m2, group) for the irreducible polar representations of cohomogeneity 2."""
    out = [(3, 1, 1, "SO(3) on Sym0(R3)"), (3, 2, 2, "SU(3) adjoint"),
           (3, 4, 4, "Sp(3) on Sym0(H3)"), (3, 8, 8, "F4 on R26"),
           (6, 1, 1, "SO(4) on R8 (G2/SO(4))"), (6, 2, 2, "G2 adjoint"),
           (4, 2, 2, "SO(5) adjoint"), (4, 4, 5, "U(5) on L2(C5)"),
           (4, 6, 9, "Spin(10)xU(1) on C16")]
    out += [(4, 1, k, f"SO(2)xSO({k + 2})") for k in ((1, 2, 3, 4, 6, 10, 20) if big else (1, 3))]
    out += [(4, 2, 2 * q - 3, f"S(U(2)xU({q}))") for q in ((2, 3, 4, 6, 10) if big else (3,))]
    out += [(4, 4, 4 * q - 5, f"Sp(2)xSp({q})") for q in ((2, 3, 5) if big else (2,))]
    return out


def families(big=True):
    fams = [D.rotational(m) for m in ((1, 2, 3, 4, 6, 10) if big else (1, 2))]
    pairs = [(a, b) for a in (1, 2, 3, 4, 6, 10, 20) for b in (1, 2, 3, 4, 6, 10, 20) if a <= b]
    for a, b in pairs if big else [(1, 1), (1, 2), (2, 2)]:
        fams.append(D.rank_two(2, a, b, 0, f"O({a + 1})xO({b + 1})"))
    for g, a, b, name in rank_two_groups(big):
        if g > 2:
            fams.append(D.rank_two(g, a, b, 0, name))
    top = 5 if big else 2
    trip = [(a, b, c) for a in range(1, top + 1) for b in range(a, top + 1)
            for c in range(b, top + 1)]
    trip += [(1, 1, 10), (1, 10, 10), (10, 10, 10), (1, 1, 30), (1, 30, 30), (30, 30, 30),
             (2, 7, 20)] if big else []
    for a, b, c in trip:
        fams.append(D.rank_two(2, a, b, c, f"O({a + 1})xO({b + 1})xO({c + 1})"))
    for g, a, b, name in rank_two_groups(big):
        for m0 in ((1, 2, 3, 6, 15) if big else (1, 2)):
            fams.append(D.rank_two(g, a, b, m0, f"{name} x O({m0 + 1})"))
    fams += [D.type_a3(1, "SO(4) on Sym0(R4)"), D.type_a3(2, "SU(4) adjoint"),
             D.type_a3(4, "Sp(4) on L2_0(H4)")]
    ks = (1, 2, 3, 4, 6, 10, 20, 40) if big else (1, 2)
    fams += [D.type_b3(1, k, f"SO(3)xSO({k + 3})") for k in ks]
    fams += [D.type_b3(2, 2 * k + 1, f"S(U(3)xU({k + 3}))") for k in ((0, 1, 2, 5, 10) if big
                                                                     else (0,))]
    fams += [D.type_b3(4, 4 * k + 3, f"Sp(3)xSp({k + 3})") for k in ((0, 1, 2, 5) if big else ())]
    fams += [D.type_b3(2, 2, "SO(7) or Sp(3) adjoint"), D.type_b3(4, 1, "U(6) on L2(C6)"),
             D.type_b3(4, 5, "U(7) on L2(C7)"), D.type_b3(8, 1, "E6xU(1) on C27")]
    return fams


# ------------------------------------------------------------------ arcs
def bounces(fam, y0, tmax, tol=D.TOL, kmax=K_MAX):
    """Turning points towards the walls: rows (time, wall, distance, side)."""
    W = fam.roots[fam.walls]
    ev = np.empty((kmax, 8))
    _, _, ne = D.flow(y0, tmax, fam.roots, fam.m, 1.0, tol, W, True, 1, kmax, ev)
    out = []
    for r in ev[:ne]:
        w, g = int(r[1]), r[2:5]
        side = math.copysign(1.0, r[5:8] @ D.cross(W[w], g))
        out.append((r[0], w, W[w] @ g, side, g))
    return out


def clustered(lo, hi, N):
    """Grid of (lo, hi) that is dense near both ends, where the corners of the chamber are.

    It avoids symmetric points: a shot that starts exactly on a symmetric arc, such as the
    equator, runs into the wall and shows no turning point, so that arc would be missed."""
    s = (np.arange(N) + 0.382) / N
    fine = np.geomspace(1e-4, 0.02, N // 8)
    s = np.unique(np.concatenate([s, fine, 1 - 1.01 * fine]))
    return lo + (hi - lo) * s


def arcs(fam, N, tmax=T_MAX):
    found = []
    for i in range(len(fam.walls)):
        u, v, lo, hi = D.wall_segment(fam, i)
        point = lambda t: math.cos(t) * u + math.sin(t) * v
        shoot = lambda t, tol=D.TOL: bounces(fam, D.wall_start(fam, i, point(t)), tmax, tol)
        ts = clustered(lo, hi, N)
        prev = None
        for t1 in ts:
            cur = shoot(t1, COARSE)
            if prev is not None:
                for e in prev:
                    if e[2] > 0.25:
                        continue
                    near = [f for f in cur if f[1] == e[1] and abs(f[0] - e[0]) < 0.12
                            and f[2] < 0.25]
                    if not near:
                        continue
                    f = min(near, key=lambda q: abs(q[0] - e[0]))
                    if f[3] * e[3] < 0:
                        r = refine_arc(fam, shoot, t0, t1, e, f)
                        if r:
                            found.append((i, point(r[0]), r[1], r[2]))
            prev, t0 = cur, t1
    return found


def refine_arc(fam, shoot, a, b, ea, eb):
    """Orthogonal hit between the starts a and b: a zero of side * distance at the turning point.

    That signed distance is continuous through a hit. Illinois steps with a bisection safeguard."""
    def turn(c, tm, wall=ea[1]):
        near = [f for f in shoot(c) if f[1] == wall and abs(f[0] - tm) < 0.1]
        return min(near, key=lambda q: abs(q[0] - tm)) if near else None

    ea, eb = turn(a, ea[0]), turn(b, eb[0])
    if ea is None or eb is None or ea[3] * eb[3] > 0:
        return None                      # the scan was coarse, and its sign change was noise
    fa, fb = ea[3] * ea[2], eb[3] * eb[2]
    e, c = ea, a
    for it in range(60):
        c = 0.5 * (a + b) if it % 4 == 3 else (a * fb - b * fa) / (fb - fa)
        tm = ea[0] + (eb[0] - ea[0]) * (c - a) / (b - a)
        e = turn(c, tm)
        if e is None:
            # Either no hit, or so close to one that the integrator stops at the wall. In the
            # second case both ends of the bracket are close, and polish_arc settles the matter.
            if max(ea[2], eb[2]) > 1e-4:
                return None
            c, e = (a, ea) if ea[2] < eb[2] else (b, eb)
            break
        f = e[3] * e[2]
        if b - a < 1e-10 and abs(f) > 1e-3:
            return None                  # the side jumps: the curve runs into a corner
        if abs(f) < 1e-10 or b - a < 1e-15:
            break
        if f * fa > 0:
            a, ea, fa, fb = c, e, f, 0.6 * fb
        else:
            b, eb, fb, fa = c, e, f, 0.6 * fa
    if e[2] > 1e-4:                      # a jump at a corner, not an orthogonal hit
        return None
    w = fam.roots[fam.walls[e[1]]]
    return c, e, D._unit(e[4] - (e[4] @ w) * w)


# ------------------------------------------------------------------ records
class Unresolved(RuntimeError):
    """An arc candidate that Newton's method does not confirm."""


def arc_record(fam, i, P, e, end):
    """Polished end points, length and self-crossings of one arc."""
    j, L = int(e[1]), e[0] + D.start_offset(fam, i, P)
    r = {"type": "arc", "walls": [i, j], "L": float(L)}

    def unresolved():
        """The candidate as a single shot, to see at least whether it crosses itself."""
        try:
            o = D.start_offset(fam, i, P)
            Y = D.trace(fam, D.wall_start(fam, i, P), e[0] - 1e-6)
            S, X = np.append(0.0, o + Y[:, 0]), np.vstack([P, Y[:, 1:4]])
            r["crossings"], r["separation"], r["verdict"] = D.shape(fam, S, X, S[-1], False)
        except RuntimeError:
            r["verdict"] = "stuck"
        return Unresolved(r)

    P0 = P
    try:
        P, Q, L, r["mismatch"], r["rigidity"] = D.polish_arc(fam, i, P, j, end, L)
    except RuntimeError:
        raise unresolved() from None
    # Close to a stable singular cone all curves arrive almost orthogonally and none exactly. Then
    # the scan sees sign changes that are round-off, and only the rigidity gives them away.
    if r["mismatch"] > 1e-9 or r["rigidity"] < RIGID:
        P = P0
        raise unresolved()
    r.update(start=P.tolist(), end=Q.tolist(), L=float(L))
    S, X = [np.zeros(1)], [P[None, :]]
    for w, A, back in ((i, P, False), (j, Q, True)):
        o = D.start_offset(fam, w, A)
        Y = D.trace(fam, D.wall_start(fam, w, A), L / 2 - o)
        k = slice(None, None, -1) if back else slice(None)
        S.append((L - o - Y[:, 0] if back else o + Y[:, 0])[k])
        X.append(Y[k, 1:4])
    S, X = np.concatenate(S + [[L]]), np.vstack(X + [Q[None, :]])
    fresh = np.append(True, np.diff(S) > 1e-9)              # the two halves share the middle point
    c, sep, verdict = D.shape(fam, S[fresh], X[fresh], L, False)
    r.update(crossings=c, separation=sep, verdict=verdict, embedded=verdict == "embedded")
    return r


def add_arc_eigenvalue(fam, r):
    """Lowest positive invariant eigenvalue, and how many of them lie below n."""
    ends = [(w, np.array(r[k])) for w, k in zip(r["walls"], ("start", "end"))]
    lam = D.arc_eigenvalue(fam, ends, r["L"])
    below = D.arc_angle(fam, ends, r["L"], fam.n * (1 - 1e-6))
    r.update(lam=lam, ratio=lam / fam.n, below_n=int(math.floor(below + 1e-9)))


def closed_record(fam, y0, L, how):
    """Closure and self-crossings of one closed curve."""
    Y = D.trace(fam, y0, L)
    c, sep, verdict = D.shape(fam, Y[:, 0], Y[:, 1:4], L, True)
    return {"type": "closed", "found_by": how, "start": np.asarray(y0).tolist(), "L": float(L),
            "closure": float(np.abs(Y[-1, 1:] - Y[0, 1:]).max()), "crossings": c,
            "separation": sep, "verdict": verdict, "embedded": verdict == "embedded",
            "wall_distance": float((Y[:, 1:4] @ fam.roots.T).min())}


def add_closed_eigenvalue(fam, r):
    """The two periodic eigenvalues with two zeros, and how many positive ones lie below n."""
    y0, L = np.array(r["start"]), r["L"]
    lam, _ = D.closed_spectrum(fam, D.sample(fam, y0, L, 256), L)
    r["fourier_ratio"] = float(lam[1] / fam.n)       # cross-check; wrong on curves with thin necks
    guess = lam[1] if 1e-4 * fam.n < lam[1] < 100 * fam.n else fam.n
    l1, l2 = D.closed_eigenvalues(fam, y0, L, guess)
    r.update(lam=l1, ratio=l1 / fam.n, second_ratio=l2 / fam.n,
             below_n=D.periodic_count(fam, y0, L, fam.n * (1 - 1e-6)))


# ------------------------------------------------------------------ closed curves
def mirror_curves(fam, N, tmax=T_MAX, kmax=8):
    """Closed curves that meet a mirror plane of V orthogonally at two points."""
    out = []
    for mu in fam.mirrors:
        u = D._unit(np.cross(mu, D.centre(fam)))
        w = np.cross(mu, u)
        ts = np.linspace(-math.pi, math.pi, 8 * N + 1)
        # curves with thin necks start very close to a wall, so the grid is refined there
        near = np.geomspace(1e-5, math.pi / (4 * N), max(12, N // 3))
        walls = np.arctan2(-(fam.roots @ u), fam.roots @ w)
        ends = np.concatenate([walls, walls + math.pi, walls - math.pi])
        ts = np.concatenate([ts] + [e + s * near for e in ends for s in (1, -1)])
        ts = np.unique(ts[np.abs(ts) <= math.pi])
        P = np.cos(ts)[:, None] * u + np.sin(ts)[:, None] * w
        ok = np.min(P @ fam.roots.T, axis=1) > 5e-6
        F = mu[None, :]

        def shoot(t):
            p = math.cos(t) * u + math.sin(t) * w
            ev = np.empty((kmax, 8))
            y0 = np.concatenate([p, mu])
            _, _, ne = D.flow(y0, tmax, fam.roots, fam.m, 1.0, D.TOL, F, False, 0, kmax, ev)
            tang = np.cross(ev[:ne, 2:5], mu)
            return y0, ev[:ne, 0], np.einsum("ij,ij->i", tang, ev[:ne, 5:8])

        prev = None
        for t1, good in zip(ts, ok):
            if not good:
                prev = None
                continue
            cur = shoot(t1)
            if prev is not None:
                for k in range(min(len(prev[1]), len(cur[1]))):
                    if abs(prev[1][k] - cur[1][k]) < 0.15 and prev[2][k] * cur[2][k] < 0:
                        def f(t, k=k):
                            r = shoot(t)[2]
                            return r[k] if len(r) > k else float("nan")
                        try:
                            t = brentq(f, t0, t1, xtol=1e-15, rtol=1e-15)
                        except (ValueError, RuntimeError):
                            continue
                        y0, tau, res = shoot(t)
                        if len(res) > k and abs(res[k]) < 1e-8:
                            if np.any(np.abs(res[:k]) < 1e-7):
                                continue          # a multiple cover
                            out.append((y0, 2 * tau[k]))
            prev, t0 = cur, t1
    return out


def newton(ret, x, k, tol, goal):
    """Damped Newton for a fixed point of the k-th return. Gives (x, ret(x)) or (x, None)."""
    r = ret(x, k, tol)
    for _ in range(14):
        if r is None or np.abs(r[0]).max() < goal:
            break
        J = np.empty((2, 2))
        for i in range(2):
            d = np.zeros(2)
            d[i] = 1e-6
            rp = ret(x + d, k, tol)
            if rp is None:
                return x, None
            J[:, i] = (rp[0] - r[0]) / 1e-6
        if abs(np.linalg.det(J)) < 1e-14:
            return x, None
        dx = np.linalg.solve(J, -r[0])
        dx *= min(1.0, 0.1 / np.abs(dx).max())
        new = ret(x + dx, k, tol)
        if new is None or np.abs(new[0]).max() > 3 * np.abs(r[0]).max() + 0.05:
            return x, None
        x, r = x + dx, new
    return x, r


def newton_curves(fam, NP, NA, returns=2):
    """Closed curves found as fixed points of the return map to two sections through the centre."""
    p = D.centre(fam)
    e1 = D._unit(np.cross(p, [0.2, 0.33, 0.91]))
    e2 = np.cross(p, e1)
    out = []
    for c in (e1, D._unit(0.35 * e1 + e2)):
        q = np.cross(c, p)
        F = c[None, :]

        def state(x):
            g = math.cos(x[0]) * p + math.sin(x[0]) * q
            t = -math.sin(x[0]) * p + math.cos(x[0]) * q
            return np.concatenate([g, math.cos(x[1]) * c + math.sin(x[1]) * t])

        def ret(x, k, tol=COARSE):
            y0 = state(x)
            if np.min(fam.roots @ y0[:3]) < 1e-3:
                return None
            ev = np.empty((k, 8))
            _, _, ne = D.flow(y0, 2 * T_MAX, fam.roots, fam.m, 1.0, tol, F, False, 1, k, ev)
            if ne < k:
                return None
            g, T = ev[k - 1, 2:5], ev[k - 1, 5:8]
            a = math.atan2(g @ q, g @ p)
            b = math.atan2(T @ (-math.sin(a) * p + math.cos(a) * q), T @ c)
            return np.array([a - x[0], b - x[1]]), ev[k - 1, 0]

        # the part of the section inside the chamber
        s = np.linspace(-math.pi, math.pi, 4001)
        ins = np.min(np.outer(np.cos(s), p) @ fam.roots.T + np.outer(np.sin(s), q) @ fam.roots.T,
                     axis=1) > 0
        z = len(s) // 2
        hi = z + int(np.argmin(ins[z:])) if not ins[z:].all() else len(s) - 1
        lo = z - int(np.argmin(ins[z::-1])) if not ins[z::-1].all() else 0
        for a0 in np.linspace(s[lo], s[hi], NP + 2)[1:-1]:
            for b0 in np.linspace(-1.3, 1.3, NA):
                for k in range(1, returns + 1):
                    x, r = newton(ret, np.array([a0, b0]), k, COARSE, 1e-8)
                    if r is not None:
                        x, r = newton(ret, x, k, D.TOL, 1e-12)
                    if r is not None and np.abs(r[0]).max() < 1e-10:
                        if k > 1:
                            r1 = ret(x, 1, D.TOL)
                            if r1 is not None and np.abs(r1[0]).max() < 1e-7:
                                continue
                        out.append((state(x), r[1]))
    return out


def neck_curves(fam, arc):
    """Closed curves that run along an embedded arc and back, through thin necks at both walls.

    They are doublings of the hypersurface of the arc, the most likely place for a small
    eigenvalue, and hard to hit by the other searches. The curve starts at the neck: distance eps
    from wall i, parallel to it, at the wall position t. Both strands run to wall j. They close up
    if their turning points there agree: opposite signed distances (solved for t, close to the arc)
    and equal positions (a function of eps, scanned for sign changes)."""
    i, j = arc["walls"]
    frame = [D.wall_segment(fam, k)[:2] for k in (i, j)]
    P0 = np.array(arc["start"])
    a = fam.roots[fam.walls[i]]
    t0 = math.atan2(P0 @ frame[0][1], P0 @ frame[0][0])

    def neck(t, eps):
        (u, v), c, s = frame[0], math.cos(t), math.sin(t)
        return np.concatenate([math.cos(eps) * (c * u + s * v) + math.sin(eps) * a, c * v - s * u])

    def strands(t, eps):
        """(time, signed distance, position) at wall j of both strands, or None."""
        out = []
        for sign in (1, -1):
            y = neck(t, eps) * np.array([1, 1, 1, sign, sign, sign])
            hit = [e for e in bounces(fam, y, arc["L"] + 0.3) if e[1] == j
                   and abs(e[0] - arc["L"]) < 0.1 + 2 * eps]
            if not hit:
                return None
            e = min(hit, key=lambda q: abs(q[0] - arc["L"]))
            out.append((e[0], e[2] * e[3], math.atan2(e[4] @ frame[1][1], e[4] @ frame[1][0])))
        return out

    def match(x, t):
        """Position t at the distance exp(x) that balances the signed distances, by secants."""
        eps = math.exp(x)
        f = lambda t: (lambda s: s and s[0][1] + s[1][1])(strands(t, eps))
        p, q = t, t + 0.1 * eps
        fp, fq = f(p), f(q)
        for _ in range(30):
            if fp is None or fq is None:
                return None
            if abs(fq) < 1e-14 or fq == fp:
                break
            r = q - max(-0.02, min(0.02, fq * (q - p) / (fq - fp)))
            p, fp, q, fq = q, fq, r, f(r)
        s = strands(q, eps)
        if s is None or abs(s[0][1] + s[1][1]) > 1e-4 * abs(s[0][1]) or s[0][1] * s[1][1] > 0:
            return None
        return q, (s[0][2] - s[1][2]) / abs(s[0][1]), s[0][0] + s[1][0], eps

    out, prev, t = [], None, t0
    for x in np.arange(math.log(0.05), math.log(1e-7), -0.5):
        cur = match(x, t0 if prev is None else t)
        if cur is None:
            prev = None
            continue
        if prev is not None and prev[1] * cur[1] < 0 and abs(prev[1] - cur[1]) < 20:
            hold = [prev[0]]

            def g(z):
                m = match(z, hold[0])
                return m[1] if m else float("nan")
            try:
                z = brentq(g, x, x + 0.5, xtol=1e-14)
                m = match(z, hold[0])
                if m:
                    out.append((neck(m[0], m[3]), m[2]))
            except (ValueError, RuntimeError):
                pass
        prev, t = cur, cur[0]
    return out


# ------------------------------------------------------------------ one family
def dedupe(recs):
    out = []
    for r in recs:
        if not any(r["type"] == q["type"] and abs(r["L"] - q["L"]) < 2e-6
                   and abs(r["lam"] - q["lam"]) < 1e-5 * (1 + r["lam"]) for q in out):
            out.append(r)
    return out


def keep(recs):
    """All embedded curves and doublings, and the shortest other ones as a control group."""
    main = lambda r: r["embedded"] or r.get("found_by") == "neck"
    recs = sorted(recs, key=lambda r: (not main(r), r["L"]))
    return recs[:sum(map(main, recs)) + N_IMMERSED]


def hunt(job):
    fam, quick = job
    t0 = time.time()
    failed, recs = [], []

    def attempt(f, *a):
        try:
            return f(fam, *a)
        except RuntimeError as e:        # not confirmed, or too close to a corner
            r = next((x for x in a + e.args if isinstance(x, dict)), {})
            failed.append({k: r.get(k) for k in ("type", "L", "verdict", "crossings", "separation",
                                                 "mismatch", "rigidity")})

    if fam.kind != "A1+R2":
        seen = set()
        for i, P, e, end in arcs(fam, 150 if quick else 500):
            r = attempt(arc_record, i, P, e, end)
            key = r and tuple(sorted(tuple(np.round(r[k], 7)) for k in ("start", "end")))
            if r and key not in seen:
                seen.add(key)
                recs.append(r)
    long = {"tmax": 16.0, "kmax": 12} if fam.kind == "A1+R2" else {}   # Otsuki curves are long
    clo = [(y, L, "mirror") for y, L in mirror_curves(fam, 40 if quick else 150, **long)]
    if fam.kind != "A1+R2":
        clo += [(y, L, "newton") for y, L in newton_curves(fam, *((8, 5) if quick else (14, 9)))]
    recs = [r for r in recs if r]
    done, necks = [], []
    for r in recs:
        if r["embedded"] and not any(abs(r["L"] - q) < 1e-7 for q in done):
            done.append(r["L"])
            necks += [(y, L, "neck") for y, L in neck_curves(fam, r)]
    seen = []
    crecs = []
    for y, L, how in necks + clo:
        if not any(abs(L - q) < 1e-7 for q in seen):
            r = attempt(closed_record, y, L, how)
            if r and r["closure"] < 1e-6:
                seen.append(L)
                crecs.append(r)
    count = [len(recs), len(crecs)]
    lengths = sorted({round(r["L"], 9) for r in recs + crecs if r["verdict"] != "undecided"})
    # a curve that reaches a wall orthogonally is an arc; shot onwards, it comes back on itself,
    # and the search finds it again with a multiple of the length
    multiple = lambda L, tol: any(abs(L - k * a) < tol for a in lengths for k in range(2, 7))
    cone = [r for r in failed if (r["rigidity"] or 1) < RIGID]
    retraced = [r for r in failed if r not in cone and multiple(r["L"], 5e-5)]
    failed = [r for r in failed if r not in cone and r not in retraced]
    undecided = []
    for r in recs + crecs:
        if r["verdict"] == "undecided":
            if r["separation"] < 1e-6 and multiple(r["L"], 1e-6):
                retraced.append(r)
                continue
            attempt(add_arc_eigenvalue if r["type"] == "arc" else add_closed_eigenvalue, r)
            undecided.append({k: r.get(k) for k in ("type", "L", "crossings", "separation",
                                                    "ratio")})
    kept = keep([r for r in recs if r["verdict"] != "undecided"])
    kept += keep([r for r in crecs if r["verdict"] != "undecided"])
    for r in kept:
        attempt(add_arc_eigenvalue if r["type"] == "arc" else add_closed_eigenvalue, r)
    kept = dedupe([r for r in kept if "lam" in r])
    return {"kind": fam.kind, "mult": list(fam.mult), "group": fam.group, "n": fam.n,
            "fixed": fam.fixed, "degree": fam.degree, "arcs_found": count[0],
            "closed_found": count[1], "retraced": len(retraced),
            "near_cone": len(cone), "undecided": undecided,
            "lengths": lengths, "failed": failed, "curves": kept,
            "seconds": round(time.time() - t0, 1)}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--quick", action="store_true")
    ap.add_argument("--jobs", type=int, default=os.cpu_count())
    a = ap.parse_args()
    fams = families(not a.quick)
    t0 = time.time()
    res = []
    with Pool(a.jobs) as pool:
        for r in pool.imap(hunt, [(f, a.quick) for f in fams]):
            emb = [c for c in r["curves"] if c["embedded"]]
            low = min((c["ratio"] for c in emb), default=float("nan"))
            imm = [c["ratio"] for c in r["curves"] if not c["embedded"]]
            print(f"{r['kind']:9s}{str(tuple(r['mult'])):13s} n={r['n']:3d} "
                  f"arcs {sum(c['type'] == 'arc' for c in emb):3d} "
                  f"closed {sum(c['type'] == 'closed' for c in emb):2d} min {low:.6f} | "
                  f"immersed {len(imm):3d} min {min(imm, default=float('nan')):.5f} "
                  f"({r['seconds']}s)", flush=True)
            res.append(r)
    OUT.parent.mkdir(exist_ok=True)
    OUT.write_text(json.dumps({"families": res, "seconds": round(time.time() - t0)}, indent=1))
    print(f"wrote {OUT} in {time.time() - t0:.0f} s")


if __name__ == "__main__":
    main()
