"""Model 2.  How much ambient curvature does Yau's bound need?

Metrics g = dt^2 + f(t)^2 g_{S^p} + h(t)^2 g_{S^q} on S^{n+1}, n = p + q.  The minimal orbit is
Sigma = S^p(f) x S^q(h), with lambda_1(Sigma) = min(p/f^2, q/h^2).  Does Ric >= n imply
lambda_1(Sigma) >= n?

(A) p = q = 1 (torus orbits in S^3): YES.  Let y be the distance from the circle where h = 0,
    u = -f'/f, v = h'/h.  Then
        G = h'^2 + h^2 + 2v/(u+v) h^2 (1 - uv)
    satisfies G(0) = 1, G = 2h^2 on Sigma, and G' <= 0 whenever Ric >= 2.  Hence 1/h^2 >= 2.
(B) p = 2, q = 1: NO.  An explicit smooth metric on the closed S^4 has Ric >= 2.23 and an embedded
    minimal S^2 x S^1 with lambda_1 < 2.2.  Certified below in exact rational arithmetic.
(C) Sequential linear programming looks for the smallest lambda_1/n in each orbit type.
"""
from fractions import Fraction as Fr
from math import comb
from multiprocessing import Pool

import numpy as np
from common import (AQUA, AXIS, BLUE, INK, INK2, ORANGE, draw_lines, figure, ref_line, render_mesh,
                    run, save)
from scipy.optimize import brentq, linprog


# ------------------------------------------------------------------ (A) torus orbits, Ric >= 2
def pointwise_check(N=2_000_000, seed=0):
    """Largest value of the sign-carrying factor of G' over random admissible curvatures."""
    rng = np.random.default_rng(seed)

    def slack():
        return np.where(rng.random(N) < 0.3, 0, 10 ** rng.uniform(-3, 2, N))
    v = 10 ** rng.uniform(-2, 1.5, N)
    u = v * rng.uniform(0, 1, N)
    K = u * v
    U = 2 - K + slack()
    W = np.maximum(2 - K, 2 - U) + slack()
    rho = U + W - 2
    E = (1 - K) * (v * v * (u + v) - U * v - u * W) - rho * v * v * (u + v)
    return (E / (1 + v ** 3 + np.abs(U * v) + np.abs(u * W))).max()


def torus_metric(seed):
    """Random T^2-invariant metric with Ric >= 2 near the circle h = 0, integrated to Sigma."""
    rng = np.random.default_rng(seed)
    amp = 10 ** rng.uniform(-1.6, 1.0, 2) * (rng.random(2) > 0.15)
    w, ph = rng.uniform(1, 12, (2, 3)), rng.uniform(0, 2 * np.pi, (2, 3))

    def slack(i, y):
        return amp[i] * max(0.0, 0.5 + np.sin(w[i] * y + ph[i]).sum() / 2)

    def rhs(y, s):
        u, v, lh = s
        K = u * v
        U = 2 - K + slack(0, y)
        W = max(2 - K, 2 - U) + slack(1, y)
        return np.array([U + u * u, -W - v * v, v])
    y = 1e-4
    s = np.array([(1 + slack(0, 0) / 2) * y, 1 / y, np.log(y)])
    out = []
    while True:
        u, v, lh = s
        h2 = np.exp(2 * lh)
        out.append((y, h2 * (v * v + 1 + 2 * v / (u + v) * (1 - u * v)), h2, u, v))
        if u >= v:                                    # interpolate the last step to u = v
            w = (v0 - u0) / (v0 - u0 + u - v)
            out[-1] = tuple(np.array(out[-2]) * (1 - w) + np.array(out[-1]) * w)
            break
        u0, v0 = u, v
        d = min(1e-3, 0.02 * y)
        k1 = rhs(y, s)
        k2 = rhs(y + d / 2, s + d / 2 * k1)
        k3 = rhs(y + d / 2, s + d / 2 * k2)
        k4 = rhs(y + d, s + d * k3)
        s = s + d / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
        y += d
    out = np.array(out)
    keep = np.unique(np.linspace(0, len(out) - 1, 120).astype(int))
    return dict(y=np.round(out[keep, 0] / out[-1, 0], 4), G=np.round(out[keep, 1], 6),
                lam=1 / out[-1, 2], worst_increase=np.diff(out[:, 1]).max())


# ------------------------------------------------------------------ (B) exact certificate on S^4
class Poly(tuple):
    """Dense polynomial with Fraction coefficients, lowest degree first."""
    def __new__(cls, c):
        return super().__new__(cls, [Fr(x) for x in c])

    def __add__(a, b):
        n = max(len(a), len(b))
        return Poly([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)])

    def __mul__(a, b):
        if not isinstance(b, Poly):
            return Poly([x * b for x in a])
        c = [Fr(0)] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                c[i + j] += x * y
        return Poly(c)

    def __sub__(a, b):
        return a + b * -1

    def d(a):
        return Poly([i * x for i, x in enumerate(a)][1:] or [0])

    def __call__(a, x):
        return sum(c * x ** i for i, c in enumerate(a))

    def divide(a, root):
        """Exact division by (x - root)."""
        q, r = [Fr(0)] * (len(a) - 1), Fr(0)
        for i in range(len(a) - 1, 0, -1):
            r = a[i] + r * root
            q[i - 1] = r
        assert a[0] + r * root == 0
        return Poly(q)


def positive_on(P, lo, hi, depth=12):
    """True if P > 0 on [lo, hi], proved by Bernstein coefficients with exact subdivision."""
    lo, hi, n = Fr(lo), Fr(hi), len(P) - 1
    S = Poly([0])
    base = Poly([1])
    for c in P:                                       # substitute x = lo + (hi - lo) s
        S = S + base * c
        base = base * Poly([lo, hi - lo])
    B = [sum(Fr(comb(i, k), comb(n, k)) * S[k] for k in range(i + 1)) for i in range(n + 1)]
    if min(B) > 0:
        return True
    if depth == 0 or min(B[0], B[-1]) <= 0:
        return False
    mid = (lo + hi) / 2
    return positive_on(P, lo, mid, depth - 1) and positive_on(P, mid, hi, depth - 1)


# f = cos t F(x), h = sin t H(x), x = cos^2 t, t in [0, pi/2]; F(0) = H(1) = 1 closes S^4 smoothly
F4 = Poly([1, Fr(-20, 25), Fr(16, 25), Fr(-5, 25)])
H4 = Poly([1]) - Poly([1, -1]) * Poly([1, -1]) * Poly([1, -1]) * Fr(1, 25)


def certificate(ric=Fr(223, 100), lam=Fr(22, 10), F=F4, H=H4, p=2, q=1):
    x, y, one = Poly([0, 1]), Poly([1, -1]), Poly([1])
    F1, H1 = F + x * F.d() * 2, H - y * H.d() * 2     # f' = -sin t F1, h' = cos t H1
    assert F(0) == 1 and H(1) == 1
    NF = (one - y * F1 * F1).divide(0)                # (1 - f'^2)/f^2 = NF/F^2
    NH = (one - x * H1 * H1).divide(1) * -1           # (1 - h'^2)/h^2 = NH/H^2
    U, W = F1 - y * F1.d() * 2, H1 + x * H1.d() * 2   # -f''/f = U/F, -h''/h = W/H
    c = F * F * H * H * ric
    R = {"Ric(dt)": U * F * H * H * p + W * H * F * F * q - c,
         "Ric(S^p)": U * F * H * H + NF * H * H * (p - 1) + F1 * H1 * F * H * q - c,
         "Ric(S^q)": W * H * F * F + NH * F * F * (q - 1) + F1 * H1 * F * H * p - c}
    ok = {k: positive_on(P, 0, 1) for k, P in R.items()}
    ok["f, h > 0"] = positive_on(F, 0, 1) and positive_on(H, 0, 1)
    mean = y * F1 * H * p - x * H1 * F * q            # same sign as the mean curvature of {t}
    a, b = Fr(5410, 10000), Fr(5415, 10000)
    ok["minimal orbit has 0.541 < cos^2 t < 0.5415"] = mean(a) * mean(b) < 0
    ok[f"q/h^2 < {float(lam)} there"] = positive_on(y * H * H * lam - Poly([q]), a, b)
    return ok


def explicit_profile(M=1200):
    t = (np.arange(M) + 0.5) / M * np.pi / 2
    x = np.cos(t) ** 2
    F, H = (np.polynomial.Polynomial([float(c) for c in P]) for P in (F4, H4))
    X, Y = np.polynomial.Polynomial([0, 1]), np.polynomial.Polynomial([1, -1])
    F1, H1 = F + 2 * X * F.deriv(), H - 2 * Y * H.deriv()
    f, h, fp, hp = np.cos(t) * F(x), np.sin(t) * H(x), -np.sin(t) * F1(x), np.cos(t) * H1(x)
    U, W = (F1 - 2 * Y * F1.deriv())(x) / F(x), (H1 + 2 * X * H1.deriv())(x) / H(x)
    S = -fp * hp / (f * h)
    ric = np.array([2 * U + W, U + (1 - fp ** 2) / f ** 2 + S, W + 2 * S])
    g = 2 * (Y * F1 * H) - X * H1 * F
    xs = brentq(g, 0.54, 0.55)
    return t, f, h, ric, xs, 1 / ((1 - xs) * H(xs) ** 2)


# ------------------------------------------------------------------ (C) sequential LP
def basis(t, Kc):
    k = np.arange(Kc)
    C, S = np.cos(2 * np.outer(t, k)), np.sin(2 * np.outer(t, k))
    c, s = np.cos(t)[:, None], np.sin(t)[:, None]
    return ((c * C, -s * C - 2 * c * k * S, -c * C + 4 * s * k * S - 4 * c * k * k * C),
            (s * C, c * C - 2 * s * k * S, -s * C - 4 * c * k * S - 4 * s * k * k * C))


def ricci(x, p, q, B):
    """The three Ricci eigenvalues on the grid and their Jacobian in the coefficients x = (a, b)."""
    Kc = len(x) // 2
    a, b, ((f0, f1, f2), (h0, h1, h2)) = x[:Kc], x[Kc:], B
    ell, dl, Z = b.sum(), np.r_[np.zeros(Kc), np.ones(Kc)], np.zeros_like(f0)
    f, fr, frr = f0 @ a, f1 @ a / ell, f2 @ a / ell ** 2
    h, hr, hrr = h0 @ b, h1 @ b / ell, h2 @ b / ell ** 2

    def d(w, J):
        return w[:, None] * J
    Jf, Jh = np.c_[f0, Z], np.c_[Z, h0]
    Jfr = np.c_[f1 / ell, Z] - np.outer(fr / ell, dl)
    Jhr = np.c_[Z, h1 / ell] - np.outer(hr / ell, dl)
    Jfrr = np.c_[f2 / ell ** 2, Z] - np.outer(2 * frr / ell, dl)
    Jhrr = np.c_[Z, h2 / ell ** 2] - np.outer(2 * hrr / ell, dl)
    U, JU = -frr / f, d(-1 / f, Jfrr) + d(frr / f ** 2, Jf)
    W, JW = -hrr / h, d(-1 / h, Jhrr) + d(hrr / h ** 2, Jh)
    A, D, X = (1 - fr ** 2) / f ** 2, (1 - hr ** 2) / h ** 2, -fr * hr / (f * h)
    JA = d(-2 * fr / f ** 2, Jfr) + d(-2 * A / f, Jf)
    JD = d(-2 * hr / h ** 2, Jhr) + d(-2 * D / h, Jh)
    JX = d(-hr / (f * h), Jfr) + d(-fr / (f * h), Jhr) + d(-X / f, Jf) + d(-X / h, Jh)
    return (np.concatenate([p * U + q * W, U + (p - 1) * A + q * X, W + (q - 1) * D + p * X]),
            np.vstack([p * JU + q * JW, JU + (p - 1) * JA + q * JX, JW + (q - 1) * JD + p * JX]))


def lambda_over_n(x, p, q):
    """q / (n h^2) on the minimal orbit."""
    Kc = len(x) // 2
    ts = np.linspace(0.02, np.pi / 2 - 0.02, 160)

    def H(t):
        (F, F1, _), (S, S1, _) = basis(np.atleast_1d(t), Kc)
        return p * (F1 @ x[:Kc]) / (F @ x[:Kc]) + q * (S1 @ x[Kc:]) / (S @ x[Kc:])
    v = H(ts)
    i = np.nonzero(v[:-1] * v[1:] < 0)[0][0]
    t = brentq(lambda s: H(s)[0], ts[i], ts[i + 1], xtol=1e-13)
    return q / ((basis(np.array([t]), Kc)[1][0] @ x[Kc:])[0] ** 2 * (p + q))


def minimise(arg):
    """Lower lambda_1/n by trust-region linear programs, keeping Ric >= n on a 160-point grid."""
    p, q, seed, iters = arg
    n, Kc, tr = p + q, 6, 0.1
    grid = [basis((np.arange(M) + 0.5) / M * np.pi / 2, Kc) for M in (160, 3000)]
    rng = np.random.default_rng(seed)
    x = np.zeros(2 * Kc)
    x[0] = x[Kc] = 1
    sgn = (-1.0) ** np.arange(Kc)
    if seed:
        while True:
            y = x + 0.25 * rng.normal(size=2 * Kc) / (1 + np.r_[np.arange(Kc), np.arange(Kc)]) ** 2
            y[0] += y[Kc:].sum() - sgn @ y[:Kc]
            if y[0] > 0 and (grid[1][0][0] @ y[:Kc]).min() > 0 and (
                    grid[1][1][0] @ y[Kc:]).min() > 0 and ricci(y, p, q, grid[1])[0].min() > 0:
                x = y * np.sqrt(ricci(y, p, q, grid[0])[0].min() / n)
                break
    eq = np.r_[sgn, -np.ones(Kc)][None]
    start = best = lambda_over_n(x, p, q)
    for _ in range(iters):
        g = np.array([(lambda_over_n(x + e, p, q) - lambda_over_n(x - e, p, q)) / 2e-6
                      for e in 1e-6 * np.eye(2 * Kc)])
        R, J = ricci(x, p, q, grid[0])
        while tr > 1e-5:
            bd = tr / np.r_[1 + np.arange(Kc), 1 + np.arange(Kc)]
            r = linprog(g, A_ub=-J, b_ub=R - n, A_eq=eq, b_eq=-(eq @ x), method="highs",
                        bounds=np.c_[-bd, bd])
            if r.status == 0:
                y = x + r.x
                lo = ricci(y, p, q, grid[0])[0].min()
                y = y * np.sqrt(min(lo, n) / n) if lo > 0 else y
                if lo > 0 and lambda_over_n(y, p, q) < best - 1e-8:
                    x, best, tr = y, lambda_over_n(y, p, q), min(1.5 * tr, 0.2)
                    break
            tr /= 2
        else:
            break
    fine = ricci(x, p, q, grid[1])[0].min()           # rescale so that Ric >= n on the fine grid
    return dict(p=p, q=q, seed=seed, start=start * n / min(fine, n) if not seed else start,
                best=best * n / min(fine, n), coeffs=x)


def compute():
    cert = certificate()
    t, f, h, ric, xs, lam = explicit_profile()
    out = dict(pointwise_max=pointwise_check(), certificate=cert,
               explicit=dict(min_ric=ric.min(), lambda1=lam, cos2t_sigma=xs))
    print("max of G' factor over 2e6 samples:", out["pointwise_max"])
    print("exact certificate:", cert)
    print("explicit S^4 metric:", out["explicit"])
    with Pool(3) as pool:
        tor = pool.map(torus_metric, range(400), chunksize=10)
        jobs = [(6, 1, 0, 60), (4, 1, 0, 60), (3, 1, 0, 60), (2, 2, 0, 60), (2, 1, 0, 60)]
        slp = pool.map(minimise, jobs + [(1, 1, s, 40) for s in range(1, 7)], chunksize=1)
    out["torus"] = dict(metrics=len(tor), min_lambda1=min(m["lam"] for m in tor),
                        worst_increase_of_G=max(m["worst_increase"] for m in tor), curves=tor[:70])
    out["slp"] = slp
    print({k: v for k, v in out["torus"].items() if k != "curves"})
    for r in slp:
        print(f"S^{r['p']} x S^{r['q']} seed {r['seed']}: {r['start']:.4f} -> {r['best']:.5f}")
    return out


def revolve(r, s, K=72):
    """Surface of revolution with radius r(s), s = arc length, centred at height 0."""
    dr = np.gradient(r, s)
    z = np.cumsum(np.r_[0, np.sqrt(np.clip(1 - ((dr[1:] + dr[:-1]) / 2) ** 2, 0, 1)) * np.diff(s)])
    a = np.linspace(0, 2 * np.pi, K + 1)
    V = np.stack([np.outer(r, np.cos(a)), np.outer(r, np.sin(a)), np.outer(z, np.ones(K + 1))], 2)
    i, j = (w.ravel() for w in np.meshgrid(np.arange(len(r) - 1), np.arange(K), indexing="ij"))
    a, b = i * (K + 1) + j, (i + 1) * (K + 1) + j
    q = np.c_[a, b, b + 1, a + 1]
    return V, np.vstack([q[:, :3], q[:, [0, 2, 3]]])


def draw(out):
    fig = figure("2 · How much ambient curvature does Yau's bound need?",
                 "Replace the round sphere by a symmetric metric with Ric ≥ n. For torus orbits in "
                 "S³ the bound λ₁ ≥ n survives, with a monotone quantity as proof. On S⁴ it fails, "
                 "with an explicit closed example.", (16, 10.4))
    ax = fig.add_axes([0.055, 0.53, 0.40, 0.32])
    for c in out["torus"]["curves"]:
        ax.plot(c["y"], 2 / np.array(c["G"]), color=BLUE, lw=1.1, alpha=0.4)
        ax.plot(1, c["lam"], "o", ms=5, color=BLUE, mec="white", mew=0.7, clip_on=False, zorder=4)
    ref_line(ax, 2, "round S³: constant n = 2", side="left", dy=-4)
    ax.set_yscale("log")
    ax.set_yticks([2, 3, 5, 10, 20], ["2", "3", "5", "10", "20"])
    ax.minorticks_off()
    ax.set(xlim=(0, 1), ylim=(1.7, 26), xlabel="position between the core circle (0) and Σ (1)",
           ylabel="running lower bound 2/G",
           title="S³, torus orbits, Ric ≥ 2: 70 random metrics, bound never drops")
    ax.text(0.985, 0.94, "dots: λ₁ in the φ-direction on Σ", transform=ax.transAxes, ha="right",
            color=INK2, fontsize=9.5)

    t, f, h, ric, xs, lam = explicit_profile()
    ts = np.arccos(np.sqrt(xs))
    scale = np.sqrt(ric.min() / 3)                    # normalise both metrics to min Ric = 3
    s = np.r_[0, t, np.pi / 2]
    round_ = (np.sin(s), np.cos(s), np.arctan(np.sqrt(0.5)))
    new = (scale * np.r_[0, h, 0.96], scale * np.r_[f[0], f, 0], ts)
    view = (-60, 24)
    fig.text(0.50, 0.862, "Two slices of S⁴ through the orbits S² × S¹ (both with min Ric = 3)",
             fontsize=12, fontweight="bold", color=INK)
    pair = (("round", round_, 1.0), ("explicit metric", new, scale))
    for col, (name, (hh, ff, t0), sc) in enumerate(pair):
        for row, (r, lab) in enumerate(((hh, "S¹-slice"), (ff, "S²-slice"))):
            ax = fig.add_axes([0.50 + 0.235 * col, 0.695 - 0.165 * row, 0.22, 0.155])
            V, T = revolve(r[::12], (sc * s)[::12])
            V = V * [1, 1, 1 if row == 0 else -1]
            V[..., 2] -= V[..., 2].mean()
            P = V.reshape(-1, 3)
            render_mesh(ax, P, T, color="#9dc8f7", view=view, ambient=0.5)
            i = int(np.argmin(np.abs(s[::12] - t0)))
            draw_lines(ax, [V[i]], view, ORANGE, 2.6)
            ax.set(xlim=(-1.6, 1.6), ylim=(-1.0, 1.0))
            k = np.interp(t0, s, r)
            ax.text(0.5, -0.05, f"{name}, {lab}: radius of Σ = {k:.3f}",
                    transform=ax.transAxes, ha="center", fontsize=9.5, color=INK2)

    ax = fig.add_axes([0.055, 0.075, 0.40, 0.33])
    deg = np.degrees(t)
    ax.plot(deg, ric[0], color=BLUE, label="Ric along dt (rises to 12)")
    ax.plot(deg, ric[2], color=AQUA, label="Ric along S¹")
    m = out["explicit"]
    ref_line(ax, m["min_ric"], f"smallest Ricci curvature {m['min_ric']:.3f}", side="right", dy=-13)
    ax.axhline(m["lambda1"], color=ORANGE, lw=2)
    ax.annotate(f"λ₁(Σ) = {m['lambda1']:.3f}, below the Ricci bound", (0.995, m["lambda1"]),
                xycoords=("axes fraction", "data"), ha="right", va="top", xytext=(0, -5),
                textcoords="offset points", fontsize=9.5, color=INK2)
    ax.text(0.015, 0.76, f"Ric along S² is at least {ric[1].min():.2f} (off scale)", color=INK2,
            transform=ax.transAxes, fontsize=9.5)
    ax.set(xlim=(0, 90), ylim=(2.16, 2.46), xlabel="t (degrees)", ylabel="Ricci eigenvalues",
           title="The explicit S⁴ metric: all Ricci curvatures lie above λ₁(Σ)")
    ax.legend(loc="upper left", fontsize=9.5)

    ax = fig.add_axes([0.55, 0.075, 0.42, 0.33])
    rows = {}
    for r in out["slp"]:
        rows.setdefault((r["p"], r["q"]), []).append(r["best"])
    order = [(1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (2, 2)]
    sup = str.maketrans("12346", "¹²³⁴⁶")
    for i, k in enumerate(order):
        v = min(rows[k])
        c = AQUA if k == (1, 1) else ORANGE
        ax.plot([i, i], [1, v], color=AXIS, lw=1.5, zorder=1)
        ax.plot(i, v, "o", ms=11, color=c, mec="white", mew=1.5, zorder=3)
        ax.annotate(f"{v:.3f}", (i, v), xytext=(0, 9 if k == (1, 1) else -18),
                    textcoords="offset points", ha="center", color=INK, fontsize=10)
    ref_line(ax, 1, "λ₁ = n", side="right")
    ax.plot([], [], "o", ms=9, color=AQUA, label="proved: cannot go below 1")
    ax.plot([], [], "o", ms=9, color=ORANGE, label="lowest value found (not a proven minimum)")
    ax.set_xticks(range(len(order)), [f"S{str(p).translate(sup)}×S{str(q).translate(sup)}\n"
                                      f"in dim {p + q + 1}"
                                      for p, q in order])
    ax.set(ylim=(0.86, 1.045), ylabel="smallest λ₁(Σ)/n with Ric ≥ n",
           title="Only the torus case is rigid")
    ax.grid(axis="x", visible=False)
    ax.legend(loc="lower left", fontsize=9.5)
    save(fig, "m02_ricci_threshold")


if __name__ == "__main__":
    run("m02_ricci_threshold", compute, draw)
