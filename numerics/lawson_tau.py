"""Spectra of Lawson's ruled minimal surfaces tau_{m,k} in S^3, and the bounds of the report.

    tau_{m,k}(x, y) = (e^{imx} cos y, e^{ikx} sin y),   gcd(m, k) = 1,  m >= k >= 1,
    metric w(y)^2 dx^2 + dy^2,   w^2 = m^2 cos^2 y + k^2 sin^2 y.

Modes e^{ijx} u(y) solve -(w u')' + j^2 u / w = lam w u, with u(s y) = (-1)^j u(y), where
(x + pi, y) ~ (x, s y):  s y = y + pi (m, k odd: torus), -y (m even), pi - y (k even), the last
two being Klein bottles.  Solved by a Fourier-Galerkin method.

The same equation with real a, b > 0 in place of m, k and s y = y + pi belongs to the embedded
minimal torus T_{a,b} in the sphere with cone angles 2 pi a, 2 pi b along two circles (`cone`).

Usage: python3 numerics/lawson_tau.py      writes results_lawson_tau/lawson_tau.json
"""
import json
import pathlib
from concurrent.futures import ProcessPoolExecutor
from math import gcd, isqrt

import numpy as np
from scipy.linalg import eigh
from scipy.special import ellipe, ellipk

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = ROOT / "results_lawson_tau"


def weight(m, k, y):
    return np.sqrt((m * np.cos(y)) ** 2 + (k * np.sin(y)) ** 2)


def kind(m, k):
    return "torus" if m % 2 and k % 2 else "klein"


def sector_basis(m, k, j, nmax, torus=False):
    """Frequencies of the cosines and sines that satisfy the deck condition of sector j."""
    n, o = np.arange(nmax + 1), j % 2
    if torus or (m % 2 and k % 2):
        c = s = n % 2 == o
    elif m % 2 == 0:
        c, s = np.full(len(n), o == 0), np.full(len(n), o == 1)
    else:
        c, s = n % 2 == o, n % 2 != o
    return n[c], n[s & (n > 0)]


def sector(m, k, j, nmax=None, vectors=False, torus=False):
    """Eigenvalues (and Fourier coefficients) of sector j."""
    nmax = nmax or max(48, 8 * m // k + 24)
    nq = 8 * nmax
    y = 2 * np.pi * np.arange(nq) / nq
    w = weight(m, k, y)
    nc, ns = sector_basis(m, k, j, nmax, torus)
    B = np.vstack([np.cos(np.outer(nc, y)), np.sin(np.outer(ns, y))])
    D = np.vstack([-nc[:, None] * np.sin(np.outer(nc, y)), ns[:, None] * np.cos(np.outer(ns, y))])
    K, M = (D * w) @ D.T + j * j * (B / w) @ B.T, (B * w) @ B.T
    if not vectors:
        return eigh(K, M, eigvals_only=True)
    lam, V = eigh(K, M)
    return lam, V, nc, ns


def mode(m, k, j, i):
    """The i-th mode of sector j as (eigenvalue, callable u(y)), normalized to max |u| = 1."""
    lam, V, nc, ns = sector(m, k, j, vectors=True)
    v = V[:, i]

    def u(y):
        y = np.asarray(y, float)
        return np.cos(np.multiply.outer(y, nc)) @ v[:len(nc)] \
            + np.sin(np.multiply.outer(y, ns)) @ v[len(nc):]
    t = u(np.linspace(0, 2 * np.pi, 2001))
    s = t[np.argmax(abs(t))]
    return lam[i], lambda y: u(y) / s


def spectrum(m, k, top=2.5):
    """All eigenvalues below `top` with multiplicity, as sorted (lam, j, i)."""
    ev, j = [], 0
    while j * j < top * m * m:           # sector j lies above j^2 / m^2
        ev += [(v, j, i) for i, v in enumerate(sector(m, k, j)) if v < top
               for _ in range(1 if j == 0 else 2)]
        j += 1
    return sorted(ev)


def bounds(m, k):
    """The explicit bounds of the report: a = int 1/w, b = int w over a quarter period, c = 4a/b."""
    F = float(np.arccosh(m / k))
    neck = float(np.tanh(F) / F) if F else 1.0
    q = 1 - (k / m) ** 2
    a = float(ellipk(q)) / m
    c = 4 * a / (m * float(ellipe(q)))            # Rayleigh quotient of e^{2ix}
    sharp = c / (1 + 4 * a * a)
    y = 2 * np.pi * np.arange(8192) / 8192
    w = weight(m, k, y)
    j = m % 2                                     # e^{ijx} cos y is a function on the surface
    cos = 2 - (m * m - j) * (np.cos(y) ** 2 / w).sum() / (np.cos(y) ** 2 * w).sum()
    return dict(F=F, neck=neck, sharp=sharp, upper_e2=c, upper_cos=float(cos),
                lower=min(max(4 / m**2, sharp), neck) if m > 1 else 2.0,
                upper=min(c, float(cos)))


def cone(a, b):
    """First eigenvalue of T_{a,b} and the sector it belongs to."""
    a, b = max(a, b), min(a, b)
    nmax, best, j = max(40, int(9 * a / b) + 24), (np.inf, 0), 0
    while j * j < a * a * min(best[0], 4.1):
        ev = sector(a, b, j, nmax, torus=True)
        best = min(best, (float(ev[1 if j == 0 else 0]), j))
        j += 1
    return best


def row(mk):
    m, k = mk
    ev = spectrum(m, k)
    lam = np.array([e[0] for e in ev])
    mu = None if m % 2 else float(sector(m, k, 0)[1])
    return dict(m=m, k=k, kind=kind(m, k), lambda1=float(lam[1]), j1=ev[1][1],
                mult1=int((abs(lam - lam[1]) < 1e-8).sum()), index_of_2=int((lam < 2 - 1e-7).sum()),
                penskoi=2 * (isqrt(m * m + k * k) // 2) + m + k - 1,
                err_at_2=float(abs(lam - 2).min()), mu0=mu,
                area=float(4 * np.pi * m * ellipe(1 - (k / m) ** 2)), **bounds(m, k))


def main(mmax=24):
    pairs = [(m, k) for m in range(1, mmax + 1) for k in range(1, m + 1) if gcd(m, k) == 1]
    with ProcessPoolExecutor() as ex:
        rows = list(ex.map(row, pairs, chunksize=4))
    imm = [r for r in rows if r["m"] > 1]
    side = np.geomspace(1 / 4, 4, 24)
    with ProcessPoolExecutor() as ex:
        grid = [(a, b) for a in side for b in side if b <= a]
        lam = np.array([v for v, _ in ex.map(cone, *zip(*grid), chunksize=8)])
    big, small = np.array(grid).T
    chk = dict(
        surfaces=len(rows), tori=sum(r["kind"] == "torus" for r in rows),
        cone_tori=len(grid), cone_threshold=bool(((lam >= 2 - 1e-9) == (big <= 1)).all()),
        cone_bound=bool((lam >= np.minimum(1 + 1 / big**2, 2 + 2 * (small / big) ** 2) - 1e-9)
                        [big <= 1].all()),
        max_err_at_2=max(r["err_at_2"] for r in rows),
        bounds_hold=all(r["lower"] <= r["lambda1"] + 1e-9 and r["lambda1"] <= r["upper"] + 1e-9
                        for r in rows if r["m"] > 1),
        worst_upper_over_lower=max(r["upper"] / r["lower"] for r in imm),
        upper_over_lower_m24=max(r["upper"] / r["lower"] for r in imm if r["m"] == mmax),
        penskoi_index=all(r["index_of_2"] == r["penskoi"] for r in rows),
        penskoi_fail=[(r["m"], r["k"]) for r in rows if r["index_of_2"] != r["penskoi"]],
        lambda1_is_2=[(r["m"], r["k"]) for r in rows if abs(r["lambda1"] - 2) < 1e-6],
        above_choi_wang=[(r["m"], r["k"], r["lambda1"]) for r in imm if r["lambda1"] >= 1])
    OUT.mkdir(exist_ok=True)
    (OUT / "lawson_tau.json").write_text(json.dumps(dict(checks=chk, rows=rows), indent=1))
    print(json.dumps(chk, indent=1))
    for r in rows[:16]:
        print(r["m"], r["k"], r["kind"], "lambda1 %.5f  sector %d  in [%.4f, %.4f]  lambda_%d = 2" % (
            r["lambda1"], r["j1"], r["lower"], r["upper"], r["index_of_2"]))


if __name__ == "__main__":
    main()
