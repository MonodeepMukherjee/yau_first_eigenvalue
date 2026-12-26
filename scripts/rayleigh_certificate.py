#!/usr/bin/env python3
"""Numeric -> formal: rational certificates for lambda_1 = n, checked by the Lean kernel.

For O(p+1) x O(q+1) the script takes the closed embedded profile curve that leaves the mirror z = 0
orthogonally, and does three things.

1. Screen (floating point, not trusted): shoot for the curve.
2. Enclose (interval arithmetic, numerics/dip_rigorous.py): a sign change of the end residual proves
   that a curve exists in a bracket of width 1e-22. For every curve in the bracket, enclose the
   length L of the half z >= 0 and bound the orbit volume V = r0^p r1^q on N mesh intervals.
3. Certify (exact fractions): Riccati sequences for the discrete problem, and the discretization
   error eps. Everything is rounded in the safe direction.

The output is YauFirstEigenvalue/Inequalities/ProfileCertificates.lean. Lean checks step 3 and proves
that it implies lambda_1 = n for every curve within the bounds. Step 2 is trusted to this script: in
Lean it is the hypothesis `Encloses`.

Usage: python3 scripts/rayleigh_certificate.py [--check]   (--check compares with the file on disk)
"""
import argparse
import math
import os
import pathlib
import sys
from fractions import Fraction as Q
from multiprocessing import Pool

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "numerics"))
import flint  # noqa: E402
import numpy as np  # noqa: E402
from flint import arb  # noqa: E402

import cohomogeneity_one as C1  # noqa: E402
import dip_rigorous as R  # noqa: E402

OUT = ROOT / "YauFirstEigenvalue" / "Inequalities" / "ProfileCertificates.lean"
CASES = [(1, 2), (1, 3), (2, 5)]
MESHES = (16, 24, 32, 48, 64)
SUBS = (4, 8, 16, 32)        # interval steps per mesh interval; more if a step fails


class StepFailed(ArithmeticError):
    pass


def half_curve(p, q):
    """The half curve z >= 0 as an object of dip_rigorous, with a refined starting angle."""
    angles = np.linspace(0.02, math.pi / 2 - 0.02, 160)
    cands = [c for c in C1.find_tori((p, q), angles) if C1.embedded(c)]
    if not cands:
        raise ArithmeticError(f"no embedded closed curve found for {(p, q)}")
    fl = min(cands, key=lambda c: c.L)
    y = fl.A.y[:, 0]
    c = object.__new__(R.Curve)
    one, zero = arb(1), arb(0)
    c.roots, c.mult = [[one, zero, zero], [zero, one, zero]], [p, q]
    c.u, c.w, c.mu = [one, zero, zero], [zero, one, zero], [zero, zero, one]
    c.t, c.T = math.atan2(y[1], y[0]), arb(float(fl.A.t[-1]) + 1e-7)
    c.refine()
    return c


def enclose(c, N, SUB):
    """(L_hi, [(lo, hi)]) with L <= L_hi and lo <= V <= hi on the N mesh intervals."""
    lo, hi = c.t - R.HALF, c.t + R.HALF
    rl, rh = c.residual(lo)[0], c.residual(hi)[0]
    if not ((rl < 0 and rh > 0) or (rl > 0 and rh < 0)):
        raise ArithmeticError("no sign change of the residual")
    box = lo.union(hi)
    dt = c.crossing(box)[1]
    if not abs(dt) < arb(10) ** -12:
        raise ArithmeticError("length not enclosed")
    # one extra step past T covers the uncertainty of L; so does the overlap of the unions below
    f, M = R.Field(c.roots, c.mult), N * SUB
    h, y, vols = c.T / M, c.start(box), []
    for i in range(M + 1):
        s = R.step(f, y, h)
        if s is None:
            raise StepFailed
        y, B = s
        if i < M:                            # the curve stays on one side of the mirror
            ok = B[5] > 0 if i == 0 else B[5] < 0 if i == M - 1 else B[2] > 0
            if not (ok and B[0] > 0 and B[1] > 0):
                raise ArithmeticError("half curve not certified")
        vols.append(B[0] ** c.mult[0] * B[1] ** c.mult[1])
    out = []
    for i in range(N):
        part = vols[max(0, i * SUB - 1):(i + 1) * SUB + 1]
        a = min(float(v.lower()) for v in part) * (1 - 1e-12)
        b = max(float(v.upper()) for v in part) * (1 + 1e-12)
        out.append((down(a, 10 ** 5), up(b, 10 ** 5)))
    return float((c.T + dt).upper()) * (1 + 1e-12), out


def down(x, den):
    return Q(math.floor(Q(x) * den), den)


def up(x, den):
    return Q(math.ceil(Q(x) * den), den)


def certificate(n, L_hi, vols):
    """Exact certificate for the bound n, or None if the mesh is too coarse."""
    N, den = len(vols), 10 ** 5
    h = up(Q(L_hi) / N, 10 ** 7)
    eps = up(max(b * h ** 2 / (4 * a) for a, b in vols), 10 ** 6)
    if n * eps >= 1:
        return None
    lam = up(Q(n) / (1 - n * eps), 10 ** 3)
    kap = [a / h for a, _ in vols]
    r = [lam * (b * h / 2) for _, b in vols]
    A, B = [Q(0)], [Q(0)]
    for i in range(N):                       # from the left, as far as the pivots stay positive
        piv = kap[i] - r[i] + A[-1]
        if piv <= 0:
            break
        A.append(down(kap[i] - r[i] - kap[i] ** 2 / piv, den))
    for i in reversed(range(N)):             # from the right
        piv = kap[i] - r[i] - B[-1]
        if piv <= 0:
            break
        B.append(up(kap[i] ** 2 / piv - (kap[i] - r[i]), den))
    j_hi, j_lo = len(A) - 1, N - (len(B) - 1)
    if j_lo > j_hi:
        return None
    j = (j_lo + j_hi) // 2
    A = A[:j + 1]
    B = [Q(0)] * j + B[:N - j + 1][::-1]
    cert = {"N": N, "j": j, "h": h, "lam": lam, "eps": eps, "lo": [a for a, _ in vols],
            "hi": [b for _, b in vols], "A": A, "B": B}
    assert valid(cert, n)
    return cert


def valid(K, n):
    """The Lean predicate `Certificate.Valid`, in exact arithmetic."""
    get = lambda x, i: x[i] if i < len(x) else Q(0)  # noqa: E731

    def edge(F, i):
        k, r = get(K["lo"], i) / K["h"], K["lam"] * (get(K["hi"], i) * K["h"] / 2)
        P = k - r - get(F, i + 1)
        return P > 0 and k ** 2 <= P * (k - r + get(F, i))
    N, j = K["N"], K["j"]
    return (N > 0 and j <= N and K["h"] > 0 and K["lam"] > 0 and K["eps"] > 0
            and n * (1 / K["lam"] + K["eps"]) <= 1 and get(K["A"], 0) == 0 and get(K["B"], N) == 0
            and all(K["lo"][i] > 0 and K["hi"][i] > 0
                    and K["hi"][i] * K["h"] ** 2 <= K["eps"] * 4 * K["lo"][i] for i in range(N))
            and all(edge(K["A"], i) for i in range(j)) and all(edge(K["B"], i) for i in range(j, N)))


def build(case):
    flint.ctx.prec = R.PREC
    p, q = case
    c = half_curve(p, q)
    for N in MESHES:
        for sub in SUBS:
            try:
                L_hi, vols = enclose(c, N, sub)
                break
            except StepFailed:
                continue
        else:
            raise ArithmeticError("interval steps fail on every subdivision")
        K = certificate(1 + p + q, L_hi, vols)
        if K:
            return {**K, "p": p, "q": q, "n": 1 + p + q, "L": L_hi, "angle": float(c.t)}
    raise ArithmeticError(f"no certificate for {case} with N <= {MESHES[-1]}")


def rat(x):
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def lst(xs):
    lines, cur = [], "    "
    for k, x in enumerate(xs):
        t = rat(x) + ("," if k + 1 < len(xs) else "]")
        if len(cur) + len(t) + 1 > 98:
            lines.append(cur.rstrip())
            cur = "    "
        cur += t + " "
    return "[\n" + "\n".join(lines + [cur.rstrip()])


HEAD = '''module

public import YauFirstEigenvalue.Inequalities.RayleighCertificate

/-!
# Certified closed profile curves

Generated by `scripts/rayleigh_certificate.py`; do not edit by hand.

For each pair `(p, q)` below, `certPQ` holds rational bounds on the orbit volume of the closed
embedded minimal hypersurface `S^p × S^q × S¹ ⊂ S^(p+q+2)`. As `p ≠ q`, no symmetry exchanges the
two radii, so `isLeast_rayleigh_of_exchange` does not apply. The kernel checks `Certificate.Valid`, and
`λ₁ = p + q + 1` follows for **every** half curve within the bounds.

That a minimal curve lies within the bounds is the hypothesis `Encloses`. It is proved by interval
arithmetic in the script, not in Lean.
-/

@[expose] public section

open Set

namespace YauFirstEigenvalue.RayleighCertificate

open CohomogeneityOne CohomogeneityOne.MinimalProfile

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {L : ℝ}
'''


def lean(Ks):
    out = [HEAD]
    for K in Ks:
        p, q, n = K["p"], K["q"], K["n"]
        nm = f"cert{p}{q}"
        out.append(f'''
/-- Bounds for `(p, q) = ({p}, {q})`: half length `{K["L"]:.6f}`, start at the angle
`{K["angle"]:.6f}` on the mirror. -/
def {nm} : Certificate where
  N := {K["N"]}
  j := {K["j"]}
  h := {rat(K["h"])}
  lam := {rat(K["lam"])}
  eps := {rat(K["eps"])}
  lo := {lst(K["lo"])}
  hi := {lst(K["hi"])}
  A := {lst(K["A"])}
  B := {lst(K["B"])}

theorem {nm}_valid : {nm}.Valid {n} := by decide +kernel

/-- `λ₁ = {n}` for `S^{p} × S^{q} × S¹ ⊂ S^{n + 1}`, over all test functions of mean zero. -/
theorem isLeast_rayleigh_{nm} (C : MinimalProfile ![{p}, {q}, 0] L)
    (O : OrbitForm ![{p}, {q}, 0] H) (hC : C.IsHalfCurve 2) (hV : {nm}.Encloses C.V L) :
    IsLeast {{R : ℝ | ∃ u du v dv, C.IsTest O u du ∧ C.IsTest O v dv ∧ u 0 = v 0 ∧ u L = v L ∧
      C.mean O u + C.mean O v = 0 ∧ 0 < C.mass u + C.mass v ∧
      R = (C.energy O u du + C.energy O v dv) / (C.mass u + C.mass v)}} {n} := by
  have hd : dim ![{p}, {q}, 0] = {n} := by decide
  have h := isLeast_rayleigh_of_certificate C O hC (hd ▸ {nm}_valid) hV
  rwa [hd] at h
''')
    out.append("\nend YauFirstEigenvalue.RayleighCertificate\n")
    return "".join(out)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true")
    a = ap.parse_args()
    with Pool(min(len(CASES), os.cpu_count() or 1)) as pool:
        Ks = pool.map(build, CASES)
    for K in Ks:
        print(f"(p,q)=({K['p']},{K['q']}) n={K['n']} N={K['N']} j={K['j']} L<={K['L']:.8f} "
              f"lam={float(K['lam']):.4f} eps={float(K['eps']):.5f}")
    text = lean(Ks)
    if a.check:
        same = OUT.read_text() == text
        print("[PASS] file is up to date" if same else "[FAIL] file differs")
        return 0 if same else 1
    OUT.write_text(text)
    print(f"wrote {OUT.relative_to(ROOT)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
