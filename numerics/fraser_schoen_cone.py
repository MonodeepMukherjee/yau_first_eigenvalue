"""Fraser-Schoen checks: cone Steklov spectra and the critical catenoid.

(a) Radial-angular Steklov spectrum of the cone C(Sigma) in B^{n+2}: a Laplace eigenvalue
    lambda of Sigma^n gives the Steklov eigenvalue
        sigma = (-(n-1) + sqrt((n-1)^2 + 4 lambda)) / 2
    of the homogeneous harmonic extension r^sigma u. Applied to the Lawson mesh spectra in
    benchmarks/yau_lawson_lambda1.jsonl and to exact Clifford spectra. Yau <=> sigma_1 = 1.
(b) Critical catenoid in B^3: root t0 of coth t = t, Steklov spectrum (Fourier modes are exact
    in the conformal coordinates (t, theta)), and the free-boundary Jacobi form
        Q(phi) = int (|grad phi|^2 - |A|^2 phi^2) - int_{dM} phi^2
    discretized by P1 finite elements in t per Fourier mode k (multiplicity 2 for k >= 1).
    Index and nullity are counted; translation support functions <e_a, nu> and rotation
    fields <K x, nu> are tested against the Robin condition d_eta phi = phi.
(c) Results go to benchmarks/fraser_schoen_checks.jsonl.

Only numpy / scipy.
"""
import json
import math
from pathlib import Path

import numpy as np
from scipy.linalg import eigh
from scipy.optimize import brentq

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "benchmarks" / "fraser_schoen_checks.jsonl"


def steklov_of(n, lam):
    return (-(n - 1) + math.sqrt((n - 1) ** 2 + 4 * lam)) / 2


def clifford_spectrum(n, k, top=6):
    vals = set()
    for i in range(top):
        for j in range(top):
            lam = n / k * i * (i + k - 1) + n / (n - k) * j * (j + n - k - 1)
            vals.add(round(lam, 12))
    return sorted(vals)[:10]


def cone_records():
    recs = []
    path = ROOT / "benchmarks" / "yau_lawson_lambda1.jsonl"
    if path.exists():
        for line in path.read_text().splitlines():
            d = json.loads(line)
            lams = [x for x in d["lambda"] if x >= d["lambda1"] - 1e-12][:8]
            sig = [steklov_of(2, x) for x in lams]
            ok_mesh = d.get("plateau_converged", True) and d.get("genus_mesh") == d.get(
                "genus_expected")
            recs.append({"check": "cone_steklov_lawson", "m": d["m"], "k": d["k"], "n": 2,
                         "vertices": d["vertices"], "lambda1": lams[0], "sigma": sig,
                         "sigma1": sig[0], "sigma1_minus_1": sig[0] - 1,
                         "mesh_ok": bool(ok_mesh), "pass": abs(sig[0] - 1) < 0.02})
    for n, k in [(2, 1), (3, 1), (4, 2)]:
        lams = [x for x in clifford_spectrum(n, k) if x > 0]
        sig = [steklov_of(n, x) for x in lams]
        recs.append({"check": "cone_steklov_clifford", "n": n, "k": k, "lambda": lams[:6],
                     "sigma": sig[:6], "sigma1": sig[0], "pass": abs(sig[0] - 1) < 1e-12})
    for n in range(1, 9):  # identity sigma(n) = 1 and sigma(sigma + n - 1) = lambda
        s = steklov_of(n, n)
        recs.append({"check": "steklov_of_n", "n": n, "sigma": s, "pass": abs(s - 1) < 1e-12})
    return recs


def catenoid_records(N=800, kmax=4):
    t0 = brentq(lambda t: t * math.tanh(t) - 1, 0.5, 3.0)
    c = 1.0 / t0  # boundary length element ds = c dtheta; unit conormal = t0 d/dt
    recs = [{"check": "critical_catenoid_t0", "t0": t0, "coth_t0_minus_t0": 1 / math.tanh(t0) - t0,
             "radius_scale": math.cosh(t0) ** 2 / math.sinh(t0),
             "pass": abs(1 / math.tanh(t0) - t0) < 1e-12}]

    # Steklov spectrum: mode k, even cosh(kt) -> t0 k tanh(k t0), odd -> t0 k coth(k t0);
    # k = 0: constant (0) and t (t0 * 1/t0 = 1).
    sig = [(0.0, 1)]
    sig.append((1.0, 1))  # u = t  (x_3)
    for k in range(1, kmax + 1):
        sig.append((t0 * k * math.tanh(k * t0), 2))
        sig.append((t0 * k / math.tanh(k * t0), 2))
    sig.sort()
    mult1 = sum(m for s, m in sig if abs(s - 1) < 1e-10)
    recs.append({"check": "critical_catenoid_steklov", "sigma": [s for s, _ in sig[:7]],
                 "sigma1": sorted(s for s, _ in sig if s > 1e-12)[0], "mult_sigma1": mult1,
                 "pass": abs(sorted(s for s, _ in sig if s > 1e-12)[0] - 1) < 1e-12
                 and mult1 == 3})

    # Free-boundary Jacobi form per Fourier mode (P1 FEM on [-t0, t0], weight dt dtheta).
    t = np.linspace(-t0, t0, N + 1)
    h = t[1] - t[0]
    index, nullity, per_mode = 0, 0, {}
    for k in range(0, kmax + 1):
        K = np.zeros((N + 1, N + 1))
        M = np.zeros((N + 1, N + 1))
        for e in range(N):
            tm = 0.5 * (t[e] + t[e + 1])
            w = k * k - 2 / math.cosh(tm) ** 2
            ke = np.array([[1, -1], [-1, 1]]) / h + w * h / 6 * np.array([[2, 1], [1, 2]])
            me = h / 6 * np.array([[2, 1], [1, 2]])
            K[e:e + 2, e:e + 2] += ke
            M[e:e + 2, e:e + 2] += me
        # Conformal invariance: in (t, theta) the Dirichlet energy and |A|^2 dA = 2 sech^2 t
        # are flat; the boundary term int_{dM} phi^2 ds is (1/t0) int phi^2 dtheta per end.
        K[0, 0] -= c
        K[-1, -1] -= c
        mu = eigh(K, M, eigvals_only=True)
        tol = 1e-3  # FEM error of the zero mode is O(h^2) ~ 2e-6
        neg = int(np.sum(mu < -tol))
        zero = int(np.sum(np.abs(mu) <= tol))
        mult = 1 if k == 0 else 2
        index += mult * neg
        nullity += mult * zero
        per_mode[k] = {"lowest": mu[:3].tolist(), "neg": neg, "zero": zero}
    recs.append({"check": "critical_catenoid_fb_index", "N": N, "per_mode": per_mode,
                 "index": index, "nullity": nullity, "expected_index": 4,
                 "pass": index == 4})

    # Robin test d_eta phi = phi at t = t0 (unit conormal t0 d/dt).
    # nu = (cos th, sin th, -sinh t)/cosh t. Translation e3: phi = -tanh t (mode 0);
    # translation e1: phi = cos th / cosh t (mode 1). Rotation about e1: <e1 x X, nu> is,
    # up to the scale, cos/sin th * (t / cosh t + sinh t) ... evaluated numerically below.
    def robin(f, df):
        return t0 * df(t0) - f(t0)
    tr3 = robin(lambda s: -math.tanh(s), lambda s: -1 / math.cosh(s) ** 2)
    tr1 = robin(lambda s: 1 / math.cosh(s), lambda s: -math.tanh(s) / math.cosh(s))
    # rotation about e1 in the (x2, x3)-plane: K X = (0, -x3, x2), X = (cosh t cos, cosh t sin, t)
    # <(0, -t, cosh t sin), (cos, sin, -sinh t)> / cosh t
    #   = (-t sin th - sinh t cosh t sin th) / cosh t = -sin th (t + sinh t cosh t)/cosh t
    rot = robin(lambda s: (s + math.sinh(s) * math.cosh(s)) / math.cosh(s),
                lambda s: (1 + math.cosh(2 * s)) / math.cosh(s)
                - (s + math.sinh(s) * math.cosh(s)) * math.sinh(s) / math.cosh(s) ** 2)
    recs.append({"check": "critical_catenoid_jacobi_fields",
                 "robin_residual_translation_e3": tr3, "robin_residual_translation_e1": tr1,
                 "robin_residual_rotation_e1": rot,
                 "note": "translations violate d_eta phi = phi; rotation fields satisfy it",
                 "pass": abs(rot) < 1e-10 and abs(tr3) > 1e-3})
    return recs


def main():
    recs = cone_records() + catenoid_records()
    with OUT.open("w") as f:
        for r in recs:
            f.write(json.dumps(r) + "\n")
    for r in recs:
        print(r["check"], "PASS" if r["pass"] else "FAIL",
              {k: v for k, v in r.items() if k in ("sigma1", "index", "nullity", "t0", "n")})


if __name__ == "__main__":
    main()
