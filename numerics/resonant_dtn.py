"""Resonant two-sided Dirichlet-to-Neumann operator M of minimal surfaces in S^3 (n = 2).

M u = jump of the normal derivative of the extension -Lap f = 3 f, f|Sigma = u.  M kills the
coordinates; on their complement M = S^{-1}, S the single layer at mu = 3.  Reported:
  s11    = <S 1, 1>/|Sigma|, <= 0 by the Hessian identity n <S1,1> = -int |tracefree Hess|^2;
  M spectrum on L^2 (theorem: one negative eigenvalue, kernel = coordinates);
  bulk   = min int|grad F|^2 / int F^2 over int_Sigma F = 0, from spherical harmonics only
           (independent of S; theorem: exactly 3);
  c_star = min over int u = 0, u _|_ x_i of (int|grad u|^2 - 2u^2)/<M u, u>.  c_star > 0 is
           equivalent to lambda_1 = 2 with only coordinate eigenfunctions;
  window = all c with -Lap - 2 >= c M on every u, constants included.
Reuses the .npz files of hessian_resonance.py (run that first; a minute on 4 cores)."""
import os
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import json
import pathlib
import sys
from multiprocessing import Pool

import numpy as np
from scipy.linalg import eigh
from scipy.optimize import brentq

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path[:0] = [str(ROOT / "numerics"), str(ROOT / "scripts")]
import lawson_spectrum as L  # noqa: E402

SRC, OUT = ROOT / "results_hessian", ROOT / "results_dtn"
KMAX = 20  # higher degrees are not resolved by the coarse meshes; their tail is added


def harmonic_weights(X, T):
    """B_k = sum over degree-k harmonics of (int_Sigma Y)^2
           = (k+1)/(2 pi^2) int int sin((k+1) rho)/sin(rho)."""
    a = np.bincount(T.ravel(), np.repeat(L.fem_area(X, T) / 3, 3), len(X))
    B = np.zeros(KMAX + 1)
    for i in range(0, len(X), 64):
        c = X[i:i + 64] @ X.T
        c *= 2
        p, q = np.ones_like(c), c.copy()  # Chebyshev U_0, U_1 in place
        for k in range(KMAX + 1):
            B[k] += a[i:i + 64] @ (p @ a) * (k + 1) / (2 * np.pi ** 2)
            np.subtract(c * q, p, out=p)
            p, q = q, p
    return B


def tail(area):
    """sum over k > KMAX of B_k/k^2 with the local limit B_k -> |Sigma|/pi."""
    return area / (np.pi * (KMAX + 1))


def bulk_min(B, extra=0.0):
    """Smallest eigenvalue of -Lap on S^3 under sum_k b_k F_k = 0: the first root of
    sum B_k/(k(k+2) - x) = 0, capped at 3 when the degree-1 part B_1 vanishes."""
    k = np.arange(len(B))
    e = k * (k + 2.0)

    def h(x, use):
        return float((B[use] / (e[use] - x)).sum()) + extra
    if B[1] < 1e-8 * B[0]:
        use = k != 1
        return 3.0 if h(3.0, use) <= 0 else brentq(h, 1e-6, 3.0, args=(use,))
    return brentq(h, 1e-6, 3 - 1e-9, args=(k >= 0,))


def study(job):
    path, coarse = job
    z, y = np.load(path), np.load(coarse)
    X, T, lam, S3, S0 = (z[q] for q in ("X", "T", "lam", "S3", "S0"))
    rest = z["rest"]
    r = np.r_[0, rest]
    rec = dict(name=path.stem.rsplit("_", 1)[0], file=path.stem, V=len(X), lam_next=float(
        lam[rest].min()), s11=float(S3[0, 0]))
    B = harmonic_weights(y["X"], y["T"])
    k = np.arange(KMAX + 1)
    keep = k != 1
    area = L.fem_area(y["X"], y["T"]).sum()
    rec["s11_harmonics"] = float(((B[keep] / (k[keep] * (k[keep] + 2.0) - 3)).sum()
                                  + tail(area)) / area)
    if abs(S3[0, 0]) < 1e-3:  # great sphere: 3 is a Dirichlet eigenvalue of both sides
        rec.update(bulk_min=bulk_min(B, tail(area)), note="M undefined on constants")
        return rec
    w = np.linalg.eigvalsh(np.linalg.inv(S3[np.ix_(r, r)]))
    rec.update(bulk_min=bulk_min(B, tail(area)), M_negative=int((w < 0).sum()), M_eigs=w[:12].tolist())
    rec["c_star_conv"] = {}
    for K in (40, 80, len(lam) - 1):
        q = r[r <= K]
        M = np.linalg.inv(S3[np.ix_(q, q)])
        rec["c_star_conv"][str(K)] = float(eigh(np.diag(lam[q[1:]] - 2), (M + M.T)[1:, 1:] / 2,
                                                eigvals_only=True)[0])
    rec["c_star"] = rec["c_star_conv"][str(len(lam) - 1)]
    M = np.linalg.inv(S3[np.ix_(r, r)])
    M, A = (M + M.T) / 2, np.diag(lam[r] - 2)
    cs = np.linspace(0.005, 1.2, 240)
    v = np.array([np.linalg.eigvalsh(A - c * M)[0] for c in cs])
    ok = cs[v >= 0]
    rec.update(window=[float(ok.min()), float(ok.max())] if len(ok) else None,
               window_best=float(v.max()))
    return rec


def round_sphere_control(rs):
    """Geodesic 2-spheres of radius r (minimal only for r = pi/2)."""
    out = []
    k = np.arange(400)
    for r in rs:
        B = (k + 1) * (np.sin((k + 1) * r) / ((k + 1) * np.sin(r))) ** 2
        out.append(dict(r=float(r), bulk_min=float(bulk_min(B))))
    return out


if __name__ == "__main__":
    OUT.mkdir(exist_ok=True)
    groups = {}
    for p in sorted(SRC.glob("*.npz"), key=lambda p: int(p.stem.rsplit("_", 1)[1])):
        groups.setdefault(p.stem.rsplit("_", 1)[0], []).append(p)
    # layer quantities on the finest mesh, harmonic check on the coarsest
    jobs = sorted(((g[-1], g[0]) for g in groups.values()), key=lambda j: -j[1].stat().st_size)
    with Pool(4) as pool:
        recs = list(pool.imap_unordered(study, jobs))
    recs.sort(key=lambda r: (r["name"].split("_")[0], [int(q) for q in r["name"].split("_")[1:]]))
    for r in recs:
        print(f"{r['name']:8s} next={r['lam_next']:.4f} s11={r['s11']:.4f}/{r['s11_harmonics']:.4f}"
              f" bulk={r['bulk_min']:.4f} negM={r.get('M_negative')} "
              f"M={np.round(r.get('M_eigs', [])[:4], 3)} c*={r.get('c_star_conv')} "
              f"window={r.get('window')}")
    ctl = round_sphere_control(np.r_[np.linspace(0.3, 1.5, 25), np.pi / 2])
    print([(round(c["r"], 2), round(c["bulk_min"], 3)) for c in ctl[::5]])
    (OUT / "resonant_dtn.json").write_text(json.dumps(dict(surfaces=recs, control=ctl), indent=1))
