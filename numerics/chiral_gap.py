"""The Hessian criterion on embedded minimal surfaces without any mirror symmetry.

The Gauss map of an oriented surface in S^3 has a left part conj(x) N and a right part N conj(x), both with values in S^2 (unit
imaginary quaternions).  Rotations of R^4 rotate each of them; a mirror exchanges them up to an isometry of S^2.  So if the 3 x 3
matrices int g g^T of the two parts have different eigenvalues, the surface has no mirror symmetry.  This is checked on the
desingularized Clifford tori of gluing_yau.py; then kappa = min T / W is computed as in even_gap.py, without mirrors.

    python3 numerics/chiral_gap.py        writes results_hessian/chiral_gap.json (seven minutes)
"""
import os
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import json
import multiprocessing as mp
import time

import numpy as np
from scipy.linalg import eigh

import even_gap as eg
import gluing_yau as gy
import hessian_resonance as hr

L = hr.L


def gauss(X, T):
    """Left and right Gauss map of each triangle, and its area."""
    T = gy.oriented(T)
    a, b, c = (X[T[:, i]] for i in range(3))
    x = hr._unit(a + b + c)
    M = np.stack([x, b - a, c - a], 1)
    N = np.stack([(-1) ** i * np.linalg.det(np.delete(M, i, 2)) for i in range(4)], 1)
    N = hr._unit(N)
    s, v, t, w = x[:, :1], -x[:, 1:], N[:, :1], N[:, 1:]                # conj(x) = (s, v), N = (t, w)
    cr = np.cross(v, w)
    e = np.linalg.norm
    p, q = b - a, c - a
    A = 0.5 * np.sqrt(np.maximum((p * p).sum(1) * (q * q).sum(1) - (p * q).sum(1) ** 2, 0))
    left, right = s * w + t * v + cr, s * w + t * v - cr
    assert abs(e(left, axis=1) - 1).max() < 0.1
    return hr._unit(left), hr._unit(right), A


def moments(X, T):
    l, r, A = gauss(X, T)
    return [np.linalg.eigvalsh((g * A[:, None]).T @ g / A.sum()).tolist() for g in (l, r)]


def mesh(kind, *p):
    if kind == "glued":
        k, l, e, nx = p
        X, T, idx, G = gy.build(k, l, e, nx).closed()
        base = np.unique(idx[0])
        return X, T, base, eg.isometries(X, base, G)
    return dict(xi=eg.lawson, doubled=eg.doubled)[kind](*p)[:4]


def study(job):
    kind, *p, top = job
    t0 = time.time()
    X, T, base, perms = mesh(kind, *p)
    F = L.fem(X, T)
    K = int(top * F["area"] / (4 * np.pi))                             # Weyl's law
    lam, U = L.lowest(F["K"], F["M"], K + 1)
    coord = np.argsort(-L.coord_overlap(X, F["M"], U))[:4]
    rest = np.setdiff1d(np.arange(1, K + 1), coord)
    S = (U.T @ (F["M"] @ hr.single_layer(X, T, F["A"], U, [3.0], base, perms)[0]))[np.ix_(rest, rest)]
    asym = float(np.abs(S - S.T).max() / np.abs(S).max())
    S, l = (S + S.T) / 2, lam[rest]
    A = (l[:, None] + l[None]) * S - 2 * S
    kappa = {int(q): float(eigh(A[:q, :q], S[:q, :q], eigvals_only=True)[0]) for q in [np.searchsorted(l, t) for t in (6, 10, 15, 20, 30, 45, 60)] + [len(rest)] if q > 0}
    d = np.sqrt(np.diag(S))
    rho = np.abs(S / np.outer(d, d))
    np.fill_diagonal(rho, 0)
    lim = 2 * np.sqrt(np.outer(l - 2, l - 2)) / (l[:, None] + l[None] - 4)
    i, j = np.unravel_index((rho / lim).argmax(), rho.shape)
    lr = moments(X, T)
    out = dict(kind=kind, p=p, K=K, V=len(X), genus=int(round(1 - (len(X) - len(T) / 2) / 2)), left=lr[0], right=lr[1],
               top=float(lam[-1]), coordinates=lam[np.sort(coord)].tolist(), lam=l[:8].tolist(), kappa=float(list(kappa.values())[-1]), conv=kappa, asym=asym,
               pair=dict(lam=[float(l[i]), float(l[j])], rho=float(rho[i, j]), limit=float(lim[i, j])),
               high=[float(q) for q in np.quantile((d * d * 2 * np.sqrt(l))[20:], (0, 0.5, 1))], seconds=round(time.time() - t0, 1))
    print(kind, p, "genus", out["genus"], "V", len(X), "left", np.round(lr[0], 3), "right", np.round(lr[1], 3), "K", K, "lam %.3f .. %.0f" % (l[0], l[-1]),
          "kappa", {q: round(v, 3) for q, v in kappa.items()}, "rho %.3f of %.3f" % (rho[i, j], lim[i, j]), "asym %.0e" % asym,
          "high", np.round(out["high"], 2), out["seconds"], flush=True)
    return out


TOP = 80                                                               # all eigenfunctions with lam up to about this
JOBS = [("glued", k, l, e, n, TOP) for k, l, n in ((5, 1, 5), (3, 2, 5), (4, 1, 6), (2, 4, 4), (5, 1, 4), (2, 3, 6), (3, 2, 4), (3, 1, 8), (4, 1, 4),
                                                   (2, 2, 6), (2, 3, 4), (3, 1, 6), (2, 2, 4), (2, 1, 10), (2, 1, 6)) for e in (1, -1)]
JOBS += [("xi", 1, 5, 8, TOP), ("xi", 3, 3, 8, TOP), ("doubled", 4, 6, TOP)]

if __name__ == "__main__":
    with mp.Pool(4) as pool:
        R = pool.map(study, JOBS, chunksize=1)
    (hr.OUT / "chiral_gap.json").write_text(json.dumps(R, indent=1) + "\n")
