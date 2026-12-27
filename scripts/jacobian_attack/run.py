"""Jacobian attack on Yau's conjecture.

Usage: run.py identity|frontier|doubling|restart|control m k n [eps ...]
       run.py audit <result name> <shape key>

identity: d lambda on the coordinate cluster factors through the Jacobi operator.
frontier: least |H|_{L2} at which the lowest non-coordinate mode equals t, by continuation in t.
doubling: Gauss-Newton from two spheres joined by thin necks (|H| and lambda_1 small).
restart : Gauss-Newton for H = 0 from large random deformations.
control : the same restart on the immersed torus tau_{3,1}, where lambda_1 < 2 is known.
"""
import json
import sys
import time

import numpy as np
from core import ROOT, Mesh, doubled_sphere, lawson, random_field, ruled_torus, subdivide

EPSS = (0.2, 0.1, 0.05, 0.025)
OUT = ROOT / "results_jacobian"


def identity(me, X):
    nu, A, rng = me.normals(X), me.lumped(X), np.random.default_rng(1)
    J = me.jacobian(X, nu)
    K, M = me.fem(X)
    M0 = X.T @ (M @ X)
    pairs = [(i, j) for i in range(4) for j in range(i, 4)]
    # direct route: gradient of x_i'(K - 2M)x_j by polarisation
    # factored route: J'(nu_i x_j + nu_j x_i)/2, up to one global sign
    G = {}
    for i, j in pairs:
        if i == j:
            G[i, j] = me.eig_gradient(X, nu, X[:, i], 2.0)
        else:
            G[i, j] = (me.eig_gradient(X, nu, X[:, i] + X[:, j], 2.0)
                       - me.eig_gradient(X, nu, X[:, i] - X[:, j], 2.0)) / 4
    F = {(i, j): J.T @ (np.sqrt(A) * (nu[:, i] * X[:, j] + nu[:, j] * X[:, i]) / 2)
         for i, j in pairs}
    fields = np.array([random_field(X, rng) for _ in range(20)])
    d = np.array([[f @ G[p] for p in pairs] for f in fields])
    e = np.array([[f @ F[p] for p in pairs] for f in fields])
    sgn = np.sign((d * e).sum())
    D = np.array([G[p] * (1 if p[0] == p[1] else np.sqrt(2)) for p in pairs]) / np.sqrt(A)
    S = J.multiply(1 / np.sqrt(A)[None]).toarray()
    w, V = np.linalg.eigh((S + S.T) / 2)
    ker = V[:, np.abs(w) < 0.25]
    kap = []
    for a in range(4):
        q = np.sqrt(A) * nu[:, a] * X[:, a]
        q = q - ker @ (ker.T @ q)
        kap.append(float(np.linalg.norm(q) / M0[a, a]))
    return dict(sign=float(sgn), rel_error=float(np.linalg.norm(d - sgn * e) / np.linalg.norm(d)),
                sym4_singular_values=np.linalg.svd(D)[1].tolist(), kappa=kap,
                trace_rel=float(np.linalg.norm(d[:, [0, 4, 7, 9]].sum(1)) / np.linalg.norm(d)),
                coordinate_masses=np.diag(M0).tolist(), jacobi_spectrum=np.sort(w)[:24].tolist()
                if w[len(w) // 2] > 0 else np.sort(-w)[:24].tolist())


def frontier(me, X, step=0.25, lo=1.0, keep=(2.0, 1.5, 1.0), mode="extra"):
    rows, shapes = [dict(me.report(X, True), target=None)], {}
    t0 = rows[0]["extra" if mode == "extra" else "lambda1"]
    grid = np.arange(np.ceil(t0 / step) * step - step, lo - 1e-9, -step)
    rng = np.random.default_rng(5)
    Y = X
    for i, t in enumerate(grid):
        if i == 0:  # break the symmetry once, so that it is not imposed on the path
            Y = me.move(Y, me.normals(Y), 0.02 * random_field(Y, rng))
        Y, h = me.solve(Y, target=t, mode=mode, iters=15, tol=1e-5)
        r = me.report(Y, True)
        rows.append(dict(r, target=float(t), iters=len(h)))
        print(t, r["H_L2"], r["lambda1"], r["extra"], r["min_angle"], r["embedded"], flush=True)
        if any(abs(t - q) < 1e-9 for q in keep):
            shapes[f"t{t:.2f}"] = Y
        if r["min_angle"] < 1:
            break
    # release: from the last shape go back to H = 0
    Z, h = me.solve(Y, iters=60)
    rel = dict(me.report(Z, True), history=h)
    shapes["release"] = Z
    return dict(rows=rows, release=rel), shapes


def restart(me, X, amps=(0.1, 0.2, 0.3, 0.45), reps=3, seed=0):
    rng, rows, shapes = np.random.default_rng(seed), [], {}
    for a in amps:
        for i in range(reps):
            Y0 = me.move(X, me.normals(X), a * random_field(X, rng, 3 if a > .25 else 4))
            s = me.report(Y0, True)
            Y, h = me.solve(Y0, iters=60)
            r = me.report(Y, True)
            rows.append(dict(amp=a, start=s, end=r, history=h, converged=r["H_L2"] < 1e-6))
            print(a, s["H_L2"], s["lambda1"], "->", r["H_L2"], r["lambda1"], r["extra"], r["area"],
                  r["embedded"], len(h), flush=True)
            shapes[f"s{len(rows)}"], shapes[f"e{len(rows)}"] = Y0, Y
    return dict(rows=rows), shapes


def doubling(necks, refine, sub, epss):
    """Best adversarial starts: |H| and lambda_1 both small.  Newton is then released."""
    rows, shapes, me = [], {}, None
    for eps in epss:
        X, T = doubled_sphere(necks, eps, sub)
        for _ in range(refine):
            X, T = subdivide(X, T)
        me = Mesh(T, len(X))
        X = me.smooth(X, it=4 * refine)
        s = me.report(X, True)
        Y, h = me.solve(X, iters=60)
        r = me.report(Y, True)
        shapes["T"] = T
        rows.append(dict(eps=eps, start=s, end=r, history=h, converged=r["H_L2"] < 1e-6))
        print(eps, s["H_L2"], s["lambda1"], "->", r["H_L2"], r["H_max"], r["lambda1"], r["area"],
              r["min_angle"], r["embedded"], len(h), flush=True)
        shapes[f"s{len(rows)}"], shapes[f"e{len(rows)}"] = X, Y
    return dict(rows=rows), shapes


def audit(src, key):
    """Is a converged discrete solution real?  Subdivide 1 -> 4, re-solve, compare."""
    z = np.load(OUT / f"{src}.npz")
    X, T = z[key], z["T"]
    a = Mesh(T, len(X)).report(X, True)
    X1, T1 = subdivide(X, T)
    me = Mesh(T1, len(X1))
    s = me.report(X1)
    Y, h = me.solve(X1, iters=60)
    b = me.report(Y, True)
    row = dict(source=src, key=key, coarse=a, subdivided=s, resolved=b, iters=len(h),
               moved=float(np.abs(Y - X1).max()), converged=b["H_L2"] < 1e-6,
               start_embedded=Mesh(T, len(X)).embedded(z["s" + key[1:]]))
    (OUT / f"audit_{src}_{key}.json").write_text(json.dumps(row, indent=1) + "\n")
    np.savez_compressed(OUT / f"audit_{src}_{key}.npz", X=Y, T=T1)
    print(src, key, *(f"{q[c]:.4g}" for q in (a, s, b) for c in ("H_L2", "lambda1", "area")),
          a["embedded"], b["embedded"], row["start_embedded"], row["moved"], b["min_angle"], len(h))


def main():
    if sys.argv[1] == "audit":
        return audit(*sys.argv[2:4])
    job, m, k, n = sys.argv[1], *map(int, sys.argv[2:5])
    t = time.time()
    if job == "doubling":  # m necks, k refinements of level n
        X, T = doubled_sphere(m, 0.1, n)
    else:
        X, T = ruled_torus(3, 1, 4 * n, 6 * n) if job == "control" else lawson(m, k, n)
    me = Mesh(T, len(X))
    if job == "control":
        X, _ = me.solve(X)
    shapes = {}
    if job == "doubling":
        data, shapes = doubling(m, k, n, [float(a) for a in sys.argv[5:]] or EPSS)
    elif job == "identity":
        data = identity(me, X)
    elif job == "frontier":
        data, shapes = frontier(me, X)
    elif job == "lambda1":
        data, shapes = frontier(me, X, mode="lambda1", keep=(1.5, 1.0))
    elif job == "control":
        data, shapes = restart(me, X, amps=(0.05, 0.1), reps=2)
    else:
        data, shapes = restart(me, X)
    data.update(job=job, m=m, k=k, n=n, vertices=len(X), colours=int(me.nc),
                base=me.report(X, True),
                seconds=time.time() - t)
    OUT.mkdir(exist_ok=True)
    name = "_".join([f"{job}_{m}_{k}_n{n}"] + sys.argv[5:])
    (OUT / f"{name}.json").write_text(json.dumps(data, indent=1) + "\n")
    np.savez_compressed(OUT / f"{name}.npz", **{"X0": X, "T": T, **shapes})
    print("done", name, round(time.time() - t, 1))


if __name__ == "__main__":
    main()
