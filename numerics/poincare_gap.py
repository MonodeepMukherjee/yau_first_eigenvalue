"""Lower bound lambda_1(S/G) >= nu - 2 from the coordinate sector (results_poincare/GAP_REPORT.md).

A coordinate-type section is a map s: S -> R^4 with s(g p) = g s(p) for g in G. The position x is one,
with eigenvalue 2. nu is the lowest eigenvalue on the sections orthogonal to x and its images
under the commutant of G. If -Delta u = lam u on S/G then s = u x has energy (lam + 2) |s|^2.

    python3 numerics/poincare_gap.py       # writes results_poincare/gap.json
"""
import json
from concurrent.futures import ProcessPoolExecutor

import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as sla

import poincare_sphere as ps

CONJ = np.array([1, -1, -1, -1.0])


def right(q):
    return np.stack([ps.qmul(e, q) for e in np.eye(4)], 1)


def translation(H):
    """The map (p, p0) -> the element g of the simply transitive group containing H, g p0 = p."""
    q = H[:, :, 0]
    if max(np.abs(ps.left(a) - h).max() for a, h in zip(q, H)) < 1e-6:
        return lambda p, p0: ps.left(ps.qmul(p, CONJ * p0))
    assert max(np.abs(right(a) - h).max() for a, h in zip(q, H)) < 1e-6
    return lambda p, p0: right(ps.qmul(CONJ * p0, p))


def sector(name, split, a, k=12, grids=(8, 16), vectors=False):
    W = ps.group(name)[0]
    H = ps.deck(name)
    rep, act = ps.cosets(name, H)
    move = translation(W[H])
    out = []
    a = np.reshape(a, (17, 17))
    for n in grids:
        P, b = ps.Patch(name, split, n), a[:: 16 // n, :: 16 // n].ravel()
        x = P.frame(b)[0]
        K, M = P.fem(x)
        nv, lab = ps.glue(P, act)
        c, m = lab.shape
        X = np.einsum("wij,tj->wti", W[rep], x).reshape(-1, 4)
        flat = lab.ravel()
        first = np.unique(flat, return_index=True)[1]
        # value at a copy of a vertex = g (value at the first copy)
        B = np.repeat(np.eye(4)[None], c * m, 0)
        for i in np.flatnonzero(first[flat] != np.arange(c * m)):
            B[i] = move(X[i], X[first[flat[i]]])
        i = np.arange(c * m)
        rows = (4 * i[:, None, None] + np.arange(4)[None, :, None]) + np.zeros((1, 1, 4), int)
        cols = (4 * flat[:, None, None] + np.arange(4)[None, None, :]) + np.zeros((1, 4, 1), int)
        Q = sp.csr_matrix((B.ravel(), (rows.ravel(), cols.ravel())), shape=(4 * c * m, 4 * nv))
        err = float(np.abs(Q @ X[first].ravel() - X.ravel()).max())     # x is a section
        I4 = sp.identity(4)
        A = Q.T @ sp.kron(sp.block_diag([K] * c), I4, "csr") @ Q
        G = Q.T @ sp.kron(sp.block_diag([M] * c), I4, "csr") @ Q
        lu = sla.splu((A + 0.5 * G).tocsc(), permc_spec="MMD_AT_PLUS_A", diag_pivot_thresh=0.0,
                      options={"SymmetricMode": True})
        inv = sla.LinearOperator(A.shape, lu.solve, dtype=float)
        v0 = np.random.default_rng(0).normal(size=A.shape[0])
        w, U = sla.eigsh(A, k, G, sigma=-0.5, OPinv=inv, ncv=48, v0=v0)
        U = U[:, np.argsort(w)]
        w = np.sort(w)
        out.append({"n": P.n, "section_error": err, "eigenvalues": w.tolist()})
        if vectors:                     # values at the vertices of all copies of the patch
            out[-1]["sections"] = (Q @ U).reshape(c, m, 4, k)
    return out


def job(r):
    lev = sector(r["group"], tuple(map(tuple, r["split"])), r["angles16"])
    return {"group": r["group"], "genus": r["quotient"]["genus"], "levels": lev,
            "lambda1": r["quotient"]["lambda1"]}


def show(d):
    for s in d["levels"]:
        print(d["group"], d["genus"], s["n"], "%.0e" % s["section_error"],
              np.round(s["eigenvalues"], 3).tolist())
    d["nu"] = nu = ps.richardson([s["eigenvalues"][4] for s in d["levels"]])
    print(f"   nu = {nu:.3f}, bound nu - 2 = {nu - 2:.3f}, lambda_1 = {d['lambda1']:.3f}", flush=True)


if __name__ == "__main__":
    res = json.loads((ps.OUT / "surfaces.json").read_text())["surfaces"]
    res = [r for r in res if r["group"] in ("B4", "F4", "H4")]
    with ProcessPoolExecutor(3) as ex:
        data = []
        for d in ex.map(job, res):
            data.append(d)
            show(d)
    (ps.OUT / "gap.json").write_text(json.dumps(data))
