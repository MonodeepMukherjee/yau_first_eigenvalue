"""Independent check of the resonant identity T = (2 lambda - n) W on Lawson surfaces.

T is integrated over S^3 by sampling the trace-free Hessian of f = int_Sigma G(., q) phi(q) from
the analytic second derivatives of the kernel; W = <S phi, phi> comes from the layer matrix.
The two sides share only the mesh and phi.  Point quadrature is useless closer to Sigma than a
few source spacings, so a sample with dist < delta is extrapolated quadratically along the normal
from distances delta, 1.5 delta, 2 delta (f is smooth up to Sigma on each side); delta is varied.  Needs the .npz files of hessian_resonance.py."""
import os
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import json
import pathlib
import sys
from multiprocessing import Pool

import numpy as np
from scipy.spatial import cKDTree

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import hessian_resonance as H  # noqa: E402


def sources(X, T, u):
    """Quadrature points on Sigma and weights times density."""
    area = H.L.fem_area(X, T)
    Q = H._unit(np.einsum("qa,fad->fqd", H._B, X[T])).reshape(-1, 4)
    return Q, (np.einsum("qa,fa->fq", H._B, u[T]) * area[:, None] * H._W).ravel()


def tracefree_hessian_sq(Y, Q, w):
    """|Hess f + f g|^2 at points Y of S^3 for f = sum_q w_q G(rho(., q)), mu = 3.

    With G = g(c), c = y.q:  Hess f(v, v') = sum w [g'' (q.v)(q.v') - g' c <v, v'>]."""
    iu = np.triu_indices(4)
    qq = (Q[:, iu[0]] * Q[:, iu[1]]) * w[:, None]
    out = np.empty(len(Y))
    for i in range(0, len(Y), 128):
        y = Y[i:i + 128]
        # G is smooth and even at the antipode: clamp there (rounding error grows like s^-5)
        c = np.clip(y @ Q.T, -np.cos(0.03), 1 - 1e-12)
        rho, s = np.arccos(c), np.sqrt(1 - c * c)
        a, h = np.pi - rho, 1 / s - 2 * s
        h1, h2 = -c / s ** 2 - 2 * c, (1 + c * c) / s ** 3 + 2 * s
        G, G1, G2 = a * h, a * h1 - h, a * h2 - 2 * h1
        g1, g2 = -G1 / s, (G2 * s - G1 * c) / s ** 3
        M = np.zeros((len(y), 4, 4))
        M[:, iu[0], iu[1]] = g2 @ qq
        M[:, iu[1], iu[0]] = M[:, iu[0], iu[1]]
        P = np.eye(4) - y[:, :, None] * y[:, None, :]
        A = P @ M @ P + ((G - g1 * c) @ w)[:, None, None] * P
        out[i:i + 128] = (A ** 2).sum((1, 2)) / (4 * np.pi ** 2) ** 2
    return out


def one(a):
    Y, Q, w = a
    return tracefree_hessian_sq(Y, Q, w)


if __name__ == "__main__":
    rng = np.random.default_rng(0)
    rows = []
    with Pool(4) as pool:
        for name in ("xi_1_1_16", "xi_1_2_16", "xi_2_2_12"):
            z = np.load(H.OUT / f"{name}.npz")
            j = z["rest"][0]
            Q, w = sources(z["X"], z["T"], z["U"][:, j])
            nu = np.repeat(H.L.vertex_normals(z["X"], z["T"])[z["T"]].mean(1), 6, axis=0)
            Y = H._unit(rng.normal(size=(3000, 4)))
            near = cKDTree(Q).query(Y)[1]
            sd = ((Y - Q[near]) * nu[near]).sum(1)  # signed distance to Sigma
            W, vol, est = z["S3"][j, j], 2 * np.pi ** 2, {}
            dls = (0.07, 0.10)
            batch, far = [Y[np.abs(sd) >= dls[0]]], []
            for dl in dls:
                b = np.abs(sd) < dl
                sg = np.where(sd[b] < 0, -1.0, 1.0)
                far.append(b)
                batch += [H._unit(Y[b] + ((sg * r * dl - sd[b])[:, None] * H._unit(nu[near[b]])))
                          for r in (1, 1.5, 2)]
            allY = np.vstack(batch)
            t = np.concatenate(pool.map(one, [(y, Q, w) for y in np.array_split(allY, 24)]))
            parts = np.split(t, np.cumsum([len(q) for q in batch])[:-1])
            for i, dl in enumerate(dls):
                v = np.zeros(len(Y))
                v[np.abs(sd) >= dls[0]] = parts[0]
                x = np.abs(sd[far[i]]) / dl
                f1, f2, f3 = parts[1 + 3 * i:4 + 3 * i]
                v[far[i]] = (2 * (x - 1.5) * (x - 2) * f1 - 4 * (x - 1) * (x - 2) * f2
                             + 2 * (x - 1) * (x - 1.5) * f3)
                est[str(dl)] = [float(vol * v.mean() / W), float(vol * v.std() / W / len(v) ** 0.5)]
            rows.append(dict(surface=name, lam=float(z["lam"][j]), T_over_W=est,
                             predicted=float(2 * z["lam"][j] - 2)))
            print(rows[-1], flush=True)
    (H.OUT / "identity_check.json").write_text(json.dumps(rows, indent=1))
