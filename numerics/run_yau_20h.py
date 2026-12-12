import time, signal, sys
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import eigsh

STOP = False
def handle_sig(signum, frame):
    global STOP
    STOP = True

signal.signal(signal.SIGTERM, handle_sig)
signal.signal(signal.SIGINT, handle_sig)

def build_torus_mesh(N=28):
    u = np.linspace(0, 2 * np.pi, N, endpoint=False)
    uu, vv = np.meshgrid(u, u, indexing="ij")
    X = np.stack([np.cos(uu), np.sin(uu), np.cos(vv), np.sin(vv)], axis=-1).reshape(-1, 4) / np.sqrt(2.0)
    faces = []
    for i in range(N):
        for j in range(N):
            v00 = i * N + j
            v10 = ((i + 1) % N) * N + j
            v11 = ((i + 1) % N) * N + ((j + 1) % N)
            v01 = i * N + ((j + 1) % N)
            faces.append([v00, v10, v11])
            faces.append([v00, v11, v01])
    return X, np.array(faces, dtype=np.int32)

def spectral_and_minimality(X, faces):
    n_v = X.shape[0]
    i0, i1, i2 = faces[:, 0], faces[:, 1], faces[:, 2]
    p0, p1, p2 = X[i0], X[i1], X[i2]

    e0 = p2 - p1
    e1 = p0 - p2
    e2 = p1 - p0

    l0_sq = np.sum(e0 * e0, axis=1)
    l1_sq = np.sum(e1 * e1, axis=1)
    l2_sq = np.sum(e2 * e2, axis=1)

    # Triangle area in R^4 via Gram determinant
    cross_sq = np.maximum(l1_sq * l2_sq - np.sum((-e1) * e2, axis=1) ** 2, 1e-16)
    area = 0.5 * np.sqrt(cross_sq)
    four_area = np.maximum(4.0 * area, 1e-12)

    cot0 = (l1_sq + l2_sq - l0_sq) / four_area
    cot1 = (l2_sq + l0_sq - l1_sq) / four_area
    cot2 = (l0_sq + l1_sq - l2_sq) / four_area

    rows = np.concatenate([i1, i2, i2, i0, i0, i1])
    cols = np.concatenate([i2, i1, i0, i2, i1, i0])
    vals = 0.5 * np.concatenate([cot0, cot0, cot1, cot1, cot2, cot2])

    W = coo_matrix((vals, (rows, cols)), shape=(n_v, n_v)).tocsc()
    deg = np.asarray(W.sum(axis=1)).ravel()
    L = coo_matrix((deg, (np.arange(n_v), np.arange(n_v))), shape=(n_v, n_v)).tocsc() - W

    mass = np.zeros(n_v)
    np.add.at(mass, i0, area / 3.0)
    np.add.at(mass, i1, area / 3.0)
    np.add.at(mass, i2, area / 3.0)
    M = coo_matrix((mass, (np.arange(n_v), np.arange(n_v))), shape=(n_v, n_v)).tocsc()

    # First non-zero eigenvalue of Laplace-Beltrami
    evals = eigsh(L, k=2, M=M, sigma=1e-3, which="LM", return_eigenvectors=False)
    lam1 = float(np.sort(evals)[1])

    # Minimal surface residual in S^3: Delta_M X + 2X = 0 => -M^{-1} L X + 2X = 0
    H_res = -(L @ X) / mass[:, None] + 2.0 * X
    min_err = float(np.sum(mass[:, None] * (H_res ** 2)) / np.sum(mass))
    return lam1, min_err, float(np.sum(area))

def project_s3(X):
    return X / np.linalg.norm(X, axis=1, keepdims=True)

X, faces = build_torus_mesh(N=28)
rng = np.random.default_rng(42)
X = project_s3(X + 0.03 * rng.standard_normal(X.shape))

lam1, min_err, area = spectral_and_minimality(X, faces)
PENALTY = 25.0
best_loss = lam1 + PENALTY * min_err
best_X = X.copy()

t0 = time.time()
last_log = t0
step = 0
print(f"Start | lam1={lam1:.6f} | min_err={min_err:.6e} | area={area:.4f}")

while not STOP and (time.time() - t0) < 71940:
    step += 1
    # SPSA tangent step on S^3
    ck = 1e-3 / (step ** 0.101)
    ak = 5e-4 / (step ** 0.602)
    delta = rng.choice([-1.0, 1.0], size=X.shape)
    delta -= np.sum(delta * X, axis=1, keepdims=True) * X  # project to tangent space T_X S^3

    Xp = project_s3(X + ck * delta)
    Xm = project_s3(X - ck * delta)

    lp, ep, _ = spectral_and_minimality(Xp, faces)
    lm, em, _ = spectral_and_minimality(Xm, faces)

    loss_p = lp + PENALTY * ep
    loss_m = lm + PENALTY * em
    grad = ((loss_p - loss_m) / (2.0 * ck)) * delta

    X_cand = project_s3(X - ak * grad)
    lc, ec, ac = spectral_and_minimality(X_cand, faces)
    loss_c = lc + PENALTY * ec

    if loss_c <= best_loss + 1e-3:
        X = X_cand
        if loss_c < best_loss:
            best_loss, best_X = loss_c, X.copy()
            np.savez("best_yau_s3.npz", X=best_X, faces=faces, lam1=lc, min_err=ec, area=ac)

    if time.time() - last_log >= 60:
        last_log = time.time()
        hrs = (last_log - t0) / 3600.0
        print(f"t={hrs:.2f}h | step={step} | lam1={lc:.6f} | min_err={ec:.6e} | best_loss={best_loss:.6f}")

np.savez("final_yau_s3.npz", X=best_X, faces=faces)
print("Saved best_yau_s3.npz and final_yau_s3.npz.")
