"""SDP attack on Lawson minimal surfaces xi_{m,k} in S^3 (genus m*k).

Pipeline
 1. Initial surface: zero set of F = Im(z^{m+1}) - Im(w^{k+1}) on S^3 (exact great sphere for
    m=k=0 and exact Clifford torus for m=k=1). It is meshed by marching cubes in stereographic
    coordinates, and the Euler characteristic is checked against 2-2mk.
 2. Relaxation: implicit mean-curvature steps in S^3, (M + tau K) X' = M X, then X' -> X'/|X'|.
    We keep the iterate with the smallest minimality residual ||K X - 2 M X||_M / ||X||_M.
    (On a minimal surface in S^3 the coordinate functions satisfy Delta x = -2 x.)
 3. SDP certificate: lambda_1 = max t  s.t. M^{-1/2} K M^{-1/2} - t I + s q q^T >= 0.
 4. SDP eigenvalue design: maximize lambda_1 over edge weights rho*w (mean 1, rho in [0.2,5]).

Choe & Soret (2009) proved lambda_1(xi_{m,k}) = 2 for Lawson surfaces, so this is a numerical
consistency check of a known case and also benchmarks the method. It does not prove anything new.
"""
import json, os, time, sys
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla, scipy.linalg as la
import cvxpy as cp
from skimage.measure import marching_cubes
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib import cm

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
VIS = os.path.join(ROOT, "visualizations", "lawson_sdp"); os.makedirs(VIS, exist_ok=True)
plt.rcParams.update({"figure.facecolor": "#0b0b16", "text.color": "w"})

def F(X, m, k):
    z, w = X[..., 0] + 1j*X[..., 1], X[..., 2] + 1j*X[..., 3]
    return np.imag(z**(m+1)) - np.imag(w**(k+1))

def rotation_to(p):  # orthogonal R with R e4 = p
    A = np.column_stack([p, np.eye(4)]); Q, _ = np.linalg.qr(A)
    Q = Q[:, [1, 2, 3, 0]]; Q[:, 3] *= np.sign(Q[:, 3] @ p); return Q

def inv_stereo(U):
    r2 = (U**2).sum(-1, keepdims=True); return np.concatenate([2*U, r2 - 1], -1) / (r2 + 1)

def initial_mesh(m, k, res, rng=np.random.default_rng(1)):
    S = rng.normal(size=(20000, 4)); S /= np.linalg.norm(S, axis=1, keepdims=True)
    p = S[np.argmax(np.abs(F(S, m, k)))]; R = rotation_to(p)
    L = 3.5; g = np.linspace(-L, L, res)
    U = np.stack(np.meshgrid(g, g, g, indexing="ij"), -1)
    vol = F(inv_stereo(U) @ R.T, m, k)
    v, f, _, _ = marching_cubes(vol, 0.0, spacing=(g[1]-g[0],)*3)
    X = inv_stereo(v - L) @ R.T
    # merge duplicate vertices
    Xr = np.round(X, 9)
    uq, first, inv = np.unique(Xr, axis=0, return_index=True, return_inverse=True)
    f = inv.ravel()[f]; f = f[(f[:, 0] != f[:, 1]) & (f[:, 1] != f[:, 2]) & (f[:, 0] != f[:, 2])]
    used = np.unique(f); remap = -np.ones(len(uq), int); remap[used] = np.arange(len(used))
    return X[first][used], remap[f]

def fem(X, T):
    P0, P1, P2 = X[T[:, 0]], X[T[:, 1]], X[T[:, 2]]
    def cot(a, b):
        d = (a*b).sum(1); c = np.sqrt(np.maximum((a*a).sum(1)*(b*b).sum(1) - d*d, 1e-300)); return d / c
    c0, c1, c2 = cot(P1-P0, P2-P0), cot(P0-P1, P2-P1), cot(P0-P2, P1-P2)
    e1, e2 = P1-P0, P2-P0
    A = 0.5*np.sqrt(np.maximum((e1*e1).sum(1)*(e2*e2).sum(1) - (e1*e2).sum(1)**2, 0))
    n = len(X)
    I = np.r_[T[:, 1], T[:, 2], T[:, 0]]; J = np.r_[T[:, 2], T[:, 0], T[:, 1]]; W = 0.5*np.r_[c0, c1, c2]
    Wm = sp.coo_matrix((W, (np.minimum(I, J), np.maximum(I, J))), shape=(n, n)).tocsr().tocoo()
    E = np.column_stack([Wm.row, Wm.col]); w = Wm.data
    B = sp.coo_matrix((np.r_[np.ones(len(E)), -np.ones(len(E))], (np.r_[np.arange(len(E)), np.arange(len(E))], np.r_[E[:, 0], E[:, 1]])), shape=(len(E), n)).tocsr()
    K = (B.T @ sp.diags(w) @ B).tocsr()
    m = np.bincount(T.ravel(), np.repeat(A/3, 3), n)
    return K, m, E, w, B, A.sum()

def residual(X, T):
    K, m, *_ , area = fem(X, T)
    Rr = K @ X - 2*m[:, None]*X
    return np.sqrt((Rr**2 / m[:, None]).sum() / (m[:, None]*X**2).sum()), area

def relax(X, T, steps=60, tau=2e-3):
    best = (residual(X, T)[0], X.copy()); hist = [best[0]]
    for _ in range(steps):
        K, m, *_ = fem(X, T)
        X = sla.spsolve((sp.diags(m) + tau*K).tocsc(), m[:, None]*X)
        X /= np.linalg.norm(X, axis=1, keepdims=True)
        r = residual(X, T)[0]; hist.append(r)
        if r < best[0]: best = (r, X.copy())
    return best[1], hist

def sdp_cert(K, m):
    n = len(m); Ms = 1/np.sqrt(m); Kn = (Ms[:, None]*K.toarray())*Ms[None, :]; q = np.sqrt(m)[:, None]
    t, s = cp.Variable(), cp.Variable()
    cp.Problem(cp.Maximize(t), [Kn - t*np.eye(n) + s*(q@q.T) >> 0]).solve(solver="SCS", eps=1e-7, max_iters=50000)
    return float(t.value)

def sdp_design(B, w, m):
    n = len(m); Ms = 1/np.sqrt(m); Bn = B.toarray()*Ms[None, :]; q = np.sqrt(m)[:, None]
    rho, t, s = cp.Variable(len(w)), cp.Variable(), cp.Variable()
    L = Bn.T @ cp.diag(cp.multiply(rho, w)) @ Bn
    cp.Problem(cp.Maximize(t), [L - t*np.eye(n) + s*(q@q.T) >> 0, cp.sum(rho) == len(w), rho >= .2, rho <= 5]).solve(solver="SCS", eps=1e-6, max_iters=20000)
    return float(t.value), rho.value

def render(X, T, f, title, path):
    R = rotation_to(np.array([0.3, -0.2, 0.1, 0.927]) / np.linalg.norm([0.3, -0.2, 0.1, 0.927]))
    Y = X @ R; Y = Y[:, :3] / (1 - Y[:, 3:4])
    c = f[T].mean(1)
    fig = plt.figure(figsize=(14, 14), dpi=220); ax = fig.add_subplot(111, projection="3d"); ax.set_facecolor("#0b0b16")
    ax.plot_trisurf(Y[:, 0], Y[:, 1], Y[:, 2], triangles=T, cmap="twilight_shifted", array=c, lw=0.05, edgecolor=(1, 1, 1, .08), alpha=.95)
    lim = np.percentile(np.abs(Y), 97); ax.set_xlim(-lim, lim); ax.set_ylim(-lim, lim); ax.set_zlim(-lim, lim)
    ax.set_axis_off(); ax.set_title(title, color="w", fontsize=15); fig.savefig(path, bbox_inches="tight"); plt.close(fig)

def run(m, k, res, sdp_max=2200, design_max=700):
    t0 = time.time(); X, T = initial_mesh(m, k, res)
    chi = len(X) - len(np.unique(np.sort(np.r_[T[:, [0, 1]], T[:, [1, 2]], T[:, [0, 2]]], 1), axis=0)) + len(T)
    r0, a0 = residual(X, T); X, hist = relax(X, T); r1, a1 = residual(X, T)
    K, mm, E, w, B, area = fem(X, T)
    vals, vecs = sla.eigsh(K, 12, sp.diags(mm), sigma=-1e-3, which="LM")
    o = np.argsort(vals); vals, vecs = vals[o], vecs[:, o]
    out = dict(m=m, k=k, genus=m*k, V=len(X), Tri=len(T), euler=int(chi), euler_expected=2-2*m*k,
               area=float(area), residual_initial=float(r0), residual_relaxed=float(r1),
               lam1_fem=float(vals[1]), spectrum=[float(v) for v in vals],
               mult_lam_near_2=int(np.sum(np.abs(vals - 2) < 0.05)), relax_hist=[float(h) for h in hist])
    if len(X) <= sdp_max: out["lam1_sdp"] = sdp_cert(K, mm)
    if len(X) <= design_max:
        lt, rho = sdp_design(B, w, mm); out.update(lam1_design=lt, rho_std=float(rho.std()))
    out["seconds"] = time.time() - t0
    render(X, T, vecs[:, 1], f"Lawson ξ_{{{m},{k}}} (genus {m*k})  λ₁≈{vals[1]:.3f}", f"{VIS}/lawson_xi_{m}_{k}.png")
    print(json.dumps({kk: vv for kk, vv in out.items() if kk not in ("relax_hist", "spectrum")}), flush=True)
    return out

if __name__ == "__main__":
    cases = [(1, 1), (2, 1), (3, 1), (2, 2), (4, 1), (3, 2), (5, 1), (3, 3)]
    res = int(sys.argv[1]) if len(sys.argv) > 1 else 34
    results = [run(m, k, res) for m, k in cases]
    json.dump(results, open(os.path.join(ROOT, "benchmarks", "lawson_sdp_results.json"), "w"), indent=1)
    fig, ax = plt.subplots(1, 2, figsize=(20, 8), dpi=200)
    for ax_ in ax: ax_.set_facecolor("#0b0b16"); ax_.tick_params(colors="w")
    for i, r in enumerate(results):
        col = cm.plasma(i / len(results))
        ax[0].scatter(np.arange(1, 12), r["spectrum"][1:], color=col, s=40, label=f"ξ_{r['m']},{r['k']} g={r['genus']}")
        ax[1].semilogy(r["relax_hist"], color=col, lw=2)
    ax[0].axhline(2, color="w", ls="--"); ax[0].set_title("FEM spectra (λ₁…λ₁₁)", color="w"); ax[0].legend(facecolor="#222", labelcolor="w")
    ax[1].set_title("minimality residual ‖ΔX+2X‖ during S³-curvature flow", color="w")
    fig.savefig(f"{VIS}/lawson_spectra_and_flow.png", bbox_inches="tight"); plt.close(fig)
