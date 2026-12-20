"""Convex-optimization attack on Yau's first eigenvalue conjecture.

Conjecture (Yau 1982): for a closed embedded minimal hypersurface M^n in S^{n+1}, lambda_1(M) = n.

Four numerical attacks (none is a proof; they are consistency probes):
 A. Product family S^k(r) x S^{n-k}(s): exact lambda_1(r) = min(k/r^2,(n-k)/s^2),
    maximize over r (quasi-concave). Minimal radius r^2=k/n gives lambda_1 = n exactly.
 B. SDP certificate on a FEM Clifford torus: lambda_1 = max t s.t. K - tM + s(M1)(M1)^T >= 0.
 C. SDP "eigenvalue design": maximize lambda_1 over conformal edge-weight densities with fixed
    total mass (concave program, Boyd-style); compares the minimal metric to the optimum.
 D. Rayleigh-Ritz with ambient polynomials (degree <= 3) restricted to S^k x S^{n-k},
    n up to 12, via quasi-Monte-Carlo quadrature: Monte-Carlo Ritz estimates + held-out Rayleigh quotients (not certified).
"""
import json, os, time
import numpy as np, scipy.sparse as sp, scipy.linalg as la
import cvxpy as cp
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib import cm
from itertools import combinations_with_replacement

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
VIS = os.path.join(ROOT, "visualizations", "convex_optimization"); os.makedirs(VIS, exist_ok=True)
RES = {}
plt.rcParams.update({"figure.facecolor": "#0b0b16", "axes.facecolor": "#0b0b16", "text.color": "w",
                     "axes.labelcolor": "w", "xtick.color": "w", "ytick.color": "w", "axes.edgecolor": "#888"})

# ---------------- A. product family ----------------
def attack_A():
    ns = range(2, 31); out = {}
    grid = np.sqrt(np.linspace(0.001, 0.999, 20000))
    fig, ax = plt.subplots(1, 2, figsize=(18, 7), dpi=200)
    H = np.full((len(ns), 29), np.nan)
    for i, n in enumerate(ns):
        for k in range(1, n):
            lam = np.minimum(k / grid**2, (n - k) / (1 - grid**2))
            j = lam.argmax(); out[f"{n},{k}"] = dict(r2_opt=float(grid[j]**2), lam_max=float(lam[j]),
                                                    r2_minimal=k / n, lam_at_minimal=n)
            H[i, k - 1] = abs(grid[j]**2 - k / n)
            if n == 12: ax[0].plot(grid**2, lam / n, color=cm.plasma(k / n), lw=2, label=f"k={k}")
    ax[0].axhline(1, color="w", ls="--"); ax[0].set_ylim(0, 2.2)
    ax[0].set_xlabel("r²"); ax[0].set_ylabel("λ₁ / n"); ax[0].set_title("n=12: λ₁ of S^k(r)×S^{n-k}(s), peak = n at r²=k/n")
    ax[0].legend(ncol=2, fontsize=7, facecolor="#222")
    im = ax[1].imshow(np.log10(H + 1e-9), cmap="magma", aspect="auto", origin="lower", extent=[0.5, 29.5, 1.5, 30.5])
    ax[1].set_xlabel("k"); ax[1].set_ylabel("n"); ax[1].set_title("log10 |argmax r² − minimal r²|  (k<n)")
    plt.colorbar(im, ax=ax[1]); fig.tight_layout(); fig.savefig(f"{VIS}/A_product_family_maxmin.png"); plt.close(fig)
    RES["A"] = dict(max_abs_gap=float(np.nanmax(H)), note="argmax of lambda_1 over radius coincides with minimal radius; value n")

# ---------------- FEM Clifford torus ----------------
def torus_mesh(N, a=1/np.sqrt(2)):
    b = np.sqrt(1 - a * a); u = 2 * np.pi * np.arange(N) / N
    U, V = np.meshgrid(u, u, indexing="ij")
    X = np.stack([a*np.cos(U), a*np.sin(U), b*np.cos(V), b*np.sin(V)], -1).reshape(-1, 4)
    idx = lambda i, j: (i % N) * N + (j % N); T = []
    for i in range(N):
        for j in range(N):
            T += [(idx(i,j), idx(i+1,j), idx(i+1,j+1)), (idx(i,j), idx(i+1,j+1), idx(i,j+1))]
    return X, np.array(T)

def fem(X, T):
    n = len(X); I, J, Kv, Mv, edges = [], [], [], [], {}
    for t in T:
        P = X[t]
        A = 0.5 * np.sqrt(np.linalg.det(np.array([[np.dot(P[1]-P[0], P[1]-P[0]), np.dot(P[1]-P[0], P[2]-P[0])],
                                                   [np.dot(P[1]-P[0], P[2]-P[0]), np.dot(P[2]-P[0], P[2]-P[0])]])))
        for c in range(3):
            i, j, k = t[c], t[(c+1) % 3], t[(c+2) % 3]
            e1, e2 = X[i]-X[k], X[j]-X[k]
            cot = np.dot(e1, e2) / np.sqrt(max(np.dot(e1,e1)*np.dot(e2,e2) - np.dot(e1,e2)**2, 1e-300))
            key = (min(i, j), max(i, j)); edges[key] = edges.get(key, 0) + 0.5 * cot
        for c in t: I.append(c); Mv.append(A / 3)
    E = np.array(list(edges.keys())); w = np.array(list(edges.values()))
    M = sp.diags(np.bincount(I, Mv, n))
    return E, w, M

def lap(E, w, n):
    B = sp.coo_matrix((np.r_[np.ones(len(E)), -np.ones(len(E))], (np.r_[np.arange(len(E)), np.arange(len(E))], np.r_[E[:,0], E[:,1]])), shape=(len(E), n)).tocsr()
    return B, B.T @ sp.diags(w) @ B

def attack_BC(N=14):
    X, T = torus_mesh(N); n = len(X); E, w0, M = fem(X, T); B, K = lap(E, w0, n)
    Md = M.diagonal(); ev = la.eigh(K.toarray(), np.diag(Md), eigvals_only=True)
    lam_fem = ev[1]
    # B: SDP certificate
    t, s = cp.Variable(), cp.Variable()
    m1 = Md.reshape(-1, 1); Kd = K.toarray()
    Ms = np.diag(1/np.sqrt(Md)); Kn = Ms @ Kd @ Ms; q = np.sqrt(Md).reshape(-1, 1)
    cons = [Kn - t*np.eye(n) + s*(q @ q.T) >> 0]
    t0 = time.time(); cp.Problem(cp.Maximize(t), cons).solve(solver="SCS", eps=1e-7, max_iters=20000)
    RES["B"] = dict(N=N, vertices=n, lam1_fem=float(lam_fem), lam1_sdp=float(t.value), sdp_seconds=time.time()-t0,
                    target=2.0, area_fem=float(Md.sum()), area_exact=2*np.pi**2)
    # C: maximise lambda_1 over edge weights rho*w0, rho>=0.2, mean(rho)=1
    rho, tt = cp.Variable(len(E)), cp.Variable()
    Bd = B.toarray(); Bn = Bd @ Ms
    L = Bn.T @ cp.diag(cp.multiply(rho, w0)) @ Bn
    s2 = cp.Variable()
    prob = cp.Problem(cp.Maximize(tt), [L - tt*np.eye(n) + s2*(q@q.T) >> 0, cp.sum(rho) == len(E), rho >= 0.2, rho <= 5])
    t0 = time.time(); prob.solve(solver="SCS", eps=1e-6, max_iters=20000)
    r = rho.value
    RES["C"] = dict(lam1_uniform=float(lam_fem), lam1_optimized=float(tt.value), rho_min=float(r.min()), rho_max=float(r.max()),
                    rho_std=float(r.std()), seconds=time.time()-t0,
                    note="weights are a convex surrogate for conformal deformations; gain measures how far the minimal metric is from lambda_1-extremal in this class")
    # visual: stereographic projection with eigenfunction + optimal weights
    vals, vecs = la.eigh(Kd, np.diag(Md)); f = vecs[:, 1]
    Y = X[:, :3] / (1 - X[:, 3:4] + 1e-9)
    fig = plt.figure(figsize=(20, 9), dpi=200)
    for p, (col, ttl) in enumerate([(f, "1st eigenfunction (λ₁≈%.4f)" % lam_fem), (None, "SDP-optimal edge densities ρ")]):
        ax = fig.add_subplot(1, 2, p+1, projection="3d"); ax.set_facecolor("#0b0b16")
        if col is not None:
            ax.plot_trisurf(Y[:,0], Y[:,1], Y[:,2], triangles=T, cmap="twilight_shifted", array=col[T].mean(1), alpha=.9, lw=0)
        else:
            for (i, j), rv in zip(E, r):
                ax.plot(*zip(Y[i], Y[j]), color=cm.turbo((rv - r.min())/(np.ptp(r)+1e-12)), lw=1.2)
        ax.set_title(ttl, color="w"); ax.set_axis_off()
    fig.suptitle("Clifford torus in S³ (stereographic) — SDP attack", color="w", fontsize=16)
    fig.savefig(f"{VIS}/BC_clifford_sdp.png"); plt.close(fig)
    fig, ax = plt.subplots(figsize=(12, 6), dpi=200)
    ax.scatter(range(1, 40), vals[1:40], c=vals[1:40], cmap="viridis", s=50); ax.axhline(2, color="r", ls="--", label="n = 2")
    ax.set_title("FEM spectrum of Clifford torus"); ax.legend(facecolor="#222"); fig.savefig(f"{VIS}/B_spectrum.png"); plt.close(fig)

# ---------------- D. high-dim Rayleigh-Ritz ----------------
def attack_D(nmax=12, Q=20000, deg=3, rng=np.random.default_rng(0)):
    rows = []; heat = np.full((nmax, nmax), np.nan); emb = None
    for n in range(2, nmax+1):
        for k in range(1, n//2+1):
            r, s = np.sqrt(k/n), np.sqrt((n-k)/n)
            D = n + 2
            monos = [m for d in range(1, deg+1) for m in combinations_with_replacement(range(D), d)]
            if len(monos) > 250: monos = [m for m in monos if len(m) <= 2]
            def sample():
                u = rng.normal(size=(Q, k+1)); u /= np.linalg.norm(u, axis=1, keepdims=True)
                v = rng.normal(size=(Q, n-k+1)); v /= np.linalg.norm(v, axis=1, keepdims=True)
                x = np.hstack([r*u, s*v]); nu = np.hstack([s*u, -r*v])
                F = np.empty((Q, len(monos))); G = np.empty((Q, len(monos), D))
                for a, m in enumerate(monos):
                    F[:, a] = np.prod(x[:, m], 1)
                    g = np.zeros((Q, D))
                    for p in range(len(m)):
                        rest = m[:p] + m[p+1:]; g[:, m[p]] += np.prod(x[:, rest], 1) if rest else 1
                    G[:, a] = g
                G = G - (G @ x[:, :, None]) * x[:, None, :] - (G @ nu[:, :, None]) * nu[:, None, :]
                F = np.hstack([np.ones((Q, 1)), F]); G = np.concatenate([np.zeros((Q, 1, D)), G], 1)
                return x, F, F.T @ F / Q, np.einsum("qad,qbd->ab", G, G) / Q
            x, F, Mm, Km = sample()
            w, V = la.eigh(Mm); keep = w > 1e-9 * w.max(); P = V[:, keep] / np.sqrt(w[keep])
            ev, EV = la.eigh(P.T @ Km @ P); i1 = np.argmax(ev > 1e-6); lam1 = ev[i1]
            c = P @ EV[:, i1]; _, _, M2, K2 = sample()   # held-out sample: Rayleigh quotient of the Ritz vector
            m2 = M2[0] @ c / M2[0, 0]; c2 = c.copy(); c2[0] -= m2
            rq = (c2 @ K2 @ c2) / (c2 @ M2 @ c2)
            rows.append(dict(n=n, k=k, basis=len(monos), lam1_ritz_mc=float(lam1), ratio=float(lam1/n),
                             heldout_rayleigh=float(rq), heldout_ratio=float(rq/n)))
            heat[n-1, k-1] = rq / n
            if n == 6 and k == 3: emb = (x, F, P, Km)
    RES["D"] = dict(rows=rows, max_rel_err=float(max(abs(r_["ratio"]-1) for r_ in rows)), max_heldout_rel_err=float(max(abs(r_["heldout_ratio"]-1) for r_ in rows)))
    fig, ax = plt.subplots(figsize=(11, 9), dpi=200)
    im = ax.imshow(heat[1:, :], cmap="coolwarm", vmin=0.97, vmax=1.03, origin="lower", extent=[0.5, nmax+.5, 1.5, nmax+.5])
    for r_ in rows: ax.text(r_["k"], r_["n"], f"{r_['heldout_ratio']:.3f}", ha="center", va="center", fontsize=6, color="k")
    ax.set_xlabel("k"); ax.set_ylabel("n"); ax.set_title("held-out Rayleigh quotient λ₁/n on minimal S^k×S^{n-k} ⊂ S^{n+1}")
    plt.colorbar(im); fig.savefig(f"{VIS}/D_rayleigh_ritz_heatmap.png"); plt.close(fig)
    # beautiful high-dim projection: S^3 x S^3 in S^7, first 3 Ritz eigenfunctions as coordinates
    x, F, P, Km = emb; w, V = la.eigh(P.T @ Km @ P); C = F @ P @ V[:, 1:7]
    fig = plt.figure(figsize=(20, 10), dpi=200)
    for p, ids in enumerate([(0, 1, 2), (3, 4, 5)]):
        ax = fig.add_subplot(1, 2, p+1, projection="3d"); ax.set_facecolor("#0b0b16")
        sel = slice(0, 25000); ax.scatter(*C[sel][:, ids].T, c=C[sel, (p*3+3) % 6], cmap="hsv", s=0.4, alpha=.6)
        ax.set_axis_off(); ax.set_title(f"S³(√½)×S³(√½) ⊂ S⁷ via eigenfunctions φ{ids[0]+1},φ{ids[1]+1},φ{ids[2]+1}", color="w")
    fig.savefig(f"{VIS}/D_S3xS3_eigenmap.png"); plt.close(fig)

if __name__ == "__main__":
    attack_A(); attack_BC(); attack_D()
    json.dump(RES, open(os.path.join(ROOT, "benchmarks", "convex_optimization_yau_results.json"), "w"), indent=2)
    print(json.dumps({k: {kk: vv for kk, vv in v.items() if kk != "rows"} for k, v in RES.items()}, indent=1))
