"""Impossible-zone pipeline: hunt for embedded minimal Sigma^n in S^{n+1} with
n/2 < lambda_1 < n (n=2 numerically in S^3, n=3 analytically for Clifford hypersurfaces in S^4).

Numerics are cotangent-DEC discretisations solved with shift-invert Lanczos (eigsh).
Run: python3 scripts/impossible_zone.py   (writes ./visuals and ./results)
"""
import csv
import json
import os
import time

import numpy as np
from scipy.optimize import differential_evolution
from scipy.sparse import coo_matrix, diags
from scipy.sparse.linalg import eigsh, spsolve

NAN = float("nan")


# ---------------------------------------------------------------- DEC core
def dec_ops(V, T):
    """Cotangent stiffness W (PSD) and lumped mass M for a triangle mesh in any R^d."""
    i0, i1, i2 = T.T
    e0, e1, e2 = V[i2] - V[i1], V[i0] - V[i2], V[i1] - V[i0]
    l0, l1, l2 = (np.sum(e * e, 1) for e in (e0, e1, e2))
    A = 0.5 * np.sqrt(np.maximum(l1 * l2 - np.sum(e1 * e2, 1) ** 2, 1e-30))
    c0, c1, c2 = (l1 + l2 - l0) / (8 * A), (l2 + l0 - l1) / (8 * A), (l0 + l1 - l2) / (8 * A)
    r = np.concatenate([i1, i2, i1, i2, i2, i0, i2, i0, i0, i1, i0, i1])
    c = np.concatenate([i2, i1, i1, i2, i0, i2, i2, i0, i1, i0, i0, i1])
    v = np.concatenate([-c0, -c0, c0, c0, -c1, -c1, c1, c1, -c2, -c2, c2, c2])
    W = coo_matrix((v, (r, c)), shape=(len(V),) * 2).tocsr()
    M = np.bincount(T.ravel(), weights=np.repeat(A / 3, 3), minlength=len(V))
    return W, M, float(A.sum())


def eigs(W, M, k=6, keep=None):
    """Lowest k eigenpairs of W u = lam M u (optionally restricted to index set `keep`)."""
    if keep is not None:
        W, M = W[keep][:, keep], M[keep]
    lam, U = eigsh(W.tocsc(), k=k, M=diags(M), sigma=-1e-3, which="LM")
    o = np.argsort(lam)
    return lam[o], U[:, o]


def h_sup(V, W, M):
    """sup of |H| tangential to S^3 (zero for minimal surfaces in S^3)."""
    H = -(W @ V) / M[:, None] + 2 * V
    H -= np.sum(H * V, 1, keepdims=True) * V
    return float(np.max(np.linalg.norm(H, axis=1)))


# ---------------------------------------------------------------- meshes
def grid_torus(nu, nv):
    i, j = np.meshgrid(np.arange(nu), np.arange(nv), indexing="ij")
    a, b, c = i * nv + j, ((i + 1) % nu) * nv + j, i * nv + (j + 1) % nv
    d = ((i + 1) % nu) * nv + (j + 1) % nv
    T = np.vstack([np.stack([a, b, d], -1).reshape(-1, 3), np.stack([a, d, c], -1).reshape(-1, 3)])
    u, v = 2 * np.pi * i.ravel() / nu, 2 * np.pi * j.ravel() / nv
    return u, v, T


def necked_torus(nu, eps, width, necks=2):
    """Clifford torus with `necks` catenoidal-style pinches of radius ratio eps, projected to S^3.
    eps=1 is the minimal Clifford torus; eps<1 is NOT minimal (measured by h_sup)."""
    u, v, T = grid_torus(nu, nu)
    r = np.ones_like(u)
    for c in np.arange(necks) * 2 * np.pi / necks + np.pi / necks:
        dist = np.angle(np.exp(1j * (u - c)))
        r *= 1 - (1 - eps) * np.exp(-(dist / width) ** 2)
    V = np.stack([np.cos(u), np.sin(u), r * np.cos(v), r * np.sin(v)], 1)
    return V / np.linalg.norm(V, axis=1, keepdims=True), T


def icosphere(level):
    t = (1 + 5 ** 0.5) / 2
    V = [[-1, t, 0], [1, t, 0], [-1, -t, 0], [1, -t, 0], [0, -1, t], [0, 1, t], [0, -1, -t],
         [0, 1, -t], [t, 0, -1], [t, 0, 1], [-t, 0, -1], [-t, 0, 1]]
    F = [[0, 11, 5], [0, 5, 1], [0, 1, 7], [0, 7, 10], [0, 10, 11], [1, 5, 9], [5, 11, 4],
         [11, 10, 2], [10, 7, 6], [7, 1, 8], [3, 9, 4], [3, 4, 2], [3, 2, 6], [3, 6, 8],
         [3, 8, 9], [4, 9, 5], [2, 4, 11], [6, 2, 10], [8, 6, 7], [9, 8, 1]]
    V = [np.array(p, float) / np.linalg.norm(p) for p in V]
    for _ in range(level):
        cache, F2 = {}, []
        def mid(a, b):
            key = (min(a, b), max(a, b))
            if key not in cache:
                m = V[a] + V[b]
                V.append(m / np.linalg.norm(m)); cache[key] = len(V) - 1
            return cache[key]
        for a, b, c in F:
            ab, bc, ca = mid(a, b), mid(b, c), mid(c, a)
            F2 += [[a, ab, ca], [b, bc, ab], [c, ca, bc], [ab, bc, ca]]
        F = F2
    V = np.array(V)
    return np.hstack([V, np.zeros((len(V), 1))]), np.array(F)


# ---------------------------------------------------------------- Lawson xi_{m,k}
def lawson_patch(m, k, n=36, iters=300):
    """Plateau solution of Lawson's geodesic quadrilateral P1 Q1 P2 Q2 (boundary fixed);
    xi_{m,k} (genus mk) is generated from it by Schwarz 180-degree rotations about its edges."""
    a, b = np.pi / (m + 1), np.pi / (k + 1)
    C = np.array([[1, 0, 0, 0], [0, 0, 1, 0], [np.cos(a), np.sin(a), 0, 0],
                  [0, 0, np.cos(b), np.sin(b)]], float)  # (0,0)=P1 (1,0)=Q1 (1,1)=P2 (0,1)=Q2
    U, W_ = np.meshgrid(np.linspace(0, 1, n), np.linspace(0, 1, n), indexing="ij")
    pts = (((1 - U) * (1 - W_))[..., None] * C[0] + (U * (1 - W_))[..., None] * C[1]
           + (U * W_)[..., None] * C[2] + ((1 - U) * W_)[..., None] * C[3])
    V = pts.reshape(-1, 4)
    V /= np.linalg.norm(V, axis=1, keepdims=True)
    i, j = np.meshgrid(np.arange(n - 1), np.arange(n - 1), indexing="ij")
    v00, v10, v01, v11 = i * n + j, (i + 1) * n + j, i * n + j + 1, (i + 1) * n + j + 1
    even = ((i + j) % 2 == 0)[..., None]
    T = np.vstack([np.where(even, np.stack([v00, v10, v11], -1),
                            np.stack([v00, v10, v01], -1)).reshape(-1, 3),
                   np.where(even, np.stack([v00, v11, v01], -1),
                            np.stack([v10, v11, v01], -1)).reshape(-1, 3)])
    bnd = {"u0": np.arange(n), "u1": (n - 1) * n + np.arange(n),
           "v0": np.arange(n) * n, "v1": np.arange(n) * n + n - 1}
    free = np.setdiff1d(np.arange(n * n), np.concatenate(list(bnd.values())))
    fixed = np.setdiff1d(np.arange(n * n), free)

    def hfree(V):
        W, M, _ = dec_ops(V, T)
        H = -(W @ V) / M[:, None]
        H -= np.sum(H * V, 1, keepdims=True) * V
        return float(np.max(np.linalg.norm(H[free], axis=1)))

    best = (hfree(V), V)
    for _ in range(iters):  # Pinkall-Polthier-type implicit step for Delta X = -2X on S^3
        W, M, _ = dec_ops(V, T)
        rhs = 2 * M[free, None] * V[free] - W[free][:, fixed] @ V[fixed]
        Vn = V.copy()
        Vn[free] = spsolve(W[free][:, free].tocsc(), rhs)
        Vn /= np.linalg.norm(Vn, axis=1, keepdims=True)
        step = float(np.max(np.abs(Vn - V)))
        if not np.isfinite(step):  # degenerate mesh: keep the last valid iterate
            break
        V = Vn
        hv = hfree(V)
        if hv < best[0]:
            best = (hv, V)
        elif hv > 10 * best[0]:  # the fixed-point map has started to drift: stop
            break
        if step < 1e-10:
            break
    Hi, V = best
    W, M, area = dec_ops(V, T)
    return V, T, bnd, W, M, area, Hi


def unfold_lawson(V, T, n):
    """Close up xi_{m,k}: orbit of the patch under 180-degree rotations about its boundary
    geodesics (Schwarz reflection), merging coincident vertices."""
    corners = [V[0], V[(n - 1) * n], V[n * n - 1], V[n - 1]]
    def rot(p, q):
        e1 = p / np.linalg.norm(p); e2 = q - (q @ e1) * e1; e2 /= np.linalg.norm(e2)
        return 2 * (np.outer(e1, e1) + np.outer(e2, e2)) - np.eye(4)
    patches, seen, queue = [], [], [np.eye(4)]
    while queue:
        R = queue.pop()
        P = V @ R.T
        cen = P.mean(0)
        if any(np.linalg.norm(cen - c_) < 1e-6 for c_ in seen):
            continue
        seen.append(cen); patches.append(P)
        c = [R @ x for x in corners]
        for i in range(4):
            queue.append(rot(c[i], c[(i + 1) % 4]) @ R)
        if len(patches) > 400:
            raise RuntimeError("unfolding did not close")
    allV = np.vstack(patches)
    _, idx, inv = np.unique(np.round(allV, 7), axis=0, return_index=True, return_inverse=True)
    inv = inv.ravel()
    F = np.vstack([inv[T + i * len(V)] for i in range(len(patches))])
    return allV[idx], F, len(patches)


def lawson_lambda1(V, T, n, k_eig=6):
    """Spectrum of the closed, unfolded Lawson surface; returns (lambda_1, u_1, mesh)."""
    Vc, Fc, copies = unfold_lawson(V, T, n)
    W, M, area = dec_ops(Vc, Fc)
    lam, U = eigs(W, M, k_eig)
    return float(lam[1]), U[:, 1], Vc, Fc, copies, area, lam


# ---------------------------------------------------------------- n=3 analytic
def clifford_hyper_l1(p, n=3):
    """Minimal Clifford hypersurface S^p(sqrt(p/n)) x S^{n-p}(sqrt((n-p)/n)) in S^{n+1}."""
    q = n - p
    vals = [p / (p / n), q / (q / n)]  # first eigenvalue of S^p(r) is p/r^2
    return min(vals)


# ---------------------------------------------------------------- pipeline
def main(out_v="visuals", out_r="results", quick=False):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    os.makedirs(out_v, exist_ok=True)
    os.makedirs(out_r, exist_ok=True)
    t0, rows, log = time.time(), [], {}

    def rec(fam, g, area, neck, morse, nv, l1, err, n=2, H=0.0, minimal=True, src="theorem"):
        """morse_index is quoted from the literature (src), never computed here."""
        rows.append(dict(family=fam, n=n, genus=g, area=area, neck_radius=neck, morse_index=morse,
                         morse_source=src, mesh_vertices=nv, lambda_1=l1,
                         discretization_error=err, gap_margin=l1 - n / 2, sup_H=H,
                         minimal=minimal, copies=1, mesh_genus=g, lambda_next=NAN,
                         u1_nonlinear_residual=NAN, in_impossible_zone=bool(
                             minimal and n / 2 + 3 * err < l1 < n - 3 * err - 0.02)))

    # 1. calibration
    calib = {"sphere": [], "clifford": []}
    for lev in ([2, 3] if quick else [2, 3, 4, 5]):
        V, T = icosphere(lev)
        W, M, A = dec_ops(V, T)
        l1 = eigs(W, M, 4)[0][1]
        h = float(np.mean(np.linalg.norm(V[T[:, 0]] - V[T[:, 1]], axis=1)))
        calib["sphere"].append(dict(h=h, nv=len(V), lambda_1=float(l1), err=abs(l1 - 2)))
    for nu in ([16, 32] if quick else [16, 32, 64, 128]):
        V, T = necked_torus(nu, 1.0, 1.0)
        W, M, A = dec_ops(V, T)
        l1 = eigs(W, M, 4)[0][1]
        calib["clifford"].append(dict(h=2 * np.pi / nu / 2 ** .5, nv=len(V), lambda_1=float(l1),
                                      err=abs(l1 - 2), area=A))
    s, c = calib["sphere"][-1], calib["clifford"][-1]
    rec("equatorial_S2", 0, 4 * np.pi, NAN, 1, s["nv"], s["lambda_1"], s["err"])
    rec("clifford_torus", 1, 2 * np.pi ** 2, NAN, 5, c["nv"], c["lambda_1"], c["err"])
    log["calibration"] = calib

    # 2. Lawson sweep (adversarial: exhaustive over (m,k), argmin lambda_1)
    pairs = [(1, 1), (2, 1), (3, 1)] if quick else [
        (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (2, 2), (3, 2), (4, 2), (3, 3), (5, 2)]
    npatch = 16 if quick else 30
    law = {}
    for m, k in pairs:
        res = []
        for npc in (npatch // 2 + 1, npatch):
            V, T, bnd, W, M, _, Hs = lawson_patch(m, k, npc, iters=300)
            res.append((lawson_lambda1(V, T, npc), Hs))
        (l1c, *_), ((l1, u1, Vc, Fc, copies, area, lam), Hs) = res[0][0], res[1]
        l1 = l1 + (l1 - l1c) / 3  # Richardson extrapolation (O(h^2) scheme, h halved)
        err = abs(l1 - l1c)  # conservative: full coarse-to-extrapolated gap
        morse = 2 * m + 3 if k == 1 else NAN  # Kapouleas-Wiygul: ind(xi_{g,1}) = 2g+3
        rec(f"lawson_xi_{m}_{k}", m * k, area, NAN, morse, len(Vc), l1, err, H=Hs,
            src="Kapouleas-Wiygul 2g+3" if k == 1 else "unknown")
        nE = len({tuple(sorted(e)) for f in Fc for e in ((f[0], f[1]), (f[1], f[2]),
                                                          (f[2], f[0]))})
        coef = np.linalg.lstsq(Vc, u1, rcond=None)[0]  # is u_1 a coordinate function?
        rows[-1].update(copies=copies, mesh_genus=(2 - (len(Vc) - nE + len(Fc))) // 2,
                        lambda_next=float(lam[5]),
                        u1_nonlinear_residual=float(np.linalg.norm(u1 - Vc @ coef)
                                                    / np.linalg.norm(u1)))
        law[(m, k)] = (Vc, Fc, u1, l1, copies)

    # 3. necked Clifford tori: DE minimises lambda_1 + penalty * sup|H|
    nu = 24 if quick else 48
    traj = []

    def obj(x):
        V, T = necked_torus(nu, x[0], x[1], int(round(x[2])))
        W, M, A = dec_ops(V, T)
        l1 = eigs(W, M, 3)[0][1]
        H = h_sup(V, W, M)
        traj.append([*x, l1, H])
        return l1 + 10.0 * H

    de = differential_evolution(obj, [(0.05, 1.0), (0.2, 1.2), (1, 4)], seed=0,
                                maxiter=4 if quick else 15, popsize=6, tol=1e-6, polish=False)
    traj = np.array(traj)
    log["de_optimum"] = dict(eps=de.x[0], width=de.x[1], necks=round(de.x[2]), objective=de.fun)
    neck_scan = []
    for necks in (1, 2, 3):
        for eps in np.linspace(0.05, 1.0, 6 if quick else 12):
            V, T = necked_torus(nu, eps, 0.5, necks)
            W, M, A = dec_ops(V, T)
            l1 = eigs(W, M, 3)[0][1]
            H = h_sup(V, W, M)
            neck_scan.append((necks, eps, l1, H, A))
            rec(f"necked_clifford_{necks}neck", 1, A, eps, NAN, len(V), float(l1), NAN, H=H,
                minimal=H < 1e-6, src="n/a")
    neck_scan = np.array(neck_scan)

    # 4. n = 3 Clifford hypersurfaces in S^4 (analytic)
    vol = 2 * np.pi * np.sqrt(1 / 3) * 4 * np.pi * (2 / 3)  # |S^1(r1)| |S^2(r2)|
    rec("clifford_S1xS2", NAN, vol, NAN, 6, 0, clifford_hyper_l1(1), 0.0, n=3,
        src="index n+3 of Clifford hypersurfaces")
    rec("equatorial_S3", NAN, 2 * np.pi ** 2, NAN, 1, 0, 3.0, 0.0, n=3)

    # 5. Choi-Wang defect heatmap over (m,k) (lambda_1 - n/2, the slack above the proven floor)
    mk = np.full((7, 4), np.nan)
    for r in rows:
        if r["family"].startswith("lawson"):
            m, k = map(int, r["family"].split("_")[2:])
            mk[m, k] = r["lambda_1"] - 1.0

    # ---------------------------------------------------------- figures
    plt.style.use("dark_background")
    # Fig 1
    fig, ax = plt.subplots(1, 3, figsize=(19, 6))
    lr = [r for r in rows if r["family"].startswith("lawson")]
    for a in ax:
        a.axhspan(1, 2, color="#ff006e", alpha=0.12, label="unproven zone (n/2, n)")
        a.axhline(1, color="#ffbe0b", ls="--", lw=2, label="proven floor n/2 (Choi-Wang)")
        a.axhline(2, color="#3a86ff", ls="--", lw=2, label="ceiling n (coordinates)")
        a.grid(alpha=0.2)
    g = np.array([r["genus"] for r in lr]); l = np.array([r["lambda_1"] for r in lr])
    e = np.nan_to_num(np.array([r["discretization_error"] for r in lr]))
    sc = ax[0].scatter(g, l, c=g, cmap="plasma", s=90, edgecolor="w", zorder=5)
    ax[0].errorbar(g, l, yerr=3 * e, fmt="none", ecolor="w", alpha=.6)
    ax[0].set(xlabel="genus", ylabel=r"$\lambda_1$",
              title=r"Lawson $\xi_{m,k}$: $\lambda_1$ vs genus",
              ylim=(0, 2.6))
    ax[1].scatter([r["area"] for r in lr], l, c=g, cmap="plasma", s=90, edgecolor="w")
    ax[1].scatter([2 * np.pi ** 2], [calib["clifford"][-1]["lambda_1"]], marker="*", s=300,
                  c="#06d6a0", label="Clifford")
    ax[1].set(xlabel="area", title=r"$\lambda_1$ vs area (minimal, embedded)", ylim=(0, 2.6))
    for nk, col in zip((1, 2, 3), ("#00f5d4", "#fee440", "#f15bb5")):
        s_ = neck_scan[neck_scan[:, 0] == nk]
        ax[2].plot(s_[:, 1], s_[:, 2], "o-", color=col, label=f"{nk} neck(s)")
    ax2 = ax[2].twinx(); ax2.semilogy(neck_scan[neck_scan[:, 0] == 2][:, 1],
                                      neck_scan[neck_scan[:, 0] == 2][:, 3], "w:", label="sup|H|")
    ax2.set_ylabel(r"sup $|H|$ (2 necks)")
    ax[2].set(xlabel=r"neck radius ratio $\varepsilon$", title="necked Clifford proxy (non-minimal "
              r"for $\varepsilon<1$)", ylim=(0, 2.6))
    for a in ax: a.legend(fontsize=7, loc="lower right")
    fig.colorbar(sc, ax=ax[0], label="genus")
    fig.suptitle("Spectral gap landscape, n=2 in $S^3$: no minimal candidate enters (1, 2)",
                 fontsize=14, weight="bold")
    fig.savefig(f"{out_v}/spectral_gap_landscape.png", dpi=300, bbox_inches="tight"); plt.close()

    # Fig 2
    def stereo(V):
        """Stereographic projection from the point of S^3 farthest from the surface."""
        C = np.random.default_rng(0).normal(size=(2000, 4))
        C /= np.linalg.norm(C, axis=1, keepdims=True)
        p = C[np.argmin((C @ V[::5].T).max(1))]
        w = p - np.eye(4)[3]
        X = V - 2 * np.outer(V @ w, w) / (w @ w)  # Householder: p -> north pole
        return X[:, :3] / (1 - X[:, 3])[:, None]
    worst = min(law, key=lambda k_: law[k_][3])
    Vn, Tn = necked_torus(nu, 0.3, 0.5, 2)
    Wn, Mn, _ = dec_ops(Vn, Tn)
    un = eigs(Wn, Mn, 3)[1][:, 1]
    from matplotlib.colors import ListedColormap
    band = plt.cm.coolwarm(np.linspace(0, 1, 256))
    band[122:134] = (0.22, 1.0, 0.08, 1.0)  # |u| < ~5% of max: nodal band in neon green
    nodal_cmap = ListedColormap(band)
    fig = plt.figure(figsize=(16, 7))
    for idx, (V, T, u, ttl) in enumerate([
            (law[worst][0], law[worst][1], law[worst][2],
             rf"Lawson $\xi_{{{worst[0]},{worst[1]}}}$ (closed), $u_1$ "
             rf"($\lambda_1$={law[worst][3]:.3f})"),
            (Vn, Tn, un, r"2-neck Clifford proxy $\varepsilon=0.3$, $u_1$")]):
        a = fig.add_subplot(1, 2, idx + 1, projection="3d")
        P = stereo(V); fc = u[T].mean(1); vm = np.abs(fc).max()
        s_ = a.plot_trisurf(P[:, 0], P[:, 1], P[:, 2], triangles=T, cmap=nodal_cmap,
                            edgecolor="none", vmin=-vm, vmax=vm)
        s_.set_array(fc)
        a.set_title(ttl); a.axis("off")
    fig.suptitle("First eigenfunctions (stereographic), green band = nodal set", weight="bold")
    fig.savefig(f"{out_v}/eigenfunction_nodal_3d.png", dpi=300, bbox_inches="tight"); plt.close()

    # Fig 3
    fig, ax = plt.subplots(1, 2, figsize=(15, 6))
    for key, col in (("sphere", "#ffbe0b"), ("clifford", "#06d6a0")):
        h = [d["h"] for d in calib[key]]; er = [max(d["err"], 1e-14) for d in calib[key]]
        ax[0].loglog(h, er, "o-", color=col, label=key if key == "sphere" else
                     "clifford (exact: chordal 5-point identity)")
        if len(h) > 1 and key == "sphere":
            ax[0].text(h[-1], er[-1], f" slope {np.polyfit(np.log(h), np.log(er), 1)[0]:.2f}",
                       color=col)
    ax[0].set(xlabel="h", ylabel=r"$|\lambda_1-2|$", title="mesh convergence"); ax[0].legend()
    ax[0].grid(alpha=.2, which="both")
    im = ax[1].imshow(mk[1:, 1:], cmap="turbo", origin="lower", extent=[.5, 3.5, .5, 6.5],
                      aspect="auto", vmin=0, vmax=1)
    for (mi, ki), val in np.ndenumerate(mk):
        if np.isfinite(val):
            ax[1].text(ki, mi, f"{val + 1:.4f}", ha="center", va="center", color="w", fontsize=9)
    ax[1].set(xlabel="k", ylabel="m",
              title=r"Choi-Wang slack $\lambda_1(\xi_{m,k}) - n/2$ (cells: $\lambda_1$)")
    fig.colorbar(im, ax=ax[1])
    fig.savefig(f"{out_v}/mesh_convergence_and_reilly_defect.png", dpi=300, bbox_inches="tight")
    plt.close()

    # ---------------------------------------------------------- tables
    with open(f"{out_r}/impossible_zone_sweep.csv", "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0])); w.writeheader(); w.writerows(rows)
    minimal = [r for r in rows if r["minimal"]]
    summary = dict(runtime_s=time.time() - t0, records=rows, log={
        **{k_: v for k_, v in log.items() if k_ != "calibration"}, "calibration": calib},
        min_lambda1_minimal=min(r["lambda_1"] / r["n"] for r in minimal) * 2,
        impossible_zone_hits=[r["family"] for r in rows if r["in_impossible_zone"]],
        de_trajectory=traj.tolist())
    with open(f"{out_r}/summary_metrics.json", "w") as f:
        json.dump(summary, f, indent=1, default=float)
    return summary


if __name__ == "__main__":
    s = main()
    print(f"min lambda_1 (minimal, rescaled to n=2): {s['min_lambda1_minimal']:.4f}  "
          f"zone hits: {s['impossible_zone_hits']}  ({s['runtime_s']:.0f}s)")
