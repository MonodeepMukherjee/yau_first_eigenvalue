import os, json, time
import numpy as np
import matplotlib.pyplot as plt
from scipy.sparse import coo_matrix, diags
from scipy.sparse.linalg import eigsh

os.makedirs("visuals", exist_ok=True)
os.makedirs("results", exist_ok=True)

def stereo(p):
    return p[:, :3] / (1.0 - np.clip(p[:, 3], -0.96, 0.96))[:, None]

def build_quad(m, k, n=46):
    a, b = np.pi / (2.0 * (m + 1)), np.pi / (2.0 * (k + 1))
    P = np.array([[1, 0, 0, 0], [np.cos(a), np.sin(a), 0, 0], [0, 0, 1, 0], [0, 0, np.cos(b), np.sin(b)]])
    U, V = np.meshgrid(np.linspace(0, 1, n), np.linspace(0, 1, n), indexing="ij")
    pts = ((1 - U) * (1 - V))[..., None] * P[0] + (U * (1 - V))[..., None] * P[1] + ((1 - U) * V)[..., None] * P[2] + (U * V)[..., None] * P[3]
    verts = pts.reshape(-1, 4) / np.linalg.norm(pts.reshape(-1, 4), axis=-1, keepdims=True)
    i, j = np.meshgrid(np.arange(n - 1), np.arange(n - 1), indexing="ij")
    v00, v10, v01, v11 = i * n + j, (i + 1) * n + j, i * n + j + 1, (i + 1) * n + j + 1
    even = ((i + j) % 2 == 0)
    t1 = np.where(even[..., None], np.stack([v00, v10, v11], -1), np.stack([v00, v10, v01], -1)).reshape(-1, 3)
    t2 = np.where(even[..., None], np.stack([v00, v11, v01], -1), np.stack([v10, v11, v01], -1)).reshape(-1, 3)
    bnd = {"u0": np.arange(n), "u1": (n - 1) * n + np.arange(n), "v0": np.arange(n) * n, "v1": np.arange(n) * n + (n - 1)}
    return verts, np.vstack([t1, t2]), bnd, (a, b)

def proj_bnd(V, bnd, a, b):
    V[bnd["u0"], 1] = 0.0
    c1 = V[bnd["u1"], 0] * np.cos(a) + V[bnd["u1"], 1] * np.sin(a)
    V[bnd["u1"], 0], V[bnd["u1"], 1] = c1 * np.cos(a), c1 * np.sin(a)
    V[bnd["v0"], 3] = 0.0
    c2 = V[bnd["v1"], 2] * np.cos(b) + V[bnd["v1"], 3] * np.sin(b)
    V[bnd["v1"], 2], V[bnd["v1"], 3] = c2 * np.cos(b), c2 * np.sin(b)
    V /= np.linalg.norm(V, axis=-1, keepdims=True)

def dec_ops(V, T):
    i0, i1, i2 = T[:, 0], T[:, 1], T[:, 2]
    l0s, l1s, l2s = np.sum((V[i2] - V[i1])**2, 1), np.sum((V[i0] - V[i2])**2, 1), np.sum((V[i1] - V[i0])**2, 1)
    l0, l1, l2 = np.sqrt(np.maximum(l0s, 1e-24)), np.sqrt(np.maximum(l1s, 1e-24)), np.sqrt(np.maximum(l2s, 1e-24))
    s = 0.5 * (l0 + l1 + l2)
    A = np.sqrt(np.maximum(s * (s - l0) * (s - l1) * (s - l2), 1e-24))
    c0, c1, c2 = (l1s + l2s - l0s) / (8 * A), (l2s + l0s - l1s) / (8 * A), (l0s + l1s - l2s) / (8 * A)
    rows = np.concatenate([i1, i2, i1, i2, i2, i0, i2, i0, i0, i1, i0, i1])
    cols = np.concatenate([i2, i1, i1, i2, i0, i2, i2, i0, i1, i0, i0, i1])
    vals = np.concatenate([-c0, -c0, c0, c0, -c1, -c1, c1, c1, -c2, -c2, c2, c2])
    W = coo_matrix((vals, (rows, cols)), shape=(len(V), len(V))).tocsr()
    M = np.bincount(T.ravel(), weights=np.repeat(A / 3.0, 3), minlength=len(V))
    return W, M, A

def relax_lawson(m, k, n=46, iters=700, dt=0.16):
    V, T, bnd, (a, b) = build_quad(m, k, n)
    proj_bnd(V, bnd, a, b)
    a_hist, h_hist = [], []
    for it in range(iters):
        W, M, A = dec_ops(V, T)
        a_hist.append(float(np.sum(A)))
        H = -(W @ V) / np.maximum(M[:, None], 1e-16)
        Ht = H - np.sum(H * V, axis=1, keepdims=True) * V
        mH = float(np.max(np.linalg.norm(Ht, axis=1)))
        h_hist.append(mH)
        if mH < 1e-5 and it > 120:
            break
        V = V + dt * np.minimum(M[:, None], np.median(M) * 1.5) * Ht
        V /= np.linalg.norm(V, axis=-1, keepdims=True)
        proj_bnd(V, bnd, a, b)
    W, M, A = dec_ops(V, T)
    return V, T, bnd, W, M, float(np.sum(A)) * 4.0 * (m + 1) * (k + 1), a_hist, h_hist

def dec_spectrum(W, M, bnd):
    def solve_sector(dir_nodes, k_eig):
        Wd, Md = W.tolil(), M.copy()
        for idx in dir_nodes:
            Wd[idx, :] = 0.0; Wd[:, idx] = 0.0; Wd[idx, idx] = 1e6; Md[idx] = 1.0
        return np.sort(np.real(eigsh(Wd.tocsc(), k=k_eig, M=diags(Md), sigma=0.05, which="LM", return_eigenvectors=False)))
    e_x2 = solve_sector(bnd["u0"], 3)
    e_x4 = solve_sector(bnd["v0"], 3)
    e_neu = solve_sector([], 5)
    e_odd = solve_sector(np.unique(np.concatenate([bnd["u0"], bnd["v0"]])), 3)
    return float(0.5 * (e_x2[0] + e_x4[0])), float(e_neu[1]), float(e_odd[0]), e_neu.tolist()

def expand_3d(V, T, m, k, max_c=24):
    a, b = np.pi / (2.0 * (m + 1)), np.pi / (2.0 * (k + 1))
    pv, pf, off = [], [], 0
    for iu in range(min(2 * (m + 1), 6)):
        vu = V.copy()
        if iu % 2: vu[:, 1] *= -1
        ang1 = ((iu + 1) // 2) * 2.0 * a
        vu[:, 0], vu[:, 1] = np.cos(ang1) * vu[:, 0] - np.sin(ang1) * vu[:, 1], np.sin(ang1) * vu[:, 0] + np.cos(ang1) * vu[:, 1]
        for iv in range(min(2 * (k + 1), 6)):
            vuv = vu.copy()
            if iv % 2: vuv[:, 3] *= -1
            ang2 = ((iv + 1) // 2) * 2.0 * b
            vuv[:, 2], vuv[:, 3] = np.cos(ang2) * vuv[:, 2] - np.sin(ang2) * vuv[:, 3], np.sin(ang2) * vuv[:, 2] + np.cos(ang2) * vuv[:, 3]
            pv.append(stereo(vuv))
            fs = T + off
            pf.append(fs[:, [0, 2, 1]] if (iu + iv) % 2 else fs)
            off += len(V)
            if len(pv) >= max_c: return np.vstack(pv), np.vstack(pf)
    return np.vstack(pv), np.vstack(pf)

t0 = time.time()
pairs = [(1, 1), (2, 1), (2, 2), (3, 1), (3, 2), (4, 2), (5, 3)]
res, meshes = {}, {}

for m, k in pairs:
    V, T, bnd, W, M, area, ah, hh = relax_lawson(m, k)
    l1, linv, lodd, neu = dec_spectrum(W, M, bnd)
    res[f"xi_{m}_{k}"] = {"m": m, "k": k, "genus": m * k, "total_minimal_area": area, "dec_lambda_1": l1, "rel_err_pct": 100.0 * abs(l1 - 2.0) / 2.0, "lambda_1_inv": linv, "lambda_odd_odd": lodd, "neumann_lowest_5": neu, "final_H_inf": hh[-1], "steps": len(ah)}
    if (m, k) in [(2, 1), (3, 2)]: meshes[(m, k)] = (V, T, ah, hh)

plt.style.use("dark_background")
fig = plt.figure(figsize=(18.5, 11.2), dpi=320)
gs = fig.add_gridspec(2, 3, hspace=0.28, wspace=0.24)

for idx, ((m, k), title, cmap, col, elev, azim) in enumerate([
    ((2, 1), r"Lawson Genus-2 $\xi_{2,1} \subset S^3$", "plasma", "#ffd166", 26, 38),
    ((3, 2), r"Lawson Genus-6 $\xi_{3,2} \subset S^3$", "turbo", "#06d6a0", 22, 52)
]):
    ax = fig.add_subplot(gs[0, idx], projection="3d")
    V3, F3 = expand_3d(meshes[(m, k)][0], meshes[(m, k)][1], m, k, 24)
    cval = np.linalg.norm(V3, axis=1) if idx == 0 else V3[:, 2]
    s = ax.plot_trisurf(V3[:, 0], V3[:, 1], V3[:, 2], triangles=F3, cmap=cmap, edgecolor="none", alpha=0.94, shade=True)
    s.set_array(np.mean(cval[F3], axis=1))
    ax.set_title(title, fontsize=11, pad=8, color=col)
    ax.set_xlim(-1.45, 1.45); ax.set_ylim(-1.45, 1.45); ax.set_zlim(-1.25, 1.25)
    ax.view_init(elev=elev, azim=azim); ax.axis("off")

x = np.arange(len(pairs))
lbls = [rf"$\xi_{{{m},{k}}}$" + f"\n(g={m*k})" for m, k in pairs]

ax3 = fig.add_subplot(gs[0, 2])
ax3.plot(x, [res[f"xi_{m}_{k}"]["dec_lambda_1"] for m, k in pairs], "o-", color="#00f5d4", lw=2.4, label=r"DEC $\lambda_1(\xi_{m,k})$")
ax3.plot(x, [res[f"xi_{m}_{k}"]["lambda_1_inv"] for m, k in pairs], "s--", color="#fee440", lw=1.9, label=r"Invariant $\lambda_{1,\mathrm{inv}}$")
ax3.plot(x, [res[f"xi_{m}_{k}"]["lambda_odd_odd"] for m, k in pairs], "^:", color="#f15bb5", lw=1.9, label=r"Mixed Odd $\lambda_{\mathrm{odd,odd}}$")
ax3.axhline(2.0, color="#ff4d6d", ls="--", lw=2.0, label=r"Yau Target ($\lambda_1 = 2$)")
ax3.set_title(r"Cotangent-DEC Spectrum Across $\xi_{m,k}$", fontsize=11)
ax3.set_xticks(x); ax3.set_xticklabels(lbls, fontsize=8.5); ax3.set_ylim(0.5, 10.5); ax3.grid(True, alpha=0.22); ax3.legend(fontsize=8)

ax4 = fig.add_subplot(gs[1, 0])
gens = [m * k for m, k in pairs]
areas = [res[f"xi_{m}_{k}"]["total_minimal_area"] for m, k in pairs]
ax4.plot(gens, areas, "-", color="#4cc9f0", lw=2.0)
ax4.scatter(gens, areas, c=gens, cmap="cool", s=110, zorder=5, edgecolors="white")
for (m, k), gv, av in zip(pairs, gens, areas):
    ax4.annotate(rf"$\xi_{{{m},{k}}}$ ({av:.2f})", (gv, av), textcoords="offset points", xytext=(0, 8), ha="center", fontsize=8)
ax4.axhline(8 * np.pi, color="#ff4d6d", ls="--", lw=1.8, label=r"$8\pi \approx 25.133$")
ax4.axhline(2 * np.pi**2, color="#ffd166", ls=":", lw=1.8, label=r"Clifford $2\pi^2 \approx 19.739$")
ax4.set_title(r"Minimal Area $|\xi_{m,k}|$ vs. Genus $g=mk$", fontsize=11); ax4.set_ylim(18.5, 26.5); ax4.grid(True, alpha=0.22); ax4.legend(fontsize=8)

ax5 = fig.add_subplot(gs[1, 1])
_, _, ah32, hh32 = meshes[(3, 2)]
it32 = np.arange(1, len(hh32) + 1)
ax5.semilogy(it32, hh32, color="#ff9f1c", lw=2.2, label=r"$\|H_{\mathrm{tang}}\|_\infty$")
ax5t = ax5.twinx()
ax5t.plot(it32, np.array(ah32) * 48.0, color="#2ec4b6", lw=2.0, ls="--", label=r"Area $|\xi_{3,2}|$")
ax5.set_title(r"Plateau Relaxation on $\xi_{3,2}$ ($46\times 46$ Grid)", fontsize=11); ax5.grid(True, alpha=0.22)

ax6 = fig.add_subplot(gs[1, 2])
errs = [res[f"xi_{m}_{k}"]["rel_err_pct"] for m, k in pairs]
bars = ax6.bar(x, errs, color=plt.cm.viridis(np.linspace(0.25, 0.9, len(pairs))), edgecolor="white")
for b_i, e_i in zip(bars, errs):
    ax6.text(b_i.get_x() + b_i.get_width() / 2, e_i + 0.015, f"{e_i:.3f}%", ha="center", va="bottom", fontsize=8)
ax6.set_title(r"DEC Spectral Error $|\lambda_1^{\mathrm{DEC}} - 2|/2$ (%)", fontsize=11)
ax6.set_xticks(x); ax6.set_xticklabels(lbls, fontsize=8.5); ax6.set_ylim(0, max(errs) * 1.35 + 0.05); ax6.grid(True, alpha=0.22, axis="y")

elapsed = time.time() - t0
fig.suptitle(rf"Dihedral DEC Verification of Yau's Conjecture ($\lambda_1(\xi_{{m,k}}) = 2$)  |  {elapsed:.1f}s", fontsize=14, fontweight="bold", y=0.98)
fig_path = "visuals/lawson_dec_minimal_surfaces_3d_spectrum.png"
plt.savefig(fig_path, dpi=320, bbox_inches="tight")
plt.close()

res["_meta"] = {"runtime_s": elapsed, "grid": "46x46", "dpi": 320}
with open("results/lawson_dec_spectrum_metrics.json", "w") as f:
    json.dump(res, f, indent=2)
print(f"Saved {fig_path} in {elapsed:.2f}s")
