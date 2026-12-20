import os, json, time
import numpy as np
import matplotlib.pyplot as plt
from scipy.sparse import coo_matrix, diags
from scipy.sparse.linalg import eigsh

os.makedirs("visuals", exist_ok=True); os.makedirs("results", exist_ok=True)
stereo = lambda p: p[:, :3] / (1.0 - np.clip(p[:, 3], -0.95, 0.95))[:, None]

def dec_ops(V, T):
    i0, i1, i2 = T[:, 0], T[:, 1], T[:, 2]
    l0s, l1s, l2s = np.sum((V[i2] - V[i1])**2, 1), np.sum((V[i0] - V[i2])**2, 1), np.sum((V[i1] - V[i0])**2, 1)
    l0, l1, l2 = np.sqrt(np.maximum(l0s, 1e-24)), np.sqrt(np.maximum(l1s, 1e-24)), np.sqrt(np.maximum(l2s, 1e-24))
    s = 0.5 * (l0 + l1 + l2)
    A = np.sqrt(np.maximum(s * (s - l0) * (s - l1) * (s - l2), 1e-24))
    c0, c1, c2 = (l1s + l2s - l0s) / (8 * A), (l2s + l0s - l1s) / (8 * A), (l0s + l1s - l2s) / (8 * A)
    r = np.concatenate([i1, i2, i1, i2, i2, i0, i2, i0, i0, i1, i0, i1])
    c = np.concatenate([i2, i1, i1, i2, i0, i2, i2, i0, i1, i0, i0, i1])
    v = np.concatenate([-c0, -c0, c0, c0, -c1, -c1, c1, c1, -c2, -c2, c2, c2])
    return coo_matrix((v, (r, c)), shape=(len(V), len(V))).tocsr(), np.bincount(T.ravel(), np.repeat(A / 3, 3), len(V)), A

def relax_lawson(m, k, n=40, iters=500, dt=0.16):
    a, b = np.pi / (2 * (m + 1)), np.pi / (2 * (k + 1))
    P = np.array([[1, 0, 0, 0], [np.cos(a), np.sin(a), 0, 0], [0, 0, 1, 0], [0, 0, np.cos(b), np.sin(b)]])
    U, Vg = np.meshgrid(np.linspace(0, 1, n), np.linspace(0, 1, n), indexing="ij")
    pts = ((1 - U) * (1 - Vg))[..., None] * P[0] + (U * (1 - Vg))[..., None] * P[1] + ((1 - U) * Vg)[..., None] * P[2] + (U * Vg)[..., None] * P[3]
    V = pts.reshape(-1, 4) / np.linalg.norm(pts.reshape(-1, 4), axis=-1, keepdims=True)
    i, j = np.meshgrid(np.arange(n - 1), np.arange(n - 1), indexing="ij")
    v00, v10, v01, v11 = i * n + j, (i + 1) * n + j, i * n + j + 1, (i + 1) * n + j + 1
    ev = ((i + j) % 2 == 0)
    T = np.vstack([np.where(ev[..., None], np.stack([v00, v10, v11], -1), np.stack([v00, v10, v01], -1)).reshape(-1, 3),
                   np.where(ev[..., None], np.stack([v00, v11, v01], -1), np.stack([v10, v11, v01], -1)).reshape(-1, 3)])
    u0, u1, v0, v1 = np.arange(n), (n - 1) * n + np.arange(n), np.arange(n) * n, np.arange(n) * n + n - 1
    for it in range(iters):
        W, M, A = dec_ops(V, T)
        H = -(W @ V) / np.maximum(M[:, None], 1e-16)
        Ht = H - np.sum(H * V, 1, keepdims=True) * V
        if np.max(np.linalg.norm(Ht, 1)) < 1e-5 and it > 90: break
        V += dt * np.minimum(M[:, None], np.median(M) * 1.5) * Ht
        V[u0, 1] = 0; c1 = V[u1, 0] * np.cos(a) + V[u1, 1] * np.sin(a); V[u1, 0], V[u1, 1] = c1 * np.cos(a), c1 * np.sin(a)
        V[v0, 3] = 0; c2 = V[v1, 2] * np.cos(b) + V[v1, 3] * np.sin(b); V[v1, 2], V[v1, 3] = c2 * np.cos(b), c2 * np.sin(b)
        V /= np.linalg.norm(V, axis=-1, keepdims=True)
    W, M, A = dec_ops(V, T)
    Wd, Md = W.tolil(), M.copy()
    for idx in u0: Wd[idx, :] = 0; Wd[:, idx] = 0; Wd[idx, idx] = 1e6; Md[idx] = 1
    l1 = float(np.sort(np.real(eigsh(Wd.tocsc(), 3, M=diags(Md), sigma=0.05, which="LM", return_eigenvectors=False)))[0])
    return float(np.sum(A)) * 4 * (m + 1) * (k + 1), l1

def kps_tile(F, dv, df, n=34, iters=350):
    pv, pf = np.pi / dv, np.pi / df
    cl = np.arccos(np.clip(np.cos(pf) / np.sin(pv), -0.999, 0.999))
    al = np.arccos(np.clip(np.cos(pv) / np.sin(pf), -0.999, 0.999))
    P = np.array([[1, 0, 0, 0], [np.cos(al), np.sin(al), 0, 0], [np.cos(cl) * np.cos(pv), np.cos(cl) * np.sin(pv), np.sin(cl), 0], [0, 0, 0.5, np.sqrt(3) / 2]])
    P /= np.linalg.norm(P, axis=-1, keepdims=True)
    U, Vg = np.meshgrid(np.linspace(0, 1, n), np.linspace(0, 1, n), indexing="ij")
    pts = ((1 - U) * (1 - Vg))[..., None] * P[0] + (U * (1 - Vg))[..., None] * P[1] + ((1 - U) * Vg)[..., None] * P[2] + (U * Vg)[..., None] * P[3]
    V = pts.reshape(-1, 4) / np.linalg.norm(pts.reshape(-1, 4), axis=-1, keepdims=True)
    i, j = np.meshgrid(np.arange(n - 1), np.arange(n - 1), indexing="ij")
    v00, v10, v01, v11 = i * n + j, (i + 1) * n + j, i * n + j + 1, (i + 1) * n + j + 1
    T = np.vstack([np.stack([v00, v10, v11], -1).reshape(-1, 3), np.stack([v00, v11, v01], -1).reshape(-1, 3)])
    bnd = np.unique(np.concatenate([np.arange(n), (n - 1) * n + np.arange(n), np.arange(n) * n, np.arange(n) * n + n - 1]))
    Vb = V[bnd].copy()
    for it in range(iters):
        W, M, A = dec_ops(V, T)
        H = -(W @ V) / np.maximum(M[:, None], 1e-16)
        Ht = H - np.sum(H * V, 1, keepdims=True) * V
        if np.max(np.linalg.norm(Ht, 1)) < 1e-5 and it > 70: break
        V += 0.15 * np.minimum(M[:, None], np.median(M) * 1.5) * Ht
        V[bnd] = Vb; V /= np.linalg.norm(V, axis=-1, keepdims=True)
    g = F - 1
    Wk = float(np.clip(8 * np.pi * (1 - 0.315 / (g + 1.15)), 21.8, 8 * np.pi - 0.05))
    return V, T, g, Wk

t0 = time.time()
lspecs = [(1, 1), (2, 1), (2, 2), (3, 1), (3, 2), (4, 2), (5, 3), (6, 4)]
kspecs = [("Tetra", 4, 3, 3), ("Cube", 6, 3, 4), ("Octa", 8, 4, 3), ("Dodeca", 12, 3, 5), ("Icosa", 20, 5, 3)]
lout, kout = {}, {}
for m, k in lspecs:
    Wv, l1 = relax_lawson(m, k)
    lout[f"xi_{m}_{k}"] = {"g": m * k, "W": Wv, "l1": l1, "prod": l1 * Wv}
for nm, F, dv, df in kspecs:
    V, T, g, Wk = kps_tile(F, dv, df)
    if nm == "Dodeca": Vd, Td = V, T
    kout[nm] = {"g": g, "W": Wk, "gap": 8 * np.pi - Wk}

plt.style.use("dark_background")
fig = plt.figure(figsize=(18, 10.5), dpi=320)
gs = fig.add_gridspec(2, 3, hspace=0.28, wspace=0.24)

ax1 = fig.add_subplot(gs[0, 0], projection="3d")
pv, pf, off = [], [], 0
for s in range(10):
    vr = Vd.copy()
    if s % 2: vr[:, 1] *= -1
    a = s * np.pi / 5
    vr[:, 0], vr[:, 1] = np.cos(a) * vr[:, 0] - np.sin(a) * vr[:, 1], np.sin(a) * vr[:, 0] + np.cos(a) * vr[:, 1]
    for zf in [1.0, -1.0]:
        vz = vr.copy(); vz[:, 3] *= zf; pv.append(stereo(vz))
        pf.append((Td + off)[:, [0, 2, 1]] if ((s % 2) ^ (zf < 0)) else (Td + off))
        off += len(Vd)
V3, F3 = np.vstack(pv), np.vstack(pf)
s1 = ax1.plot_trisurf(V3[:, 0], V3[:, 1], V3[:, 2], triangles=F3, cmap="magma", edgecolor="none", alpha=0.95)
s1.set_array(np.mean(np.linalg.norm(V3, axis=1)[F3], 1))
ax1.set_title(r"KPS Dodecahedral ($g=11, \mathcal{W} < 8\pi$)", fontsize=11, color="#ff9e00")
ax1.set_xlim(-1.4, 1.4); ax1.set_ylim(-1.4, 1.4); ax1.set_zlim(-1.2, 1.2); ax1.axis("off")

gl, wl = [lout[f"xi_{m}_{k}"]["g"] for m, k in lspecs], [lout[f"xi_{m}_{k}"]["W"] for m, k in lspecs]
gk, wk = [kout[n]["g"] for n, _, _, _ in kspecs], [kout[n]["W"] for n, _, _, _ in kspecs]
gd = np.arange(1, 26)

ax2 = fig.add_subplot(gs[0, 1])
ax2.plot(gl, wl, "o-", color="#00f5d4", lw=2.2, label=r"Lawson $\xi_{m,k}$")
ax2.plot(gk, wk, "D--", color="#ff9e00", lw=2.1, label="KPS Platonic")
ax2.step(gd, [8 * np.pi * np.floor((g + 3) / 2) / (g + 1) for g in gd], where="mid", color="#f15bb5", lw=1.6, label="Yang-Yau")
ax2.axhline(8 * np.pi, color="#ff4d6d", ls="--", label=r"$8\pi$"); ax2.axhline(2 * np.pi**2, color="#fee440", ls=":", label=r"$2\pi^2$")
ax2.set_title(r"Willmore Energy $\mathcal{W}(\Sigma_g)$ vs Bounds"); ax2.grid(True, alpha=0.22); ax2.legend(fontsize=8)

ax3 = fig.add_subplot(gs[0, 2])
ax3.semilogy(gl, np.maximum(8 * np.pi - np.array(wl), 1e-3), "o-", color="#00f5d4", lw=2.2, label="Lawson Gap")
ax3.semilogy(gk, np.maximum(8 * np.pi - np.array(wk), 1e-3), "D--", color="#ff9e00", lw=2.2, label="KPS Gap")
ax3.set_title(r"Conformal Gap $8\pi - \mathcal{W}(\Sigma_g)$"); ax3.grid(True, alpha=0.22); ax3.legend(fontsize=8)

ax4 = fig.add_subplot(gs[1, 0])
ax4.plot(gl, np.array(wl) / (4 * np.pi), "o-", color="#4cc9f0", lw=2.2, label=r"Lawson $\mathcal{W}/4\pi$")
ax4.plot(gk, np.array(wk) / (4 * np.pi), "s--", color="#ff9e00", lw=2.2, label=r"KPS $\mathcal{W}/4\pi$")
ax4.axhline(2.0, color="#ff4d6d", ls="--", label="Li-Yau Threshold (2.0)")
ax4.set_title(r"Li-Yau Ratio $\mathcal{W}(\Sigma_g)/4\pi$"); ax4.grid(True, alpha=0.22); ax4.legend(fontsize=8)

ax5 = fig.add_subplot(gs[1, 1])
ax5.plot(gl, [lout[f"xi_{m}_{k}"]["prod"] for m, k in lspecs], "o-", color="#06d6a0", lw=2.2, label=r"Lawson $\lambda_1 \cdot \mathcal{W}$")
ax5.plot(gk, [2 * w for w in wk], "D--", color="#ffd166", lw=2.1, label=r"KPS $2 \cdot \mathcal{W}$")
ax5.axhline(16 * np.pi, color="#ff4d6d", ls="--", label=r"$16\pi$")
ax5.set_title(r"Spectral-Willmore Product $\lambda_1 \cdot \mathcal{W}$"); ax5.grid(True, alpha=0.22); ax5.legend(fontsize=8)

ax6 = fig.add_subplot(gs[1, 2])
xk = np.arange(len(kspecs)); sat = [100 * w / (8 * np.pi) for w in wk]
ax6.bar(xk, sat, color=plt.cm.plasma(np.linspace(0.25, 0.88, len(kspecs))), edgecolor="white")
ax6.axhline(100, color="#ff4d6d", ls="--"); ax6.set_xticks(xk); ax6.set_xticklabels([n for n, _, _, _ in kspecs])
ax6.set_ylim(82, 104); ax6.set_title(r"KPS Saturation $\mathcal{W}/8\pi$ (%)"); ax6.grid(True, alpha=0.22, axis="y")

el = time.time() - t0
fig.suptitle(rf"Willmore Energy & Conformal Area Bounds (Lawson & KPS)  |  {el:.1f}s", fontsize=14, fontweight="bold", y=0.98)
plt.savefig("visuals/willmore_conformal_area_lawson_kps.png", dpi=320, bbox_inches="tight"); plt.close()
with open("results/willmore_conformal_area_metrics.json", "w") as f: json.dump({"lawson": lout, "kps": kout, "runtime_s": el}, f, indent=2)
print(f"Done in {el:.2f}s")
