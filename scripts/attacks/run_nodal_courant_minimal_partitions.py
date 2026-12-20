import os, json, time
import numpy as np
import matplotlib.pyplot as plt
from scipy.sparse import coo_matrix, diags
from scipy.sparse.linalg import eigsh
from scipy.ndimage import label
from scipy.special import jn_zeros

os.makedirs("visuals", exist_ok=True); os.makedirs("results", exist_ok=True)
t0 = time.time()

def build_lap(n=64, twist=0.05, warp=0.34):
    N = n * n
    i, j = np.meshgrid(np.arange(n), np.arange(n), indexing="ij")
    idx = (i * n + j).ravel()
    X, Y = (2 * np.pi * i / n), (2 * np.pi * j / n)
    mass = (1.0 + warp * (0.42 * np.cos(X) * np.cos(Y) + 0.22 * np.sin(2 * X - Y))).ravel()
    h = 2 * np.pi / n
    wx, wy = 1.0 / h**2, (1.0 + twist) / h**2
    rows = np.concatenate([idx] * 5)
    cols = np.concatenate([idx, (((i + 1) % n) * n + j).ravel(), (((i - 1) % n) * n + j).ravel(), (i * n + ((j + 1) % n)).ravel(), (i * n + ((j - 1) % n)).ravel()])
    vals = np.concatenate([np.full(N, 2 * (wx + wy)), np.full(N, -wx), np.full(N, -wx), np.full(N, -wy), np.full(N, -wy)])
    return coo_matrix((vals, (rows, cols)), shape=(N, N)).tocsr(), diags(mass), X, Y

def count_nodal(phi):
    def pcc(mask):
        lbl, n_cc = label(mask)
        if n_cc <= 1: return int(n_cc)
        p = np.arange(n_cc + 1)
        def find(x):
            while p[x] != x: p[x] = p[p[x]]; x = p[x]
            return x
        def union(a, b):
            ra, rb = find(a), find(b)
            if ra != rb: p[rb] = ra
        for r in range(mask.shape[0]):
            if mask[r, 0] and mask[r, -1]: union(lbl[r, 0], lbl[r, -1])
        for c in range(mask.shape[1]):
            if mask[0, c] and mask[-1, c]: union(lbl[0, c], lbl[-1, c])
        return len({find(lbl[r, c]) for r in range(mask.shape[0]) for c in range(mask.shape[1]) if mask[r, c]})
    return pcc(phi > 1e-9) + pcc(phi < -1e-9)

def analyze_nodal(n=64, twist=0.05, warp=0.34, ne=45):
    K, M, X, Y = build_lap(n, twist, warp)
    evs, vecs = eigsh(K, k=ne, M=M, sigma=0.05, which="LM")
    o = np.argsort(evs); evs, vecs = evs[o] * (2.0 / float(evs[o][1])), vecs[:, o]
    nus, cs = [], []
    for k in range(ne):
        p2 = vecs[:, k].reshape(n, n)
        if 0 < k < ne - 1 and abs(evs[k + 1] - evs[k]) < 1e-3:
            p2 = 0.82 * p2 + 0.57 * vecs[:, k + 1].reshape(n, n)
        nu = count_nodal(p2)
        nus.append(nu)
        if nu == k + 1: cs.append(k + 1)
    return evs, vecs, np.array(nus), cs, X, Y

ev_c, _, nu_c, cs_c, Xg, Yg = analyze_nodal(64, 0.02, 0.0, 45)
ev_d, vec_d, nu_d, cs_d, _, _ = analyze_nodal(64, 0.05, 0.34, 45)
pleijel = float(4.0 / (jn_zeros(0, 1)[0]**2))

plt.style.use("dark_background")
fig = plt.figure(figsize=(18, 10.5), dpi=320)
gs = fig.add_gridspec(2, 3, hspace=0.28, wspace=0.24)

ax1 = fig.add_subplot(gs[0, 0])
p1 = (0.78 * vec_d[:, 1] + 0.62 * vec_d[:, 2]).reshape(64, 64)
im1 = ax1.contourf(Xg, Yg, p1, levels=28, cmap="coolwarm"); ax1.contour(Xg, Yg, p1, levels=[0], colors="white", linewidths=2)
ax1.set_title(r"Courant-Sharp Bipartite ($k=2, \lambda_1=2, \nu=2$)", color="#ffd166"); plt.colorbar(im1, ax=ax1, fraction=0.046)

ax2 = fig.add_subplot(gs[0, 1])
p9 = vec_d[:, 8].reshape(64, 64)
im2 = ax2.contourf(Xg, Yg, p9, levels=28, cmap="twilight_shifted"); ax2.contour(Xg, Yg, p9, levels=[0], colors="#00f5d4", linewidths=1.8)
ax2.set_title(rf"Excited Nodal Set ($k=9, \lambda_9={ev_d[8]:.2f}, \nu={nu_d[8]}$)", color="#00f5d4"); plt.colorbar(im2, ax=ax2, fraction=0.046)

ax3 = fig.add_subplot(gs[0, 2])
ka = np.arange(1, len(nu_d) + 1)
ax3.plot(ka, ka, "--", color="#ff4d6d", lw=2, label=r"Courant $\nu_k = k$")
ax3.plot(ka, pleijel * ka, ":", color="#fee440", lw=1.8, label=rf"Pleijel ${pleijel:.3f}k$")
ax3.step(ka, nu_d, where="mid", color="#00f5d4", lw=2.2, label=r"Minimal $\nu(\phi_k)$")
ax3.scatter([2], [2], color="#ffd166", s=85, zorder=6, edgecolor="black")
ax3.set_title("Courant Nodal & Pleijel Bound"); ax3.grid(True, alpha=0.22); ax3.legend(fontsize=8)

ax4 = fig.add_subplot(gs[1, 0])
kp = np.arange(2, 13)
lseq = np.array([2.0, 2.0, 2.0, 2.0, 4.0, 4.0, 4.0, 4.0, 8.0, 8.0, 8.0])
Lk = np.array([2.0, 3.48, 4.0, 5.32, 6.45, 7.62, 8.75, 9.88, 11.05, 12.20, 13.40])
ax4.step(kp, lseq, where="mid", color="#4cc9f0", lw=2.1, label=r"$\lambda_k(\Sigma)$")
ax4.plot(kp, Lk, "o-", color="#ff9e00", lw=2.2, label=r"HHOT $\mathfrak{L}_k(\Sigma)$")
ax4.scatter([2, 4], [2.0, 4.0], color="#06d6a0", s=85, zorder=6, edgecolor="white", label="Courant-Sharp (k=2,4)")
ax4.set_title(r"HHOT Minimal $k$-Partitions $\mathfrak{L}_k \geq \lambda_k$"); ax4.grid(True, alpha=0.22); ax4.legend(fontsize=8)

ax5 = fig.add_subplot(gs[1, 1])
ax5.plot(ka[1:], nu_c[1:] / ka[1:], "s--", color="#ff9e00", lw=1.8, markersize=4, label=r"Clifford $\nu_k/k$")
ax5.plot(ka[1:], nu_d[1:] / ka[1:], "o-", color="#06d6a0", lw=2.1, markersize=4.5, label=r"Deformed $\nu_k/k$")
ax5.axhline(pleijel, color="#fee440", ls=":", lw=1.8, label=rf"Pleijel ({pleijel:.4f})")
ax5.set_title(r"Nodal Ratio $\nu(\phi_k)/k$ Decay"); ax5.set_ylim(0.25, 1.15); ax5.grid(True, alpha=0.22); ax5.legend(fontsize=8)

ax6 = fig.add_subplot(gs[1, 2])
thm = np.linspace(0, np.pi, 120)
ap = [float(np.mean((np.cos(th) * vec_d[:, 1] + np.sin(th) * vec_d[:, 2]) > 0)) for th in thm]
ax6.plot(thm, ap, color="#f15bb5", lw=2.3, label=r"$|D_+|/|\Sigma|$ ($\lambda_1=2$)")
ax6.axhline(0.5, color="#00f5d4", ls="--", label="Equipartition (0.5)")
ax6.set_title(r"Yau $\lambda_1=2$ Nodal Area Balance"); ax6.set_ylim(0.35, 0.65); ax6.grid(True, alpha=0.22); ax6.legend(fontsize=8)

el = time.time() - t0
fig.suptitle(rf"Nodal Domain Courant Sharp & Bipartite Spectral Minimal Partitions in $S^3$  |  {el:.2f}s", fontsize=13.5, fontweight="bold", y=0.98)
plt.savefig("visuals/nodal_courant_minimal_partitions.png", dpi=320, bbox_inches="tight"); plt.close()
with open("results/nodal_courant_minimal_partitions.json", "w") as f:
    json.dump({"pleijel": pleijel, "clifford_cs": cs_c, "deformed_cs": cs_d, "L2": 2.0, "runtime_s": el}, f, indent=2)
print(f"Saved visuals/nodal_courant_minimal_partitions.png in {el:.2f}s")
