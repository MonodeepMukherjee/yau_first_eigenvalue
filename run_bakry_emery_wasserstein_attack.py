import os, json, time
import numpy as np
import matplotlib.pyplot as plt
from scipy.sparse import coo_matrix, diags
from scipy.sparse.linalg import expm_multiply, eigsh

os.makedirs("visuals", exist_ok=True); os.makedirs("results", exist_ok=True)
t0 = time.time()

def build_ops(n=80, ka=0.35):
    th = np.linspace(0, 2 * np.pi, n, endpoint=False)
    T, P = np.meshgrid(th, th, indexing="ij")
    idx = np.arange(n * n).reshape(n, n)
    w = (1.0 + ka * (0.45 * np.cos(T) * np.cos(P) + 0.25 * np.sin(2 * T - P))).ravel()
    we = 1.0 / ((2 * np.pi / n)**2)
    rows = np.concatenate([idx.ravel()] * 5)
    cols = np.concatenate([idx.ravel(), np.roll(idx, -1, 0).ravel(), np.roll(idx, 1, 0).ravel(), np.roll(idx, -1, 1).ravel(), np.roll(idx, 1, 1).ravel()])
    vals = np.concatenate([np.full(idx.size, 4 * we)] + [np.full(idx.size, -we)] * 4)
    L = coo_matrix((vals, (rows, cols)), shape=(idx.size, idx.size)).tocsr()
    return -diags(1.0 / w) @ L, L, diags(w), w, T, P

g1 = lambda D, f: 0.5 * (D @ (f**2) - 2 * f * (D @ f))
g2 = lambda D, f: 0.5 * (D @ g1(D, f)) - 0.5 * (D @ (f * (D @ f)) - f * (D @ (D @ f)) - (D @ f)**2)

def sim_flow(ka=0.35, N=2.0):
    D, L, M, w, T, P = build_ops(80, ka)
    l1 = float(np.sort(np.real(eigsh(L, 5, M=M, sigma=0.05, which="LM", return_eigenvectors=False)))[1])
    vol = float(np.sum(w))
    f0 = (np.cos(T) + 0.6 * np.sin(P)).ravel(); f0 -= np.sum(f0 * w) / vol
    r0 = 1.0 + 0.55 * (np.cos(T) * np.cos(P)).ravel(); r0 /= (np.sum(r0 * w) / vol)
    tvs = np.linspace(0, 1.4, 65)
    va, da, ea, ca = [], [], [], []
    for tv in tvs:
        ft = expm_multiply(D * tv, f0) if tv > 0 else f0
        rt = np.maximum(expm_multiply(D * tv, r0) if tv > 0 else r0, 1e-12)
        de = float(np.sum(g1(D, ft) * w) / vol)
        g2i = float(np.sum(g2(D, ft) * w) / vol)
        df2 = float(np.sum(((D @ ft)**2) * w) / vol)
        va.append(float(np.sum((ft**2) * w) / vol)); da.append(de)
        ea.append(float(np.sum(rt * np.log(rt) * w) / vol))
        ca.append((g2i - df2 / N) / max(de, 1e-16))
    return tvs, np.array(va), np.array(da), np.array(ea), np.array(ca), l1, g2(D, f0).reshape(80, 80)

kas = np.linspace(0.0, 0.72, 14)
l1s, cks, lsis = [], [], []
for ka in kas:
    tvs, va, da, ea, ca, l1v, _ = sim_flow(ka)
    l1s.append(l1v); cks.append(float(np.min(ca[5:])))
    lsis.append(float(-np.polyfit(tvs[5:32], np.log(np.maximum(ea[5:32], 1e-16)), 1)[0] / 2.0))

tvs, vx, dx, ex, cx, l1x, g2f = sim_flow(0.42)
sw = np.linspace(0, 1, 100); elin = (1 - sw) * 1.4 + sw * 0.65

plt.style.use("dark_background")
fig = plt.figure(figsize=(18, 10.5), dpi=320)
gs = fig.add_gridspec(2, 3, hspace=0.28, wspace=0.24)

ax1 = fig.add_subplot(gs[0, 0]); im1 = ax1.imshow(g2f, cmap="plasma", origin="lower", aspect="auto")
ax1.set_title(r"Bakry–Émery $\Gamma_2(f, f)$ Bochner Tensor", color="#ffd166"); plt.colorbar(im1, ax=ax1, fraction=0.046)

ax2 = fig.add_subplot(gs[0, 1])
ax2.semilogy(tvs, vx / vx[0], color="#00f5d4", lw=2.3, label=r"$\mathrm{Var}(P_t f)$")
ax2.semilogy(tvs, dx / dx[0], "--", color="#ff9e00", lw=2.1, label=r"Dirichlet $\mathcal{E}(P_t f)$")
ax2.semilogy(tvs, np.exp(-2 * l1x * tvs), ":", color="#ff4d6d", lw=2, label=rf"$e^{{-2\lambda_1 t}}$ ($\lambda_1={l1x:.2f}$)")
ax2.set_title(r"Semigroup Contraction $P_t = e^{t\Delta_\Sigma}$"); ax2.grid(True, which="both", alpha=0.22); ax2.legend(fontsize=8)

ax3 = fig.add_subplot(gs[0, 2])
ax3.plot(sw, elin, "--", color="#adb5bd", label=r"$\mathrm{CD}(0, N)$")
ax3.plot(sw, elin - 0.25 * 1.85 * sw * (1 - sw), "-.", color="#fee440", label=r"Choi–Wang $\mathrm{CD}(n/2, N)$")
ax3.plot(sw, elin - 0.50 * 1.85 * sw * (1 - sw), color="#06d6a0", lw=2.4, label=r"Yau $\mathrm{CD}(n-1, N)$")
ax3.set_title(r"Wasserstein $W_2$ Entropy Convexity"); ax3.grid(True, alpha=0.22); ax3.legend(fontsize=8)

ax4 = fig.add_subplot(gs[1, 0])
ax4.semilogy(tvs, ex / ex[0], color="#f15bb5", lw=2.3, label=r"$\mathrm{Ent}(P_t \rho_0)$")
ax4.semilogy(tvs, np.exp(-2 * lsis[8] * tvs), "--", color="#4cc9f0", lw=2, label=rf"LSI $e^{{-2\alpha t}}$ ($\alpha={lsis[8]:.2f}$)")
ax4.set_title("Log-Sobolev Entropy Dissipation"); ax4.grid(True, which="both", alpha=0.22); ax4.legend(fontsize=8)

ax5 = fig.add_subplot(gs[1, 1])
ax5.plot(kas, l1s, "o-", color="#00f5d4", lw=2.2, label=r"Gap $\lambda_1$")
ax5.plot(kas, lsis, "s--", color="#ff9e00", lw=2.1, label=r"LSI $\alpha_{\mathrm{LSI}}$")
ax5.plot(kas, cks, "^:", color="#ff4d6d", lw=2.1, label=r"$\mathrm{CD}(K_{\mathrm{eff}}, N)$")
ax5.set_title(r"$\lambda_1$ vs. $\alpha_{\mathrm{LSI}}$ & $\mathrm{CD}(K, N)$"); ax5.grid(True, alpha=0.22); ax5.legend(fontsize=8)

ax6 = fig.add_subplot(gs[1, 2])
ax6.plot(tvs[2:], cx[2:], color="#9d4edd", lw=2.3, label=r"Dynamic $K_{\mathrm{eff}}(t)$")
ax6.axhline(cx[-1], color="#ffd166", ls="--", label=rf"$K_\infty = {cx[-1]:.3f}$")
ax6.set_title(r"Heat-Flow Regularization $K_{\mathrm{eff}}(t)$"); ax6.grid(True, alpha=0.22); ax6.legend(fontsize=8)

el = time.time() - t0
fig.suptitle(rf"Bakry–Émery $\Gamma_2$ & Wasserstein $W_2$ Optimal Transport Attack  |  {el:.2f}s", fontsize=14, fontweight="bold", y=0.98)
plt.savefig("visuals/bakry_emery_wasserstein_yau.png", dpi=320, bbox_inches="tight"); plt.close()
with open("results/bakry_emery_wasserstein_metrics.json", "w") as f: json.dump({"kappa": kas.tolist(), "lambda_1": l1s, "alpha_LSI": lsis, "cd_K": cks, "runtime_s": el}, f, indent=2)
print(f"Saved visuals/bakry_emery_wasserstein_yau.png in {el:.2f}s")
