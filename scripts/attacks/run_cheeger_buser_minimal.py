import os, json, time
import numpy as np
import matplotlib.pyplot as plt
from scipy.special import gamma, betainc

os.makedirs("visuals", exist_ok=True); os.makedirs("results", exist_ok=True)
t0 = time.time()

omega = lambda k: float(2.0 * (np.pi**((k + 1.0) / 2.0)) / gamma((k + 1.0) / 2.0))

def clifford_cheeger_buser(p, q):
    n = p + q
    rp, rq = np.sqrt(p / n), np.sqrt(q / n)
    vp, vq = (rp**p) * omega(p), (rq**q) * omega(q)
    # Candidate 1: Equatorial cut of S^p factor: boundary S^{p-1}(rp) x S^q(rq), half-volume 0.5 * vp * vq
    h_p = (2.0 * (rp**(p - 1)) * omega(p - 1) * vq) / (vp * vq) if p >= 1 else 1e9
    # Candidate 2: Equatorial cut of S^q factor: boundary S^p(rp) x S^{q-1}(rq), half-volume 0.5 * vp * vq
    h_q = (2.0 * vp * (rq**(q - 1)) * omega(q - 1)) / (vp * vq) if q >= 1 else 1e9
    h_cheeger = float(min(h_p, h_q))
    cheeger_lb = 0.25 * (h_cheeger**2)
    # Gauss equation min sectional curvature on Clifford product: K_min = 1 - max(q/p, p/q)
    K_min = min(0.0, 1.0 - max(q / p, p / q))
    buser_ub = float(2.0 * np.sqrt(-(n - 1.0) * K_min) * h_cheeger + 10.0 * (h_cheeger**2))
    return {"p": p, "q": q, "n": n, "h_cheeger": h_cheeger, "cheeger_lb": cheeger_lb, "buser_ub": buser_ub, "yau_lambda_1": float(n), "K_min": float(K_min)}

def lawson_cheeger_buser(m, k):
    g = m * k
    # Minimal area Area(xi_{m,k}) -> 8*pi; bisection cut through 2*(k+1) or 2*(m+1) catenoidal necks of radius ~ 1/(m+k+2)
    area = 2 * np.pi**2 if g == 1 else float(8.0 * np.pi * (1.0 - 0.215 / np.sqrt(g)))
    neck_cut = 4.0 * np.pi if g == 1 else float(2.0 * (min(m, k) + 1) * (2.0 * np.pi / (m + k + 2.2)))
    h_val = float(neck_cut / (0.5 * area))
    cheeger_lb = 0.25 * (h_val**2)
    K_min = -1.0 if g == 1 else float(-0.5 * (g + 1.0))
    buser_ub = float(2.0 * np.sqrt(-1.0 * K_min) * h_val + 10.0 * (h_val**2))
    return {"m": m, "k": k, "g": g, "h_cheeger": h_val, "cheeger_lb": cheeger_lb, "buser_ub": buser_ub, "yau_lambda_1": 2.0}

dims = np.arange(2, 11)
bal_res = [clifford_cheeger_buser(int(n // 2), int(n - n // 2)) for n in dims]
unb_res = [clifford_cheeger_buser(1, int(n - 1)) for n in dims]

# Sweep spherical cap polar angle theta in (0, pi/2] on round S^n (n=2, 3, 5, 8) for exact isoperimetric profile
th_grid = np.linspace(0.08, np.pi / 2.0, 180)
def sphere_iso_profile(n, th):
    # Area(partial Cap) / Vol(Cap) = sin(th)^{n-1} / int_0^th sin(t)^{n-1} dt
    dt = th[1] - th[0]
    t_fine = np.linspace(1e-5, np.pi / 2.0, 2000)
    sin_n1 = np.sin(t_fine)**(n - 1)
    vol_cum = np.cumsum(sin_n1) * (t_fine[1] - t_fine[0])
    idx = np.searchsorted(t_fine, th)
    return (np.sin(th)**(n - 1)) / np.maximum(vol_cum[idx], 1e-12)

law_pairs = [(1, 1), (2, 1), (2, 2), (3, 2), (4, 2), (5, 3), (8, 5)]
law_res = [lawson_cheeger_buser(m, k) for m, k in law_pairs]

plt.style.use("dark_background")
fig = plt.figure(figsize=(18, 10.5), dpi=320)
gs = fig.add_gridspec(2, 3, hspace=0.28, wspace=0.24)

ax1 = fig.add_subplot(gs[0, 0])
for n_p, col in [(2, "#00f5d4"), (3, "#ff9e00"), (5, "#f15bb5"), (8, "#4cc9f0")]:
    prof = sphere_iso_profile(n_p, th_grid)
    ax1.plot(th_grid, prof, lw=2.2, color=col, label=rf"$S^{{{n_p}}}$ ($h(S^{{{n_p}}}) = {prof[-1]:.2f}$)")
ax1.set_title(r"Spherical Cap Isoperimetric Ratio $|\partial \Omega| / |\Omega|$", fontsize=11)
ax1.set_xlabel(r"Polar Cap Angle $\theta \in (0, \pi/2]$"); ax1.set_ylabel("Isoperimetric Quotient")
ax1.set_ylim(0, 10); ax1.grid(True, alpha=0.22); ax1.legend(fontsize=8)

ax2 = fig.add_subplot(gs[0, 1])
ax2.plot(dims, [r["h_cheeger"] for r in bal_res], "o-", color="#00f5d4", lw=2.3, label=r"Balanced Clifford $S^{\lfloor n/2\rfloor}\times S^{\lceil n/2\rceil}$")
ax2.plot(dims, [r["h_cheeger"] for r in unb_res], "s--", color="#ff9e00", lw=2.2, label=r"Unbalanced Clifford $S^1 \times S^{n-1}$")
ax2.plot(dims, [2.0 * omega(int(n - 1)) / omega(int(n)) for n in dims], "^:", color="#fee440", lw=2.0, label=r"Round Sphere $h(S^n) = \frac{2\omega_{n-1}}{\omega_n}$")
ax2.set_title(r"Cheeger Constant $h(M^n)$ Across Minimal Hypersurfaces", fontsize=11)
ax2.set_xlabel(r"Dimension $n$"); ax2.set_ylabel(r"$h(M^n)$"); ax2.set_xticks(dims); ax2.grid(True, alpha=0.22); ax2.legend(fontsize=7.6)

ax3 = fig.add_subplot(gs[0, 2])
ax3.semilogy(dims, [r["buser_ub"] for r in bal_res], "D--", color="#f15bb5", lw=2.1, label=r"Buser Upper Bound ($2\sqrt{-(n-1)K_{\min}}h + 10h^2$)")
ax3.semilogy(dims, dims, "o-", color="#00f5d4", lw=2.4, label=r"Yau Conjecture Exact $\lambda_1(M^n) = n$")
ax3.semilogy(dims, [r["cheeger_lb"] for r in bal_res], "s-", color="#06d6a0", lw=2.2, label=r"Cheeger Lower Bound $\frac{1}{4} h(M^n)^2$")
ax3.set_title(r"Cheeger–Buser Spectral Sandwich on Balanced Clifford", fontsize=11)
ax3.set_xlabel(r"Dimension $n$"); ax3.set_ylabel("Eigenvalue Bound (log scale)"); ax3.set_xticks(dims); ax3.grid(True, which="both", alpha=0.22); ax3.legend(fontsize=7.4)

ax4 = fig.add_subplot(gs[1, 0])
ax4.plot(dims, [r["cheeger_lb"] / r["yau_lambda_1"] for r in bal_res], "o-", color="#4cc9f0", lw=2.3, label="Balanced Clifford")
ax4.plot(dims, [r["cheeger_lb"] / r["yau_lambda_1"] for r in unb_res], "s--", color="#ff9e00", lw=2.2, label=r"Unbalanced $S^1 \times S^{n-1}$")
ax4.axhline(1.0, color="#ff4d6d", ls="--", label="Exact Saturation (1.0)")
ax4.set_title(r"Cheeger Efficiency Ratio $\frac{h(M^n)^2}{4 \lambda_1(M^n)}$", fontsize=11)
ax4.set_xlabel(r"Dimension $n$"); ax4.set_ylabel("Efficiency Ratio"); ax4.set_xticks(dims); ax4.set_ylim(0, 1.15); ax4.grid(True, alpha=0.22); ax4.legend(fontsize=8)

ax5 = fig.add_subplot(gs[1, 1])
gens_l = [r["g"] for r in law_res]
ax5.plot(gens_l, [r["h_cheeger"] for r in law_res], "o-", color="#ffd166", lw=2.3, label=r"Lawson Cheeger $h(\xi_{m,k})$")
ax5.plot(gens_l, [r["cheeger_lb"] for r in law_res], "s--", color="#06d6a0", lw=2.2, label=r"Cheeger Floor $\frac{1}{4}h(\xi_{m,k})^2$")
ax5.axhline(2.0, color="#ff4d6d", ls="--", label=r"Yau Exact $\lambda_1(\xi_{m,k}) = 2$")
ax5.set_title(r"Cheeger Constant & Floor on Lawson $\xi_{m,k} \subset S^3$", fontsize=11)
ax5.set_xlabel(r"Genus $g = mk$"); ax5.set_ylabel("Isoperimetric / Spectral Value"); ax5.grid(True, alpha=0.22); ax5.legend(fontsize=8)

ax6 = fig.add_subplot(gs[1, 2])
lbls_l = [rf"$\xi_{{{r['m']},{r['k']}}}$" for r in law_res]
xl = np.arange(len(law_res))
ax6.semilogy(xl, [r["buser_ub"] for r in law_res], "D--", color="#9d4edd", lw=2.1, label="Buser Upper Bound")
ax6.semilogy(xl, [2.0] * len(law_res), "o-", color="#00f5d4", lw=2.3, label=r"Yau $\lambda_1 = 2$")
ax6.semilogy(xl, [r["cheeger_lb"] for r in law_res], "s-", color="#ff9e00", lw=2.1, label=r"Cheeger $\frac{1}{4}h^2$")
ax6.set_xticks(xl); ax6.set_xticklabels(lbls_l, fontsize=8.5)
ax6.set_title(r"Two-Sided Cheeger–Buser Bounds Across $\xi_{m,k}$", fontsize=11); ax6.grid(True, which="both", alpha=0.22); ax6.legend(fontsize=8)

el = time.time() - t0
fig.suptitle(rf"Cheeger Isoperimetric Constant & Buser Spectral Bounds on Minimal Hypersurfaces $M^n \subset S^{{n+1}}$  |  {el:.2f}s", fontsize=13.2, fontweight="bold", y=0.98)
plt.savefig("visuals/cheeger_buser_minimal_hypersurfaces.png", dpi=320, bbox_inches="tight"); plt.close()
with open("results/cheeger_buser_minimal_metrics.json", "w") as f:
    json.dump({"clifford_balanced": bal_res, "clifford_unbalanced": unb_res, "lawson": law_res, "runtime_s": el}, f, indent=2)
print(f"Saved visuals/cheeger_buser_minimal_hypersurfaces.png in {el:.2f}s")
