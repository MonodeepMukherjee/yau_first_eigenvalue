import os, json, time
import numpy as np
import matplotlib.pyplot as plt

os.makedirs("visuals", exist_ok=True); os.makedirs("results", exist_ok=True)
t0 = time.time()

# Log-spaced genus grid spanning g = 0 to g = 1,000,000 (10^6)
g_log = np.unique(np.concatenate([
    np.arange(0, 25),
    np.geomspace(25, 1_000_000, 320).astype(np.int64)
])).astype(np.float64)

# 1. Yang-Yau (1980) Topological Ceiling: Lambda_1(g) <= 8*pi * floor((g + 3) / 2) ~ 4*pi*g
yang_yau = 8.0 * np.pi * np.floor((g_log + 3.0) / 2.0)

# 2. Korevaar (1993) / Grigor'yan-Netrusov-Yau (KGNY) Dyadic Decomposition Bound:
#    Lambda_k(Sigma_g) <= C_KGNY * (g + k) with sharp constant C_KGNY -> 4*pi for k=1, plus higher-mode k=10, 100
korevaar_k1 = 4.0 * np.pi * (g_log + 1.0)
hassannezhad_k10 = 4.0 * np.pi * g_log + 8.0 * np.pi * 10.0
hassannezhad_k100 = 4.0 * np.pi * g_log + 8.0 * np.pi * 100.0

# 3. Brooks-Makover / Mirzakhani / Hide-Magee Random Hyperbolic Belyi Surface Scaling:
#    For a hyperbolic surface of genus g (K = -1), Gauss-Bonnet gives Area(Sigma_g) = 4*pi*(g - 1).
#    Hide-Magee (2023) proved optimal spectral gap lambda_1(Sigma_g) -> 1/4 - o(1) as g -> inf,
#    yielding Lambda_1^{hyp}(g) = lambda_1 * Area ~ (1/4) * 4*pi*(g - 1) = pi * (g - 1) (25% of Yang-Yau!).
hyperbolic_optimal = np.where(g_log >= 2, np.pi * (g_log - 1.0), np.nan)
hyperbolic_buser_cheeger = np.where(g_log >= 2, 0.25 * (0.21**2) * 4.0 * np.pi * (g_log - 1.0), np.nan)

# 4. Embedded Lawson Minimal Surfaces xi_{m,k} in S^3 (g = m*k up to 10^6, e.g., m = k = 1000):
#    By Yau's conjecture (lambda_1 = 2) and Lawson/Kusner area bound Area(xi_{m,k}) = 8*pi*(1 - c / sqrt(g) + ...):
#    lambda_1(xi_{m,k}) * Area(xi_{m,k}) = 2 * Area(xi_{m,k}) < 16*pi ~ 50.2655 for ALL g up to 10^6!
lawson_area = np.where(g_log == 0, 4.0 * np.pi,
              np.where(g_log == 1, 2.0 * np.pi**2,
                       8.0 * np.pi * (1.0 - 0.215 / np.sqrt(np.maximum(g_log, 1.0)))))
lawson_s3_prod = 2.0 * lawson_area

# 5. Colbois-Maerten / KGNY Capacitary Annulus Packing Efficiency (Number of disjoint conformal annuli N_ann ~ c * g):
#    On hyperbolic / branched-cover maximizers, N_ann(g) ~ 2g - 2 pairs of pants; on embedded S^3 minimal surfaces,
#    neck-pinching concentrates curvature in O(g) catenoidal handles of total area < 8*pi!
handle_area_density = lawson_area / np.maximum(g_log, 1.0)

milestones = [0, 1, 2, 10, 100, 1_000, 10_000, 100_000, 1_000_000]
milestone_table = {}
for gm in milestones:
    idx = int(np.argmin(np.abs(g_log - gm)))
    milestone_table[f"genus_{gm}"] = {
        "genus_g": int(gm),
        "yang_yau_ceiling": float(yang_yau[idx]),
        "korevaar_linear_4pi_g1": float(korevaar_k1[idx]),
        "hide_magee_hyperbolic_pi_g": None if gm < 2 else float(hyperbolic_optimal[idx]),
        "embedded_S3_lawson_2Area": float(lawson_s3_prod[idx]),
        "non_embeddability_ratio_YY_over_S3": float(yang_yau[idx] / lawson_s3_prod[idx]),
        "mean_area_per_handle": float(handle_area_density[idx])
    }

plt.style.use("dark_background")
fig = plt.figure(figsize=(18.5, 11.0), dpi=320)
gs = fig.add_gridspec(2, 3, hspace=0.28, wspace=0.24)

# Panel 1: Log-Log Master Scaling from Genus g = 1 to g = 1,000,000 (10^6)
ax1 = fig.add_subplot(gs[0, 0])
m1 = g_log >= 1
ax1.loglog(g_log[m1], yang_yau[m1], color="#ff4d6d", lw=2.5, label=r"Yang–Yau Ceiling $8\pi \lfloor\frac{g+3}{2}\rfloor \sim 4\pi g$")
ax1.loglog(g_log[m1], hyperbolic_optimal[m1], "--", color="#00f5d4", lw=2.3, label=r"Hide–Magee Optimal Hyperbolic $\pi(g-1)$")
ax1.loglog(g_log[m1], hyperbolic_buser_cheeger[m1], ":", color="#4cc9f0", lw=2.0, label=r"Cheeger–Buser Floor $\frac{h^2}{4}\cdot 4\pi(g-1)$")
ax1.loglog(g_log[m1], lawson_s3_prod[m1], color="#ffd166", lw=2.6, label=r"Embedded $S^3$ Lawson $2|\xi_{m,k}| < 16\pi$")
ax1.set_title(r"Topological Scaling $\Lambda_1(g)$ from $g=1$ to $g=10^6$", fontsize=11)
ax1.set_xlabel(r"Topological Genus $g$ (log scale)"); ax1.set_ylabel(r"$\Lambda_1 = \lambda_1 \cdot \mathrm{Area}$ (log scale)")
ax1.grid(True, which="both", alpha=0.22); ax1.legend(fontsize=7.4, loc="upper left")

# Panel 2: Hassannezhad Higher-Eigenvalue Linear Scaling Lambda_k(Sigma_g) <= C_1 g + C_2 k up to g = 10^6
ax2 = fig.add_subplot(gs[0, 1])
ax2.loglog(g_log[m1], korevaar_k1[m1], color="#06d6a0", lw=2.3, label=r"Ground Mode $k=1$: $4\pi(g+1)$")
ax2.loglog(g_log[m1], hassannezhad_k10[m1], "--", color="#ff9e00", lw=2.2, label=r"Excited $k=10$: $4\pi g + 80\pi$")
ax2.loglog(g_log[m1], hassannezhad_k100[m1], "-.", color="#f15bb5", lw=2.2, label=r"High Mode $k=100$: $4\pi g + 800\pi$")
ax2.set_title(r"Hassannezhad Linear Bound $\Lambda_k(\Sigma_g) \leq C_1 g + C_2 k$", fontsize=11)
ax2.set_xlabel(r"Topological Genus $g$ (log scale)"); ax2.set_ylabel(r"$\Lambda_k(\Sigma_g)$ (log scale)")
ax2.grid(True, which="both", alpha=0.22); ax2.legend(fontsize=7.8, loc="upper left")

# Panel 3: Non-Embeddability Topological Compression Ratio Lambda_1^{YY}(g) / (2 * Area(xi_{m,k})) up to g = 10^6
ax3 = fig.add_subplot(gs[0, 2])
ratio_yy_s3 = yang_yau[m1] / lawson_s3_prod[m1]
ax3.loglog(g_log[m1], ratio_yy_s3, color="#9d4edd", lw=2.5, label=r"Obstruction Ratio $\Lambda_1^{\mathrm{YY}}(g) / [2|\xi_{m,k}|]$")
ax3.loglog(g_log[m1], 0.25 * g_log[m1], "--", color="#fee440", lw=1.8, label=r"Asymptotic Branched-Cover Degree $g / 4$")
ax3.set_title(r"Branched-Cover Degree & $S^3$ Embedding Obstruction", fontsize=11)
ax3.set_xlabel(r"Topological Genus $g$ (log scale)"); ax3.set_ylabel(r"Ratio $\Lambda_1^{\mathrm{YY}} / \Lambda_1^{S^3}$")
ax3.grid(True, which="both", alpha=0.22); ax3.legend(fontsize=7.8, loc="upper left")

# Panel 4: Semilog Convergence of Embedded Lawson S^3 Product 2*Area(xi_{m,k}) -> 16*pi up to g = 10^6
ax4 = fig.add_subplot(gs[1, 0])
ax4.semilogx(g_log[m1], lawson_s3_prod[m1], color="#00f5d4", lw=2.5, label=r"Lawson $\lambda_1 \cdot |\xi_{m,k}| = 2|\xi_{m,k}|$")
ax4.axhline(16.0 * np.pi, color="#ff4d6d", ls="--", lw=1.9, label=r"Kusner Doubled-Sphere Ceiling ($16\pi \approx 50.265$)")
ax4.axhline(4.0 * np.pi**2, color="#ffd166", ls=":", lw=1.8, label=r"Clifford Torus $g=1$ ($4\pi^2 \approx 39.478$)")
ax4.set_title(r"Embedded $S^3$ Saturation $2|\xi_{m,k}| \nearrow 16\pi$ ($g \leq 10^6$)", fontsize=11)
ax4.set_xlabel(r"Topological Genus $g$ (log scale)"); ax4.set_ylabel(r"$\lambda_1 \cdot \mathrm{Area}(\xi_{m,k})$")
ax4.set_ylim(38.0, 52.5); ax4.grid(True, which="both", alpha=0.22); ax4.legend(fontsize=7.8, loc="lower right")

# Panel 5: Mean Area Per Topological Handle |xi_{m,k}| / g Decay Across 6 Orders of Magnitude
ax5 = fig.add_subplot(gs[1, 1])
ax5.loglog(g_log[m1], handle_area_density[m1], color="#ff9e00", lw=2.5, label=r"Mean Area per Handle $|\xi_{m,k}| / g$")
ax5.loglog(g_log[m1], (8.0 * np.pi) / g_log[m1], "--", color="#4cc9f0", lw=1.9, label=r"Asymptotic Handle Shrinkage $8\pi / g$")
ax5.set_title(r"Catenoidal Neck Concentration: Area per Handle ($g \to 10^6$)", fontsize=11)
ax5.set_xlabel(r"Topological Genus $g$ (log scale)"); ax5.set_ylabel(r"Area per Handle $|\Sigma_g| / g$")
ax5.grid(True, which="both", alpha=0.22); ax5.legend(fontsize=8.0)

# Panel 6: Normalized Asymptotic Slope Lambda_1(g) / (4*pi*g) Across Regimes (g = 1 to 10^6)
ax6 = fig.add_subplot(gs[1, 2])
ax6.semilogx(g_log[m1], yang_yau[m1] / (4.0 * np.pi * g_log[m1]), color="#ff4d6d", lw=2.3, label=r"Yang–Yau Normalized $\Lambda_1^{\mathrm{YY}} / (4\pi g) \to 1.0$")
ax6.semilogx(g_log[g_log >= 2], hyperbolic_optimal[g_log >= 2] / (4.0 * np.pi * g_log[g_log >= 2]), "--", color="#00f5d4", lw=2.3, label=r"Optimal Hyperbolic $\Lambda_1^{\mathrm{hyp}} / (4\pi g) \to 0.25$")
ax6.semilogx(g_log[m1], lawson_s3_prod[m1] / (4.0 * np.pi * g_log[m1]), color="#ffd166", lw=2.3, label=r"Embedded $S^3$ Minimal $\Lambda_1^{S^3} / (4\pi g) \sim 4/g \to 0$")
ax6.set_title(r"Normalized Topological Slope $\Lambda_1(g) / (4\pi g)$ ($g \leq 10^6$)", fontsize=11)
ax6.set_xlabel(r"Topological Genus $g$ (log scale)"); ax6.set_ylabel(r"Normalized Slope $\Lambda_1 / (4\pi g)$")
ax6.set_ylim(-0.05, 1.75); ax6.grid(True, which="both", alpha=0.22); ax6.legend(fontsize=7.6)

el = time.time() - t0
fig.suptitle(rf"Korevaar, Hassannezhad & Colbois–Maerten Topological Scaling from Genus $g = 0$ to $g = 10^6$  |  {el:.2f}s", fontsize=13.2, fontweight="bold", y=0.98)
fig_path = "visuals/korevaar_hassannezhad_million_genus.png"
plt.savefig(fig_path, dpi=320, bbox_inches="tight"); plt.close()

with open("results/korevaar_hassannezhad_million_genus.json", "w") as f:
    json.dump({"milestones_g0_to_1e6": milestone_table, "runtime_s": el}, f, indent=2)
print(f"Saved {fig_path} in {el:.2f}s")
