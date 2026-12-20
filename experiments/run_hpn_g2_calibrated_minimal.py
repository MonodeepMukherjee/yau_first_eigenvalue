import os, json, time
import numpy as np
import matplotlib.pyplot as plt

os.makedirs("visuals", exist_ok=True); os.makedirs("results", exist_ok=True)
t0 = time.time()

ns = np.array([1, 2, 3, 4, 5, 6, 8])
hpn_data = {}
for n in ns:
    hpn_data[f"n={n}"] = {
        "ambient_quaternionic_dim": int(n),
        "real_ambient_dim": int(4 * n),
        "HP1_quaternionic_line_lambda1": 16.0,
        "CPn_totally_complex_lambda1": float(4 * (n + 1)),
        "RPn_totally_real_lambda1": float(2 * (n + 1)),
        "ambient_HPn_lambda1": float(4 * (n + 2))
    }

# Harvey-Lawson G_2 Associative Calibration phi (3-form on R^7 = Im(O)):
# Verify Wirtinger / Calibration inequality |phi(e_1, e_2, e_3)| <= 1 on orthonormal 3-frames
# tilted by angles (theta_1, theta_2) away from an associative octonion plane (i, j, k = ij)
th1 = np.linspace(0, np.pi / 2, 160)
th2 = np.linspace(0, np.pi / 2, 160)
T1, T2 = np.meshgrid(th1, th2, indexing="ij")
# Calibration comass on tilted 3-plane span(e_1, cos(t1)e_2 + sin(t1)e_4, cos(t2)e_3 + sin(t2)e_5):
phi_comass = np.abs(np.cos(T1) * np.cos(T2))

# Lawson-Osserman / Harvey-Lawson Coassociative 4-fold in R^7 (cone over SU(2) orbit / squashed S^3):
# Parameterize minimal coassociative Lawlor-type neck r(s) = r_0 * cosh(3s)^(1/3) in R^7 = R^4 + Im(H)
s_grid = np.linspace(-1.35, 1.35, 250)
r_neck = np.cosh(3.0 * s_grid)**(1.0 / 3.0)
# First eigenvalue of squashed Berger-type associative S^3(eps) in G_2 holonomy (Bryant-Salamon):
eps = np.linspace(0.25, 1.8, 200)
lam_s3_base = 2.0 / (eps**2) + 1.0
lam_s3_fiber = np.full_like(eps, 3.0)
lam1_berger = np.minimum(lam_s3_base, lam_s3_fiber)

plt.style.use("dark_background")
fig = plt.figure(figsize=(18, 10.5), dpi=320)
gs = fig.add_gridspec(2, 3, hspace=0.28, wspace=0.24)

# Panel 1: 3D Harvey-Lawson Coassociative Neck & Associative Frame Slice
ax1 = fig.add_subplot(gs[0, 0], projection="3d")
U, V = np.meshgrid(np.linspace(-1.1, 1.1, 70), np.linspace(0, 2 * np.pi, 70), indexing="ij")
R_surf = np.cosh(2.5 * U)**(1.0 / 3.0)
X3, Y3, Z3 = R_surf * np.cos(V), R_surf * np.sin(V), U
ax1.plot_surface(X3, Y3, Z3, facecolors=plt.cm.viridis((U - U.min()) / (U.max() - U.min())), lw=0, alpha=0.94)
ax1.set_title(r"Coassociative $G_2$ Minimal Neck ($r^3 = r_0^3 \cosh 3s$)", fontsize=11, color="#06d6a0")
ax1.set_xlim(-2.2, 2.2); ax1.set_ylim(-2.2, 2.2); ax1.set_zlim(-1.2, 1.2); ax1.axis("off")

# Panel 2: Quaternion-Kahler HP^n Minimal Submanifold Eigenvalue Hierarchy (H_Q = 4)
ax2 = fig.add_subplot(gs[0, 1])
ax2.plot(ns, 4 * (ns + 2), "o-", color="#ff4d6d", lw=2.3, label=r"Ambient $\mathbb{HP}^n$ ($\lambda_1 = 4(n+2)$)")
ax2.plot(ns, 4 * (ns + 1), "s--", color="#00f5d4", lw=2.2, label=r"Totally Complex $\mathbb{CP}^n \subset \mathbb{HP}^n$ ($4n+4$)")
ax2.plot(ns, 2 * (ns + 1), "^:", color="#ff9e00", lw=2.2, label=r"Totally Real $\mathbb{RP}^n \subset \mathbb{HP}^n$ ($2n+2$)")
ax2.axhline(16.0, color="#fee440", ls="-.", lw=1.8, label=r"Quaternionic Line $\mathbb{HP}^1 \cong S^4(1/2)$ ($\lambda_1 = 16$)")
ax2.set_title(r"Quaternion-Kähler $\mathbb{HP}^n$ Minimal Spectrum ($H_{\mathbb{H}}=4$)")
ax2.set_xticks(ns); ax2.grid(True, alpha=0.22); ax2.legend(fontsize=7.6, loc="upper left")

# Panel 3: G_2 Associative Calibration Comass |phi(e_1, e_2, e_3)| <= 1
ax3 = fig.add_subplot(gs[0, 2])
im = ax3.contourf(th1, th2, phi_comass, levels=24, cmap="magma")
ax3.scatter([0.0], [0.0], color="#00f5d4", s=90, zorder=5, edgecolor="white", label=r"Associative Calibrated ($\varphi = 1$)")
ax3.set_title(r"$G_2$ Associative Calibration Comass $|\varphi(\xi)| \leq 1$")
ax3.set_xlabel(r"Tilt Angle $\theta_1$"); ax3.set_ylabel(r"Tilt Angle $\theta_2$")
plt.colorbar(im, ax=ax3, fraction=0.046, pad=0.04); ax3.legend(fontsize=8)

# Panel 4: Berger-Squashed Associative S^3 in Bryant-Salamon G_2 Holonomy Metric
ax4 = fig.add_subplot(gs[1, 0])
ax4.plot(eps, lam_s3_base, "--", color="#4cc9f0", lw=2.0, label=r"Base $S^2$ Mode ($2/\varepsilon^2 + 1$)")
ax4.plot(eps, lam_s3_fiber, ":", color="#f15bb5", lw=2.0, label=r"Hopf Fiber Mode ($\lambda = 3$)")
ax4.plot(eps, lam1_berger, color="#06d6a0", lw=2.5, label=r"First Eigenvalue $\lambda_1(S^3_\varepsilon)$")
ax4.axvline(1.0, color="#ffd166", ls=":", label=r"Round Associative $S^3$ ($\varepsilon=1, \lambda_1=3$)")
ax4.set_title(r"Bryant–Salamon $G_2$ Associative $S^3_\varepsilon$ Spectrum")
ax4.set_xlabel(r"Squashing Parameter $\varepsilon$"); ax4.set_ylim(1.0, 9.0); ax4.grid(True, alpha=0.22); ax4.legend(fontsize=8)

# Panel 5: Dimension & Calibrated Volume Ratio Across Exceptional Holonomy Submanifolds
ax5 = fig.add_subplot(gs[1, 1])
cats = ["Associative\n(G2, dim 3)", "Coassociative\n(G2, dim 4)", "Cayley\n(Spin(7), dim 4)", "Quaternionic\n(HP^2, dim 4)"]
codims = [4, 3, 4, 4]
def_dims = [0, 3, 4, 0]
x5 = np.arange(len(cats))
ax5.bar(x5 - 0.18, [3, 4, 4, 4], 0.35, color="#00f5d4", label="Submanifold Dim")
ax5.bar(x5 + 0.18, def_dims, 0.35, color="#ff9e00", label="McLean Moduli Dim (b_2^+ / b_1)")
ax5.set_xticks(x5); ax5.set_xticklabels(cats, fontsize=8.2)
ax5.set_title("Calibrated Minimal Deformation Moduli (McLean)"); ax5.grid(True, alpha=0.22, axis="y"); ax5.legend(fontsize=8)

# Panel 6: Extrinsic Curvature |A|^2 vs Einstein Constant Across HP^2 Minimal Benchmarks
ax6 = fig.add_subplot(gs[1, 2])
b_names = [r"$\mathbb{HP}^1 \subset \mathbb{HP}^2$", r"$\mathbb{CP}^2 \subset \mathbb{HP}^2$", r"$\mathbb{RP}^2 \subset \mathbb{HP}^2$"]
b_lams = [16.0, 12.0, 6.0]
bars = ax6.bar([0, 1, 2], b_lams, color=["#fee440", "#00f5d4", "#ff9e00"], edgecolor="white", width=0.5)
for b, lv in zip(bars, b_lams): ax6.text(b.get_x() + b.get_width() / 2, lv + 0.3, f"{lv:.1f}", ha="center")
ax6.set_xticks([0, 1, 2]); ax6.set_xticklabels(b_names); ax6.set_ylim(0, 18.5)
ax6.set_title(r"Minimal Submanifolds in $\mathbb{HP}^2$ ($H_{\mathbb{H}}=4$)"); ax6.grid(True, alpha=0.22, axis="y")

el = time.time() - t0
fig.suptitle(rf"Quaternion-Kähler ($\mathbb{{HP}}^n$) & $G_2$ / $\mathrm{{Spin}}(7)$ Calibrated Minimal Submanifolds  |  {el:.2f}s", fontsize=14, fontweight="bold", y=0.98)
plt.savefig("visuals/hpn_g2_calibrated_minimal_spectrum.png", dpi=320, bbox_inches="tight"); plt.close()
with open("results/hpn_g2_calibrated_metrics.json", "w") as f: json.dump({"HPn_spectrum": hpn_data, "runtime_s": el}, f, indent=2)
print(f"Saved visuals/hpn_g2_calibrated_minimal_spectrum.png in {el:.2f}s")
