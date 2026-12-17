import os, json, time
import numpy as np
import matplotlib.pyplot as plt

os.makedirs("visuals", exist_ok=True); os.makedirs("results", exist_ok=True)
t0 = time.time()

ns = np.array([1, 2, 3, 4, 5, 6, 8])
ver = {f"V_{n}": {"n": int(n), "K": 4.0 / n, "A2": 4.0 * (1 - 1 / n), "area": float(np.pi * n), "l1": 8.0 / n} for n in ns}
rpn = {f"RP_{n}": {"n": int(n), "Ric": float(n - 1), "l1": float(2 * (n + 1))} for n in ns}
tor = {f"T_{n}": {"n": int(n), "A2": float(2 * n), "l1": float(4 * n)} for n in ns}

al = np.linspace(0.35, np.pi - 0.35, 220)
area_al = (4 * np.pi**2 / (3 * np.sqrt(3))) / np.sin(al)
lam_al = (4 * np.pi**2) * (np.minimum(1.0, 2 - 2 * np.cos(al)) / (area_al * np.sin(al)))

plt.style.use("dark_background")
fig = plt.figure(figsize=(18, 10.5), dpi=320)
gs = fig.add_gridspec(2, 3, hspace=0.28, wspace=0.24)

ax1 = fig.add_subplot(gs[0, 0], projection="3d")
U, V = np.meshgrid(np.linspace(0, 2 * np.pi, 85), np.linspace(0, 2 * np.pi, 85), indexing="ij")
c = 1 / np.sqrt(3)
x1, y1, x2, y2, x3, y3 = c * np.cos(U), c * np.sin(U), c * np.cos(V), c * np.sin(V), c * np.cos(U + V), -c * np.sin(U + V)
dn = 1.35 - 0.55 * y3
ph = np.sin(3 * U) * np.cos(3 * V)
ax1.plot_surface((x1 + 0.45 * x3) / dn, (y1 + 0.45 * x2) / dn, (y2 + 0.45 * y3) / dn,
                 facecolors=plt.cm.twilight_shifted((ph - ph.min()) / (ph.max() - ph.min())), lw=0, alpha=0.95)
ax1.set_title(r"Clifford Lagrangian $T^2 \subset \mathbb{CP}^2$ ($\lambda_1=8$)", fontsize=11, color="#ffd166")
ax1.set_xlim(-1, 1); ax1.set_ylim(-1, 1); ax1.set_zlim(-0.9, 0.9); ax1.axis("off")

ax2 = fig.add_subplot(gs[0, 1])
ax2.plot(ns, 8.0 / ns, "o-", color="#00f5d4", lw=2.2, label=r"Veronese $V_n$ ($8/n$)")
ax2.plot(ns, 2 * (ns + 1), "s--", color="#ff9e00", lw=2.1, label=r"Geodesic $\mathbb{RP}^n$ ($2n+2$)")
ax2.plot(ns, 4 * ns, "^:", color="#f15bb5", lw=2.1, label=r"Clifford $T^n$ ($4n$)")
ax2.set_title(r"First Eigenvalue $\lambda_1$ in $\mathbb{CP}^n$ ($H_{\mathrm{FS}}=4$)"); ax2.grid(True, alpha=0.22); ax2.legend(fontsize=8)

ax3 = fig.add_subplot(gs[0, 2])
ax3.plot(al, lam_al, color="#06d6a0", lw=2.3, label=r"$\lambda_1(T^2_\alpha)$")
ax3.axvline(np.pi / 3, color="#ffd166", ls=":", label=r"Clifford ($\alpha=\pi/3$)")
ax3.axhline(8.0, color="#ff4d6d", ls="--", label=r"Max $\lambda_1 = 8$")
ax3.set_title(r"Lagrangian Torus Spectrum in $\mathbb{CP}^2$"); ax3.set_ylim(2, 9.5); ax3.grid(True, alpha=0.22); ax3.legend(fontsize=8)

ax4 = fig.add_subplot(gs[1, 0])
ax4.plot(ns, 4.0 / ns, "o-", color="#4cc9f0", lw=2.2, label=r"Einstein $\rho = 4/n$")
ax4.plot(ns, 4.0 * (1 - 1 / ns), "s--", color="#ff4d6d", lw=2.1, label=r"$|A|^2 = 4(1 - 1/n)$")
ax4.set_title(r"Veronese $V_n$: Kähler–Einstein vs $|A|^2$"); ax4.grid(True, alpha=0.22); ax4.legend(fontsize=8)

ax5 = fig.add_subplot(gs[1, 1])
ax5.plot(ns, np.full_like(ns, 8 * np.pi, dtype=float), "o-", color="#00f5d4", lw=2.3, label=r"Veronese $\lambda_1 \cdot \mathrm{Area} = 8\pi$")
ax5.plot(ns, np.full_like(ns, 32 * np.pi**2 / (3 * np.sqrt(3)), dtype=float), "D--", color="#ff9e00", lw=2.1, label=r"Clifford $T^2 \subset \mathbb{CP}^2$ ($\approx 60.79$)")
ax5.set_title(r"Hersch–Yang–Yau Product $\lambda_1 \cdot \mathrm{Area}$"); ax5.set_ylim(15, 70); ax5.grid(True, alpha=0.22); ax5.legend(fontsize=8)

ax6 = fig.add_subplot(gs[1, 2])
bars = ax6.bar([0, 1, 2], [4.0, 6.0, 8.0], color=["#00f5d4", "#ff9e00", "#f15bb5"], edgecolor="white", width=0.5)
for b, lv in zip(bars, [4.0, 6.0, 8.0]): ax6.text(b.get_x() + b.get_width() / 2, lv + 0.18, f"{lv:.1f}", ha="center")
ax6.axhline(4.0, color="#ff4d6d", ls="--", label=r"Urbano Floor ($\lambda_1 \geq 4$)")
ax6.set_xticks([0, 1, 2]); ax6.set_xticklabels([r"Veronese $V_2$", r"Geodesic $\mathbb{RP}^2$", r"Clifford $T^2$"])
ax6.set_ylim(0, 9.8); ax6.set_title(r"Canonical Minimal Surfaces in $\mathbb{CP}^2$"); ax6.grid(True, alpha=0.22, axis="y"); ax6.legend(fontsize=8)

el = time.time() - t0
fig.suptitle(rf"Kähler–Einstein & Minimal Submanifolds in $\mathbb{{CP}}^n$ ($H_{{\mathrm{{FS}}}}=4$)  |  {el:.2f}s", fontsize=14, fontweight="bold", y=0.98)
plt.savefig("visuals/cpn_kahler_einstein_minimal_spectrum.png", dpi=320, bbox_inches="tight"); plt.close()
with open("results/cpn_kahler_einstein_metrics.json", "w") as f: json.dump({"veronese": ver, "RPn": rpn, "tori": tor, "runtime_s": el}, f, indent=2)
print(f"Done in {el:.2f}s")
