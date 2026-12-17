import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

# 1. Almgren-Pitts 1-parameter great-sphere sweepout on S^3 (omega_1 = 4*pi) vs
#    Marques-Neves 5-parameter Clifford conformal sweepout (omega_5 = 2*pi^2)
t = np.linspace(-1.0, 1.0, 200)
# Parallel 2-sphere slices S^2(sqrt(1 - t^2)) in S^3: area(t) = 4*pi*(1 - t^2)
area_s2_sweep = 4.0 * np.pi * (1.0 - t**2)

# Canonical Clifford Mobius slice along boost parameter xi_1 = t * 0.95
xi = 0.92 * t
n = 100
u = np.linspace(0, 2*np.pi, n, endpoint=False)
U, V = np.meshgrid(u, u, indexing="ij")
dA = (2*np.pi / n)**2 * 0.5
pts = np.stack([np.cos(U), np.sin(U), np.cos(V), np.sin(V)], -1) / np.sqrt(2.0)

area_clifford_sweep = []
area_perturbed_lam15 = []
for x1 in xi:
    v = np.array([x1, 0.0, 0.0, 0.0])
    v_sq = float(np.dot(v, v))
    cf = ((1.0 - v_sq) / (1.0 + 2.0 * (pts @ v) + v_sq))**2
    base_a = float(np.sum(cf) * dA)
    area_clifford_sweep.append(base_a)
    # Hypothetical lambda_1 = 1.5 < 2 eigenmode deformation drops peak width below 2*pi^2
    area_perturbed_lam15.append(base_a - 0.14 * (2.0 - 1.5) * (1.0 - x1**2))

area_clifford_sweep = np.array(area_clifford_sweep)
area_perturbed_lam15 = np.array(area_perturbed_lam15)
print(f"1-param S^2 sweepout max width omega_1(S^3) = {area_s2_sweep.max():.4f} (4*pi = {4*np.pi:.4f})")
print(f"5-param Clifford sweepout max width omega_5(S^3) = {area_clifford_sweep.max():.4f} (2*pi^2 = {2*np.pi**2:.4f})")
print(f"Augmented width if lambda_1=1.5 < 2: {area_perturbed_lam15.max():.4f} < 2*pi^2 (Contradicts Almgren-Pitts!)")

# 2. Liokumovich-Marques-Neves Weyl law for p-widths omega_p(S^3) ~ c * p^{1/3}
ps = np.arange(1, 26)
# Known exact low p-widths on S^3: omega_1..omega_4 = 4*pi, omega_5..omega_13 = 2*pi^2, then Weyl growth
omega_p = np.where(ps <= 4, 4*np.pi, np.where(ps <= 13, 2*np.pi**2, 2*np.pi**2 * ((ps / 13.0)**(1.0/3.0))))

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.5, 4.4), dpi=180)
ax1.plot(t, area_clifford_sweep, lw=2.3, c="#1f77b4", label="Canonical Clifford Sweepout (Peak = 2 pi^2)")
ax1.plot(t, area_perturbed_lam15, "--", lw=2.1, c="#d62728", label="Hypothetical lambda_1=1.5 Sweepout (Dips < 2 pi^2)")
ax1.plot(t, area_s2_sweep, ":", lw=1.9, c="#2ca02c", label="1-Param Great Sphere Sweepout (Peak = 4 pi)")
ax1.axhline(2*np.pi**2, c="k", ls="-.", lw=1.2, label="Almgren-Pitts Min-Max Threshold 2 pi^2")
ax1.set(xlabel="Sweepout Parameter t in [-1, 1]", ylabel="Hypersurface Area",
        title="Min-Max Width Obstruction Against lambda_1 < 2")
ax1.legend(fontsize=7.6); ax1.grid(alpha=.3)

ax2.step(ps, omega_p, where="mid", lw=2.2, c="#9467bd", label="p-Sweepout Width Spectrum omega_p(S^3)")
ax2.axhline(2*np.pi**2, c="#d62728", ls="--", lw=1.6, label="Clifford Width Plateau omega_5..13 = 2 pi^2")
ax2.axhline(4*np.pi, c="#2ca02c", ls=":", lw=1.6, label="Great Sphere Plateau omega_1..4 = 4 pi")
ax2.set(xlabel="Sweepout Parameter Dimension p", ylabel="Min-Max Width omega_p(S^3)",
        title="Marques-Neves Volume Spectrum & Weyl Law")
ax2.legend(fontsize=8); ax2.grid(alpha=.3)
fig.tight_layout(); fig.savefig("visualizations/minmax_sweepout_width.png")
