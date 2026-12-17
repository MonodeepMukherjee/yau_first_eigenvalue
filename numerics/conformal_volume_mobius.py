import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

def mobius_transform_s3(pts, xi):
    xi_sq = float(np.dot(xi, xi))
    x_plus_xi = pts + xi
    norm_sq = np.sum(x_plus_xi**2, axis=-1, keepdims=True)
    denom = 1.0 + 2.0 * (pts @ xi)[..., None] + xi_sq
    return ((1.0 - xi_sq) * x_plus_xi + norm_sq * xi) / denom

def conformal_area_on_clifford(xi_mag, n=120):
    u = np.linspace(0, 2*np.pi, n, endpoint=False)
    U, V = np.meshgrid(u, u, indexing="ij")
    dA = (2*np.pi / n)**2 * 0.5
    pts = np.stack([np.cos(U), np.sin(U), np.cos(V), np.sin(V)], axis=-1) / np.sqrt(2.0)
    xi = np.array([xi_mag, 0.0, 0.0, 0.0])
    xi_sq = xi_mag**2
    conf_factor = ((1.0 - xi_sq) / (1.0 + 2.0 * (pts @ xi) + xi_sq))**2
    mobius_area = float(np.sum(conf_factor) * dA)
    phi_pts = mobius_transform_s3(pts, xi)
    com_norm = float(np.linalg.norm(np.sum(phi_pts * dA, axis=(0, 1)) / (2.0 * np.pi**2)))
    return mobius_area, com_norm

xis = np.linspace(0.0, 0.75, 35)
areas, coms = zip(*[conformal_area_on_clifford(x) for x in xis])
areas, coms = np.array(areas), np.array(coms)
vc_clifford = float(np.max(areas))
print(f"Clifford torus conformal volume V_c(2, Sigma_1) = {vc_clifford:.4f} (exact 2*pi^2 = {2*np.pi**2:.4f})")
print(f"Li-Yau spectral ratio 2 * V_c / Area = {2.0 * vc_clifford / (2*np.pi**2):.6f}")

genera = np.array([0, 1, 2, 3, 4])
min_areas = np.array([4*np.pi, 2*np.pi**2, 21.89, 23.02, 23.85])

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.5, 4.4), dpi=180)
ax1.plot(xis, areas, "o-", ms=3.5, lw=2.1, c="#1f77b4", label="Mobius Area Area(Phi_xi(Sigma_1))")
ax1.axhline(2*np.pi**2, c="#d62728", ls="--", lw=1.8, label="Conformal Volume Supremum V_c = 2 pi^2")
ax1.plot(xis, coms * 15.0, "--", lw=1.6, c="#ff7f0e", label="15x Center-of-Mass Drift ||int Phi_xi dA||")
ax1.set(xlabel="Mobius Boost Parameter |xi| in B^4", ylabel="Conformal Area / Scaled CoM",
        title="Mobius Balancing Maximizes Area at Center of Mass")
ax1.legend(fontsize=7.8); ax1.grid(alpha=.3)

ax2.bar([f"g={g}" for g in genera], min_areas, color=["#7f7f7f", "#2ca02c", "#1f77b4", "#1f77b4", "#1f77b4"])
ax2.axhline(2*np.pi**2, c="#d62728", ls="--", lw=1.8, label="Marques-Neves Willmore Bound 2 pi^2 (g >= 1)")
ax2.axhline(4*np.pi, c="k", ls=":", lw=1.5, label="Almgren Round S^2 Area 4 pi (g = 0)")
ax2.set(xlabel="Lawson Minimal Surface Genus g", ylabel="Conformal Volume V_c(2, Sigma_g)",
        title="Conformal Volume Ladder & Li-Yau Saturation (lambda_1 = 2)")
ax2.legend(fontsize=7.8); ax2.grid(axis="y", alpha=.3)
fig.tight_layout(); fig.savefig("visualizations/conformal_volume_mobius.png")
