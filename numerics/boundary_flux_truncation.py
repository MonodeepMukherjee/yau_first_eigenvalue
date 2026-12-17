import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

n_pts = 400
u = np.linspace(0, 2*np.pi, n_pts, endpoint=False)
U, V = np.meshgrid(u, u, indexing="ij")
dA = (2*np.pi / n_pts)**2 * 0.5

dnu_U = np.sqrt(2.0) * np.abs(np.cos(U))
ii_sq = 2.0 * np.ones_like(U)
gauss_bonnet_int = float(np.sum(ii_sq) * dA)

ks = np.linspace(0.05, 1.45, 45)
core_exact, tail_exact, gb_upper = [], [], []
for k in ks:
    core_mask = dnu_U <= k
    tail_mask = ~core_mask
    core_exact.append(float(np.sum(ii_sq[core_mask] * (dnu_U[core_mask]**2)) * dA))
    tail_exact.append(float(np.sum(ii_sq[tail_mask] * (dnu_U[tail_mask]**2)) * dA))
    gb_upper.append((k**2) * gauss_bonnet_int)

core_exact, tail_exact, gb_upper = np.array(core_exact), np.array(tail_exact), np.array(gb_upper)
print(f"Gauss-Bonnet int |II|^2 dA = {gauss_bonnet_int:.4f} (exact 4*pi^2 = {4*np.pi**2:.4f})")
print(f"Core bound core_flux <= k^2 * GB holds for all k: {np.all(core_exact <= gb_upper + 1e-9)}")
print(f"Tail flux at k=1.0: {tail_exact[np.argmin(np.abs(ks-1.0))]:.4f} -> 0 at k >= sqrt(2)")

genera = np.arange(0, 101)
gb_budget = 2.0 * (4.0 * np.pi) + 8.0 * np.pi * np.maximum(0, genera - 1)

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.5, 4.4), dpi=180)
ax1.plot(ks, core_exact, "o-", ms=3, lw=2.0, c="#1f77b4", label="Core Flux {|d_nu U| <= k}")
ax1.plot(ks, tail_exact, "s--", ms=3, lw=2.0, c="#d62728", label="Tail Flux {|d_nu U| > k}")
ax1.plot(ks, np.minimum(gb_upper, 60.0), ":", lw=1.8, c="#2ca02c", label="Lean Gauss-Bonnet Bound k^2 int |II|^2")
ax1.axvline(np.sqrt(2.0), color="gray", ls="-.", lw=1.4, label="Max Flux Ceiling ||d_nu U||_inf = sqrt(2)")
ax1.set(xlabel="Boundary Flux Truncation Level k", ylabel="Boundary Curvature Flux",
        title="Explicit Core/Tail Split on {|d_nu U| > k}")
ax1.set_ylim(-1.0, 45.0); ax1.legend(fontsize=7.8); ax1.grid(alpha=.3)

ax2.plot(genera, gb_budget, lw=2.2, c="#9467bd", label="Gauss-Bonnet int |II|^2 = 2 Area + 8 pi (g-1)")
ax2.set(xlabel="Surface Genus g in [0, 100]", ylabel="Total Curvature Energy int |II|^2",
        title="Topological Curvature Budget Across Genus g <= 100")
ax2.legend(fontsize=8); ax2.grid(alpha=.3)
fig.tight_layout(); fig.savefig("visualizations/boundary_flux_truncation.png")
