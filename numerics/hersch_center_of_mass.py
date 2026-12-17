import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

def mobius_s3(pts, xi):
    xi_sq = float(np.dot(xi, xi))
    x_plus = pts + xi
    n_sq = np.sum(x_plus**2, axis=-1, keepdims=True)
    denom = 1.0 + 2.0 * (pts @ xi)[..., None] + xi_sq
    return ((1.0 - xi_sq) * x_plus + n_sq * xi) / denom

def hersch_fixed_point_iteration(pts, weights, steps=35, alpha=0.55):
    # Hersch-Montiel-Ros Brouwer contraction G(xi) = xi - alpha * F(xi) on B^4
    w = weights / np.sum(weights)
    xi = np.zeros(4)
    com_hist, xi_hist, conf_area_hist = [], [], []
    for _ in range(steps):
        phi = mobius_s3(pts, xi)
        F_xi = np.sum(phi * w[:, None], axis=0)
        xi_sq = float(np.dot(xi, xi))
        cf = ((1.0 - xi_sq) / (1.0 + 2.0 * (pts @ xi) + xi_sq))**2
        com_hist.append(float(np.linalg.norm(F_xi)))
        xi_hist.append(float(np.linalg.norm(xi)))
        conf_area_hist.append(float(np.sum(cf * weights)))
        xi = xi - alpha * F_xi
        nrm = np.linalg.norm(xi)
        if nrm >= 0.98:
            xi *= 0.98 / nrm
    return xi, np.array(com_hist), np.array(xi_hist), np.array(conf_area_hist)

n = 110
u = np.linspace(0, 2*np.pi, n, endpoint=False)
U, V = np.meshgrid(u, u, indexing="ij")
dA = (2*np.pi / n)**2 * 0.5
base_pts = (np.stack([np.cos(U), np.sin(U), np.cos(V), np.sin(V)], -1) / np.sqrt(2.0)).reshape(-1, 4)
xi_true = np.array([0.42, -0.25, 0.18, -0.12])
skewed_pts = mobius_s3(base_pts, xi_true)
xi_sq = float(np.dot(xi_true, xi_true))
w_skew = dA * ((1.0 - xi_sq) / (1.0 + 2.0 * (base_pts @ xi_true) + xi_sq))**2

xi_star, com_h, xi_h, area_h = hersch_fixed_point_iteration(skewed_pts, w_skew)
print(f"Initial skewed CoM norm: {com_h[0]:.4f} -> Final balanced CoM norm: {com_h[-1]:.4e}")
print(f"Recovered Mobius boost ||xi*|| = {np.linalg.norm(xi_star):.4f} (true ||xi|| = {np.linalg.norm(xi_true):.4f})")
print(f"Restored Clifford area: {area_h[-1]:.4f} (exact 2*pi^2 = {2*np.pi**2:.4f})")

rs = np.linspace(0.05, 0.96, 30)
inward_dots = []
for r in rs:
    v = np.array([r, 0.0, 0.0, 0.0])
    F_v = np.sum(mobius_s3(skewed_pts, v) * (w_skew / np.sum(w_skew))[:, None], axis=0)
    inward_dots.append(float(np.dot(F_v, v)))

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.5, 4.4), dpi=180)
ax1.semilogy(np.arange(len(com_h)), com_h, "o-", ms=3.5, lw=2.1, c="#1f77b4", label="Center-of-Mass Residual ||F(xi_k)||")
ax1.set(xlabel="Hersch Fixed-Point Iteration k", ylabel="||F(xi_k)|| (log scale)",
        title="Hersch-Montiel-Ros Mobius Balancing Convergence")
ax1.legend(fontsize=8.5); ax1.grid(alpha=.3)

ax2.plot(rs, inward_dots, "s-", ms=3.5, lw=2.1, c="#2ca02c", label="Radial Inner Product <F(r e1), r e1>")
ax2.axhline(0.0, c="#d62728", ls="--", lw=1.6, label="Brouwer Boundary Threshold (<F(xi), xi> > 0)")
ax2.set(xlabel="Boundary Approach Radius r = |xi| in (0, 1)", ylabel="<F(xi), xi>",
        title="Brouwer Inward-Pointing Condition Near dB^4")
ax2.legend(fontsize=8); ax2.grid(alpha=.3)
fig.tight_layout(); fig.savefig("visualizations/hersch_center_of_mass.png")
