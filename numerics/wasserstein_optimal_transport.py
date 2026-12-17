import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

# 1. Entropic Sinkhorn W_2 Optimal Transport between positive/negative nodal densities
#    rho_+ and rho_- of the first eigenfunction u_1 on S^2 (g=0) and Clifford Torus Sigma_1 (g=1)
def sinkhorn_w2_sq(pts, rho_plus, rho_minus, eps=0.04, iters=120):
    # Geodesic squared distance matrix d_{S^3}(x, y)^2 = arccos(<x, y>)^2
    dots = np.clip(pts @ pts.T, -1.0, 1.0)
    C = np.arccos(dots)**2
    K = np.exp(-C / eps)
    a = rho_plus / np.sum(rho_plus)
    b = rho_minus / np.sum(rho_minus)
    u = np.ones_like(a)
    v = np.ones_like(b)
    for _ in range(iters):
        u = a / (K @ v + 1e-15)
        v = b / (K.T @ u + 1e-15)
    P = u[:, None] * K * v[None, :]
    return float(np.sum(P * C))

# Equatorial S^2 in S^3: u_1 = cos(theta), nodal domains are upper/lower hemispheres
n_s2 = 420
rng = np.random.default_rng(11)
pts_s2 = rng.normal(size=(n_s2, 3))
pts_s2 /= np.linalg.norm(pts_s2, axis=-1, keepdims=True)
pts_s2_4d = np.column_stack([pts_s2, np.zeros(n_s2)])
u1_s2 = pts_s2[:, 2]
w2_s2 = sinkhorn_w2_sq(pts_s2_4d, np.maximum(0.0, u1_s2), np.maximum(0.0, -u1_s2), eps=0.05)

# Clifford Torus Sigma_1 in S^3: u_1 = cos(u)/sqrt(2)
nu, nv = 22, 22
u_g = np.linspace(0, 2*np.pi, nu, endpoint=False)
v_g = np.linspace(0, 2*np.pi, nv, endpoint=False)
U, V = np.meshgrid(u_g, v_g, indexing="ij")
pts_cl = (np.stack([np.cos(U), np.sin(U), np.cos(V), np.sin(V)], -1) / np.sqrt(2.0)).reshape(-1, 4)
u1_cl = pts_cl[:, 0]
w2_cl = sinkhorn_w2_sq(pts_cl, np.maximum(0.0, u1_cl), np.maximum(0.0, -u1_cl), eps=0.05)

print(f"Equatorial S^2 nodal W_2^2(rho_+, rho_-) = {w2_s2:.4f} (antipodal transport scale ~ pi^2/4 = {np.pi**2/4:.4f})")
print(f"Clifford Torus nodal W_2^2(rho_+, rho_-) = {w2_cl:.4f}")

# 2. Bakry-Emery CD(K, N) Log-Sobolev spectral bound 1 / C_LSI(K) = K * N / (N - 1) vs lambda_1
Ks = np.linspace(0.5, 2.5, 60)
lsi_gap_n2 = Ks * 3.0 / 2.0  # CD(K, 3) spectral gap 3K/2
lsi_gap_sphere = Ks          # Sharp Bakry-Emery bound lambda_1 >= K

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.5, 4.4), dpi=180)
ax1.plot(Ks, lsi_gap_sphere, lw=2.3, c="#1f77b4", label="Bakry-Emery Spectral Bound lambda_1 >= K")
ax1.plot(Ks, lsi_gap_n2, "--", lw=2.0, c="#2ca02c", label="CD(K, 3) Lichnerowicz-LSI Bound 3K/2")
ax1.axvline(2.0, c="#d62728", ls=":", lw=1.8, label="Ambient S^3 Ricci / Yau Target (K = 2)")
ax1.axhline(2.0, c="k", ls="-.", lw=1.2, label="Yau Conjecture Bound (lambda_1 = 2)")
ax1.set(xlabel="Bakry-Emery Curvature Parameter K", ylabel="Log-Sobolev Spectral Lower Bound",
        title="Bakry-Emery & Log-Sobolev Spectral Locking")
ax1.legend(fontsize=7.8); ax1.grid(alpha=.3)

labels = ["Equatorial S^2 (g=0)", "Clifford Torus (g=1)"]
w2_vals = [w2_s2, w2_cl]
l1_vals = [2.0, 2.0]
x = np.arange(len(labels)); w = 0.34
ax2.bar(x - w/2, w2_vals, width=w, color="#ff7f0e", label="Nodal Wasserstein Cost W_2^2(rho_+, rho_-)")
ax2.bar(x + w/2, l1_vals, width=w, color="#9467bd", label="First Eigenvalue lambda_1(Sigma) = 2")
ax2.set_xticks(x); ax2.set_xticklabels(labels)
ax2.set(ylabel="Wasserstein Cost / Eigenvalue", title="Optimal Nodal Mass Transport Cost on Minimal Surfaces")
ax2.legend(fontsize=8); ax2.grid(axis="y", alpha=.3)
fig.tight_layout(); fig.savefig("visualizations/wasserstein_optimal_transport.png")
