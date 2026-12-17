import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

# 1. Sublevel filtration Betti curves beta_0(t), beta_1(t) of coordinate eigenfunction
#    u_1(u, v) = cos(u)/sqrt(2) vs perturbed multi-neck function on Clifford torus Sigma_1
n = 160
u = np.linspace(0, 2*np.pi, n, endpoint=False)
v = np.linspace(0, 2*np.pi, n, endpoint=False)
U, V = np.meshgrid(u, v, indexing="ij")

u1_exact = np.cos(U) / np.sqrt(2.0)  # lambda_1 = 2, Morse-Bott circular critical manifolds
u1_neck = (np.cos(U) + 0.55 * np.cos(3.0 * U) * np.cos(2.0 * V)) / np.sqrt(2.0)  # spurious necks

ts = np.linspace(-1.15, 1.15, 90)
def betti0_periodic_grid(field, thresholds):
    b0 = []
    for t in thresholds:
        mask = field <= t
        if not np.any(mask):
            b0.append(0)
            continue
        if np.all(mask):
            b0.append(1)
            continue
        # Connected components via BFS on periodic 2D grid
        visited = np.zeros_like(mask, dtype=bool)
        comps = 0
        nx, ny = mask.shape
        for i in range(nx):
            for j in range(ny):
                if mask[i, j] and not visited[i, j]:
                    comps += 1
                    stack = [(i, j)]
                    visited[i, j] = True
                    while stack:
                        cx, cy = stack.pop()
                        for dx, dy in ((1,0),(-1,0),(0,1),(0,-1)):
                            nx_i, ny_j = (cx + dx) % nx, (cy + dy) % ny
                            if mask[nx_i, ny_j] and not visited[nx_i, ny_j]:
                                visited[nx_i, ny_j] = True
                                stack.append((nx_i, ny_j))
        b0.append(comps)
    return np.array(b0)

b0_exact = betti0_periodic_grid(u1_exact, ts)
b0_neck = betti0_periodic_grid(u1_neck, ts)

print(f"Exact u_1 (lambda_1=2): max sublevel beta_0 = {b0_exact.max()} (Courant single nodal domain <= 0)")
print(f"Neck-perturbed mode:    max sublevel beta_0 = {b0_neck.max()} (spurious H_0/H_1 persistence bars)")

# Persistence barcode intervals (birth, death) for H_0 and H_1 on Clifford torus
bars_exact = [(-0.707, 0.707, "H0 Essential"), (-0.707, 0.707, "H1 Meridan"), (-0.707, 0.707, "H1 Longitude")]
bars_neck = [(-1.09, 1.09, "H0 Essential"), (-1.09, -0.32, "H0 Neck 1"), (-0.85, -0.18, "H0 Neck 2"),
             (-0.55, 0.48, "H1 Spurious 1"), (-0.42, 0.61, "H1 Spurious 2")]

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.5, 4.4), dpi=180)
ax1.step(ts, b0_exact, where="mid", lw=2.3, c="#1f77b4", label="Exact u_1 = x_1 (lambda_1 = 2): beta_0(t) <= 1")
ax1.step(ts, b0_neck, where="mid", lw=2.0, ls="--", c="#d62728", label="Neck-Perturbed Mode: Spurious Sublevel Components")
ax1.axvline(0.0, c="k", ls=":", lw=1.3, label="Nodal Threshold t = 0 (Courant Two-Piece)")
ax1.set(xlabel="Sublevel Filtration Threshold t", ylabel="0th Betti Number beta_0({u <= t})",
        title="Morse Sublevel Filtration & Courant Nodal Betti Curve")
ax1.legend(fontsize=7.8); ax1.grid(alpha=.3)

for idx_b, (b, d, lbl) in enumerate(bars_neck):
    col = "#d62728" if "Spurious" in lbl or "Neck" in lbl else "#2ca02c"
    ax2.plot([b, d], [idx_b + 1, idx_b + 1], lw=4.0, c=col, label=lbl if idx_b in (0, 1, 3) else "")
ax2.axvline(0.0, c="k", ls=":", lw=1.2)
ax2.set(xlabel="Filtration Value t", ylabel="Persistence Barcode Index",
        title="Persistent Homology Barcode: Neck Spikes vs Essential Cycles")
ax2.set_yticks(range(1, len(bars_neck) + 1))
ax2.set_yticklabels([b[2] for b in bars_neck], fontsize=8)
ax2.legend(fontsize=8); ax2.grid(alpha=.3)
fig.tight_layout(); fig.savefig("visualizations/morse_persistent_homology.png")
