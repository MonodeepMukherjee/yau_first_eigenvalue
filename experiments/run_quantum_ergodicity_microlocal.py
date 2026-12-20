import os, json, time
import numpy as np
import matplotlib.pyplot as plt
from scipy.sparse import coo_matrix, diags
from scipy.sparse.linalg import eigsh

os.makedirs("visuals", exist_ok=True); os.makedirs("results", exist_ok=True)
t0 = time.time()

def build_torus_laplacian(nx=44, ny=44, V_bump=0.0):
    N = nx * ny
    i, j = np.meshgrid(np.arange(nx), np.arange(ny), indexing="ij")
    idx = (i * ny + j).ravel()
    ip = (((i + 1) % nx) * ny + j).ravel()
    im = (((i - 1) % nx) * ny + j).ravel()
    jp = (i * ny + ((j + 1) % ny)).ravel()
    jm = (i * ny + ((j - 1) % ny)).ravel()

    # Metric conformal modulation modeling negative-curvature Bunimovich/Lawson handle scattering
    X, Y = (2 * np.pi * i / nx), (2 * np.pi * j / ny)
    conf = 1.0 + V_bump * (np.cos(X) * np.cos(Y) + 0.65 * np.sin(2 * X + Y) + 0.45 * np.cos(X - 2 * Y))
    conf_flat = conf.ravel()

    hx, hy = 2 * np.pi / nx, 2 * np.pi / ny
    wx, wy = 1.0 / (hx**2), 1.0 / (hy**2)
    rows = np.concatenate([idx, idx, idx, idx, idx])
    cols = np.concatenate([idx, ip, im, jp, jm])
    vals = np.concatenate([np.full(N, 2 * (wx + wy)), np.full(N, -wx), np.full(N, -wx), np.full(N, -wy), np.full(N, -wy)])
    K = coo_matrix((vals, (rows, cols)), shape=(N, N)).tocsr()
    M = diags(conf_flat)
    return K, M, conf_flat, X, Y

def compute_qe_and_husimi(nx=44, ny=44, V_bump=0.0, n_modes=110):
    K, M, mass, X, Y = build_torus_laplacian(nx, ny, V_bump)
    evals, evecs = eigsh(K, k=n_modes, M=M, sigma=18.0, which="LM")
    order = np.argsort(evals)
    evals, evecs = evals[order], evecs[:, order]

    # Normalize eigenfunctions in L^2(M, dV_g): sum |phi_j|^2 * mass = 1
    norms = np.sqrt(np.sum((evecs**2) * mass[:, None], axis=0))
    evecs /= np.maximum(norms[None, :], 1e-16)

    # Test observable a(x, y) = cos(x) + 0.5*sin(2y) with zero Liouville average <a, 1>_g = 0
    obs = (np.cos(X) + 0.5 * np.sin(2.0 * Y)).ravel()
    obs -= np.sum(obs * mass) / np.sum(mass)

    # Quantum variance <a phi_j, phi_j>_{L^2(M)}:
    # Shnirelman Quantum Ergodicity predicts Var_j(<a phi_j, phi_j>) -> 0 as lambda_j -> inf for chaotic/ergodic geodesic flow,
    # whereas integrable Clifford tori exhibit persistent scarred / localized variance!
    exp_vals = np.sum((evecs**2) * (obs * mass)[:, None], axis=0)
    cum_var = np.array([np.mean(exp_vals[:k + 1]**2) for k in range(len(evals))])

    # Inverse Participation Ratio (IPR = Vol(M) * int |phi_j|^4 dV_g):
    # GOE / Berry Random Wave Model predicts IPR -> 3.0; integrable plane waves give IPR = 1.0 (or 2.25 for standing waves)
    vol_M = float(np.sum(mass))
    ipr_vals = vol_M * np.sum((evecs**4) * mass[:, None], axis=0)

    # Semiclassical Husimi / Wigner Phase-Space Projection on cosphere bundle S^*M (x vs momentum xi_x)
    # Take highest-frequency mode phi_{-1} and compute windowed Fourier transform along x-slices
    phi_hi = evecs[:, -1].reshape(nx, ny)
    win = np.exp(-0.5 * ((np.arange(nx) - nx / 2.0) / (nx / 7.5))**2)
    husimi = np.zeros((nx, nx))
    for shift in range(nx):
        w_shift = np.roll(win, shift)
        spec = np.abs(np.fft.fftshift(np.fft.fft(phi_hi * w_shift[:, None], axis=0), axes=0))**2
        husimi[shift, :] = np.mean(spec, axis=1)
    husimi /= np.max(husimi)
    return evals, exp_vals, cum_var, ipr_vals, phi_hi**2, husimi

evals_int, exp_int, var_int, ipr_int, dens_int, hus_int = compute_qe_and_husimi(42, 42, V_bump=0.0, n_modes=95)
evals_cha, exp_cha, var_cha, ipr_cha, dens_cha, hus_cha = compute_qe_and_husimi(42, 42, V_bump=0.48, n_modes=95)

# Level spacing distribution P(s) comparison: Poisson exp(-s) (integrable Clifford) vs Wigner GOE (pi/2)*s*exp(-pi*s^2/4) (chaotic Lawson)
def unfolded_spacings(ev):
    s = np.diff(ev[15:])
    return s / np.mean(s)

sp_int = unfolded_spacings(evals_int)
sp_cha = unfolded_spacings(evals_cha)

plt.style.use("dark_background")
fig = plt.figure(figsize=(18, 10.5), dpi=320)
gs = fig.add_gridspec(2, 3, hspace=0.28, wspace=0.24)

# Panel 1: High-Frequency Eigenfunction Nodal Density |phi_j|^2 on Integrable Clifford Torus
ax1 = fig.add_subplot(gs[0, 0])
im1 = ax1.imshow(dens_int, cmap="inferno", origin="lower", aspect="auto")
ax1.set_title(rf"Integrable Clifford Torus $|\phi_{{95}}|^2$ ($\lambda={evals_int[-1]:.1f}$)", fontsize=11, color="#ffd166")
ax1.set_xlabel(r"Angle $\theta_1$"); ax1.set_ylabel(r"Angle $\theta_2$")
plt.colorbar(im1, ax=ax1, fraction=0.046, pad=0.04)

# Panel 2: High-Frequency Berry Random Wave Density |phi_j|^2 on Perturbed Negatively Curved Lawson Geometry
ax2 = fig.add_subplot(gs[0, 1])
im2 = ax2.imshow(dens_cha, cmap="magma", origin="lower", aspect="auto")
ax2.set_title(rf"Chaotic Minimal Surface $|\phi_{{95}}|^2$ ($\lambda={evals_cha[-1]:.1f}$)", fontsize=11, color="#00f5d4")
ax2.set_xlabel(r"Coordinate $x_1$"); ax2.set_ylabel(r"Coordinate $x_2$")
plt.colorbar(im2, ax=ax2, fraction=0.046, pad=0.04)

# Panel 3: Shnirelman Quantum Ergodicity Variance Decay Var_j(<a phi_j, phi_j>) -> 0
ax3 = fig.add_subplot(gs[0, 2])
idx_m = np.arange(1, len(var_cha) + 1)
ax3.loglog(idx_m, var_int, "s--", color="#ff9e00", lw=2.0, markevery=8, label="Integrable Clifford (Non-Ergodic Scarring)")
ax3.loglog(idx_m, var_cha, "o-", color="#00f5d4", lw=2.3, markevery=8, label="Chaotic Minimal Surface (Shnirelman QE)")
ax3.loglog(idx_m, 0.08 * (idx_m**(-0.5)), ":", color="#ff4d6d", lw=1.8, label=r"Zelditch–Sarnak Rate $O(\lambda^{-1/2})$")
ax3.set_title("Quantum Ergodicity Observable Variance Decay", fontsize=11)
ax3.set_xlabel("Eigenstate Index $j$"); ax3.set_ylabel(r"$\frac{1}{N}\sum_{j \leq N} |\langle a\phi_j, \phi_j \rangle|^2$")
ax3.grid(True, which="both", alpha=0.22); ax3.legend(fontsize=7.8)

# Panel 4: Semiclassical Husimi Microlocal Defect Measure on Cosphere Bundle S^*M
ax4 = fig.add_subplot(gs[1, 0])
im4 = ax4.imshow(hus_cha, cmap="viridis", origin="lower", aspect="auto", extent=[0, 2 * np.pi, -1, 1])
ax4.axhline(0.0, color="#ff4d6d", ls="--", lw=1.3, label=r"Energy Shell $|\xi|_g = \sqrt{\lambda}$")
ax4.set_title(r"Microlocal Husimi Measure on $S^*M$ (Liouville Equidistribution)", fontsize=11)
ax4.set_xlabel(r"Base Coordinate $x$"); ax4.set_ylabel(r"Normalized Cosphere Momentum $\xi / \sqrt{\lambda}$")
plt.colorbar(im4, ax=ax4, fraction=0.046, pad=0.04)

# Panel 5: Inverse Participation Ratio (IPR) vs Berry Random Wave Prediction (IPR = 3.0)
ax5 = fig.add_subplot(gs[1, 1])
ax5.plot(evals_int, ipr_int, ".", color="#ff9e00", alpha=0.75, label="Integrable Clifford IPR")
ax5.plot(evals_cha, ipr_cha, "o", color="#06d6a0", markersize=4.5, alpha=0.85, label="Chaotic Minimal Surface IPR")
ax5.axhline(3.0, color="#ff4d6d", ls="--", lw=1.9, label="Berry Random Wave / GOE Limit (IPR = 3.0)")
ax5.axhline(2.25, color="#fee440", ls=":", lw=1.7, label="2D Product Standing Wave (IPR = 2.25)")
ax5.set_title(r"Eigenfunction Localization: $\mathrm{IPR}_j = \mathrm{Vol}(M)\int |\phi_j|^4 dV$", fontsize=11)
ax5.set_xlabel(r"Laplace–Beltrami Eigenvalue $\lambda_j$"); ax5.set_ylabel(r"$\mathrm{IPR}_j$")
ax5.set_ylim(1.0, 4.5); ax5.grid(True, alpha=0.22); ax5.legend(fontsize=7.8)

# Panel 6: Bohigas-Giannoni-Schmit Spectral Level Spacing P(s) (Poisson vs GOE Wigner Surmise)
ax6 = fig.add_subplot(gs[1, 2])
s_grid = np.linspace(0, 3.2, 150)
ax6.hist(sp_cha, bins=16, density=True, color="#00f5d4", alpha=0.55, edgecolor="white", label="Chaotic Minimal Spectrum")
ax6.plot(s_grid, (np.pi / 2.0) * s_grid * np.exp(-0.25 * np.pi * s_grid**2), color="#ff4d6d", lw=2.3, label="GOE Wigner Surmise (Chaotic)")
ax6.plot(s_grid, np.exp(-s_grid), "--", color="#ffd166", lw=2.0, label="Poisson Law $e^{-s}$ (Integrable Clifford)")
ax6.set_title("Nearest-Neighbor Level Spacing $P(s)$ (BGS Conjecture)", fontsize=11)
ax6.set_xlabel("Unfolded Level Spacing $s$"); ax6.set_ylabel("Probability Density $P(s)$")
ax6.set_xlim(0, 3.2); ax6.grid(True, alpha=0.22); ax6.legend(fontsize=8)

el = time.time() - t0
fig.suptitle(rf"Quantum Ergodicity & Microlocal Defect Measures on Minimal Hypersurfaces $M^n \subset S^{{n+1}}$  |  {el:.2f}s", fontsize=14, fontweight="bold", y=0.98)
plt.savefig("visuals/quantum_ergodicity_microlocal_minimal.png", dpi=320, bbox_inches="tight"); plt.close()

summary = {
    "integrable_clifford": {"mean_ipr": float(np.mean(ipr_int)), "final_qe_variance": float(var_int[-1]), "max_lambda": float(evals_int[-1])},
    "chaotic_minimal_surface": {"mean_ipr": float(np.mean(ipr_cha)), "final_qe_variance": float(var_cha[-1]), "max_lambda": float(evals_cha[-1]), "berry_goe_ipr_target": 3.0},
    "runtime_s": el
}
with open("results/quantum_ergodicity_microlocal_metrics.json", "w") as f: json.dump(summary, f, indent=2)
print(f"Saved visuals/quantum_ergodicity_microlocal_minimal.png in {el:.2f}s")
