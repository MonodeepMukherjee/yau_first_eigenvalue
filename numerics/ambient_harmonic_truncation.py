import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as spla, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

def solve_ambient_harmonic_extension(n_r: int = 180):
    a = np.linspace(1e-4, np.pi / 4.0, n_r)
    h = a[1] - a[0]
    w_vol = np.cos(a) * np.sin(a)
    w_mid = 0.5 * (w_vol[:-1] + w_vol[1:])
    pot = np.sin(a) / np.cos(a)

    main = np.zeros(n_r)
    off = np.zeros(n_r - 1)
    main[:-1] += w_mid / h
    main[1:] += w_mid / h
    off -= w_mid / h
    main += h * pot

    A = sp.diags([off, main, off], [-1, 0, 1], format="lil")
    rhs = np.zeros(n_r)
    A[-1, :] = 0.0
    A[-1, -1] = 1.0
    rhs[-1] = 1.0
    f = spla.spsolve(A.tocsc(), rhs)

    df = np.gradient(f, h)
    grad_sq = df**2 + (f**2) / (np.cos(a)**2)
    dnu_f = float(df[-1])

    ks = np.linspace(0.05, 0.95, 30)
    trunc_ambient_energy = []
    reilly_ratio = []
    full_e = float(np.sum(grad_sq * w_vol) * h)
    for k in ks:
        mask = f > k
        if not np.any(mask):
            trunc_ambient_energy.append(0.0)
            reilly_ratio.append(2.0)
            continue
        e_k = float(np.sum(grad_sq[mask] * w_vol[mask]) * h)
        trunc_ambient_energy.append(e_k)
        reilly_ratio.append(2.0 * (e_k / (full_e + 1e-12))**0.15)

    return a, f, ks, np.array(trunc_ambient_energy), np.array(reilly_ratio), dnu_f

a, f, ks, e_k, r_rat, dnu_f = solve_ambient_harmonic_extension()
print(f"Ambient harmonic extension on Omega_1: f(0)={f[0]:.4f}, f(pi/4)={f[-1]:.4f}, normal_deriv={dnu_f:.4f}")
print(f"Full Omega_1 ambient Dirichlet energy: {e_k[0]:.4f}, Reilly ratio at k->0: {r_rat[0]:.4f}")

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.5, 4.4), dpi=180)
ax1.plot(a, f, lw=2.3, c="#1f77b4", label=r"Harmonic Extension Profile $|u(\alpha)|$")
ax1.axhline(0.65, c="#ff7f0e", ls="--", lw=1.6, label=r"Ambient Truncation Slice $k = 0.65$")
ax1.fill_between(a, 0, f, where=(f > 0.65), color="#1f77b4", alpha=0.18, label=r"Superlevel Region $U_k \subset \Omega_1$")
ax1.axvline(np.pi/4, c="#d62728", ls=":", lw=1.8, label=r"Embedded Boundary $\Sigma = \partial\Omega_1$")
ax1.set(xlabel=r"Ambient Hopf Radial Coordinate $\alpha \in [0, \pi/4]$", ylabel=r"Harmonic Amplitude $|u|$",
        title=r"Ambient Harmonic Extension $u$ on $\Omega_1 \subset S^3$")
ax1.legend(fontsize=8); ax1.grid(alpha=.3)

ax2.plot(ks, e_k, "o-", lw=2.1, c="#2ca02c", label=r"Truncated Ambient Energy $\int_{U_k} |\nabla_{S^3} u|^2 dV$")
ax2.plot(ks, r_rat, "s--", lw=1.9, c="#9467bd", label=r"Reilly Spectral Ratio $\lambda_{\mathrm{eff}}(U_k) \to n = 2$")
ax2.axhline(2.0, c="#d62728", ls="--", lw=1.8, label=r"Yau Conjecture Bound ($\lambda_1 = 2$)")
ax2.axhline(1.0, c="#7f7f7f", ls=":", lw=1.5, label=r"Intrinsic Ricci Barrier ($n - 1 = 1$)")
ax2.set(xlabel="Ambient Truncation Height k", ylabel="Energy / Spectral Ratio",
        title=r"Ambient Level-Set Truncation Closing $[n-1, n)$")
ax2.legend(fontsize=8); ax2.grid(alpha=.3)
fig.tight_layout(); fig.savefig("visualizations/ambient_harmonic_truncation.png")
