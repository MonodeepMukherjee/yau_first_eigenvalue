import numpy as np, scipy.sparse as sp, scipy.linalg as la, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

def solve_kahler_einstein_monge_ampere(n=160, steps=45):
    r = np.linspace(1e-3, 6.0, n)
    h = r[1] - r[0]
    w_fs = 2.0 * r / ((1.0 + r**2)**2)
    wm = 0.5 * (w_fs[:-1] + w_fs[1:])
    d = np.zeros(n); d[:-1] += wm/h; d[1:] += wm/h; o = -wm/h
    L_fs = sp.diags([o, d, o], [-1, 0, 1], format="csc")
    m_vec = w_fs * h
    M_fs = sp.diags(m_vec, format="csc")

    phi = 0.55 * np.exp(-0.5 * (r**2)) - 0.12
    phi -= np.sum(phi * m_vec) / np.sum(m_vec)

    ma_residuals, kodaira_l1 = [], []
    for _ in range(steps):
        lap_phi = -(L_fs @ phi) / m_vec
        ma_ratio = np.clip(1.0 + lap_phi, 0.05, 20.0)
        target_ratio = np.exp(-2.0 * phi)
        target_ratio *= np.sum(ma_ratio * m_vec) / np.sum(target_ratio * m_vec)
        res = float(np.sqrt(np.sum(((ma_ratio - target_ratio)**2) * m_vec) / np.sum(m_vec)))
        ma_residuals.append(res)

        ev = la.eigh(L_fs.toarray(), np.diag(ma_ratio * m_vec), eigvals_only=True, subset_by_index=[0, 2])
        nz = ev[ev > 1e-3]
        kodaira_l1.append(float(nz[0]))

        rhs = m_vec * (target_ratio - ma_ratio)
        dphi = la.solve((L_fs + 2.0 * M_fs).toarray(), rhs)
        phi = phi + 0.45 * dphi
        phi -= np.sum(phi * m_vec) / np.sum(m_vec)

    return np.array(ma_residuals), np.array(kodaira_l1)

res_ma, l1_ma = solve_kahler_einstein_monge_ampere()
print(f"Complex Monge-Ampere residual: {res_ma[0]:.4e} -> {res_ma[-1]:.4e}")
print(f"Kodaira-Nakano first eigenvalue: {l1_ma[0]:.4f} -> {l1_ma[-1]:.4f} (target = 2.0000)")

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.5, 4.4), dpi=180)
ax1.semilogy(np.arange(len(res_ma)), res_ma, "o-", ms=3, lw=2.1, c="#1f77b4", label="Monge-Ampere Residual ||det(g_phi)/det(g_FS) - e^{-2phi}||")
ax1.set(xlabel="Monge-Ampere Iteration Step", ylabel="L2 Residual (log scale)",
        title="Complex Monge-Ampere Convergence on Kahler Base")
ax1.legend(fontsize=7.8); ax1.grid(True, which="both", alpha=.3)

ax2.plot(np.arange(len(l1_ma)), l1_ma, "s-", ms=3, lw=2.1, c="#2ca02c", label="Bochner-Kodaira-Nakano Eigenvalue lambda_1(g_phi)")
ax2.axhline(2.0, c="#d62728", ls="--", lw=1.8, label="Yau Kahler-Einstein Target (lambda_1 = 2)")
ax2.set(xlabel="Monge-Ampere Iteration Step", ylabel="First Eigenvalue lambda_1",
        title="Kodaira-Nakano Spectral Locking Along Monge-Ampere Flow")
ax2.legend(fontsize=8); ax2.grid(alpha=.3)
fig.tight_layout(); fig.savefig("visualizations/complex_monge_ampere.png")
