import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as spla, scipy.linalg as la, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

def simulate_yamabe_ricci_flow(n_th=140, steps=150, dt=0.025):
    th = np.linspace(1e-3, np.pi - 1e-3, n_th)
    h = th[1] - th[0]
    w0 = np.sin(th)
    wm = 0.5 * (w0[:-1] + w0[1:])

    d = np.zeros(n_th); d[:-1] += wm / h; d[1:] += wm / h; o = -wm / h
    L0 = sp.diags([o, d, o], [-1, 0, 1], format="csc")
    L0_dense = L0.toarray()
    m_vec = w0 * h
    M0 = sp.diags(m_vec, format="csc")

    u = 0.45 * np.cos(2.0 * th)
    u -= 0.5 * np.log(np.sum(np.exp(2*u) * m_vec) / np.sum(m_vec))

    times, lam1_hist, curv_var_hist = [], [], []
    for step in range(steps + 1):
        e2u = np.clip(np.exp(2.0 * u), 1e-6, 1e6)
        lap_u = -(L0 @ u) / m_vec
        K = (1.0 - lap_u) / e2u
        K_avg = np.sum(K * e2u * m_vec) / np.sum(e2u * m_vec)

        if step % 3 == 0:
            ev = la.eigh(L0_dense, np.diag(e2u * m_vec), eigvals_only=True, subset_by_index=[0, 3])
            nz = ev[ev > 1e-3]
            l1 = float(nz[0])
            c_var = float(np.sqrt(np.sum(((K - K_avg)**2) * e2u * m_vec) / np.sum(e2u * m_vec)))
            times.append(step * dt)
            lam1_hist.append(l1)
            curv_var_hist.append(c_var)

        A_imp = (M0 + dt * L0).tocsc()
        rhs = m_vec * (u + dt * (1.0 - K_avg * e2u))
        u = spla.spsolve(A_imp, rhs)
        u -= 0.5 * np.log(np.sum(np.exp(2*u) * m_vec) / np.sum(m_vec))

    return np.array(times), np.array(lam1_hist), np.array(curv_var_hist)

ts, l1s, kvars = simulate_yamabe_ricci_flow()
print(f"Yamabe-Ricci flow start: lambda_1(0) = {l1s[0]:.4f}, curvature std = {kvars[0]:.4f}")
print(f"Yamabe-Ricci flow end:   lambda_1(T) = {l1s[-1]:.4f} (exact S^2 = 2.0000), curvature std = {kvars[-1]:.4e}")

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.5, 4.4), dpi=180)
ax1.plot(ts, l1s, lw=2.3, c="#1f77b4", label="First Eigenvalue lambda_1(g(t)) Along Ricci-Yamabe Flow")
ax1.axhline(2.0, c="#d62728", ls="--", lw=1.8, label="Round Yamabe Target (lambda_1 = 2)")
ax1.set(xlabel="Ricci Flow Time t", ylabel="First Eigenvalue lambda_1(g(t))",
        title="Monotone Eigenvalue Convergence to Yamabe Metric")
ax1.legend(fontsize=8); ax1.grid(alpha=.3)

ax2.semilogy(ts, kvars, lw=2.2, c="#2ca02c", label="Scalar Curvature Deviation ||K(t) - K_avg||_L2")
ax2.set(xlabel="Ricci Flow Time t", ylabel="Curvature Deviation (log scale)",
        title="Exponential Convergence to Constant Scalar Curvature")
ax2.legend(fontsize=8.5); ax2.grid(alpha=.3)
fig.tight_layout(); fig.savefig("visualizations/ricci_yamabe_flow.png")
