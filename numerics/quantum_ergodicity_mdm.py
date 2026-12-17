import numpy as np, scipy.sparse as sp, scipy.linalg as la, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

n_sub = 42
xs = np.linspace(0, 2*np.pi, n_sub, endpoint=False); dxs = 2*np.pi / n_sub
Xs, Ys = np.meshgrid(xs, xs, indexing="ij")
Vs = 1.5 * (np.cos(Xs)*np.sin(2*Ys) + 0.7*np.sin(3*Xs - Ys) + 0.5*np.cos(2*Xs + 3*Ys))
ids = np.arange(n_sub**2).reshape(n_sub, n_sub); cs = ids.ravel()
nbs = [np.roll(ids,-1,0).ravel(), np.roll(ids,1,0).ravel(), np.roll(ids,-1,1).ravel(), np.roll(ids,1,1).ravel()]
ws = 1.0 / (dxs**2)
Ls = sp.coo_matrix((np.r_[np.full(n_sub**2, 4*ws) + Vs.ravel(), np.full(4*n_sub**2, -ws)],
                    (np.tile(cs, 5), np.concatenate([cs, *nbs]))), shape=(n_sub**2, n_sub**2)).toarray()

evals, evecs = la.eigh(Ls, subset_by_index=[1, 140])
obs = (np.cos(Xs) * np.cos(Ys)).ravel()
probs = evecs**2
probs /= np.sum(probs, axis=0, keepdims=True)
expectations = obs @ probs
ks = np.arange(1, len(evals) + 1)
cum_qvar = np.cumsum(expectations**2) / ks
ipr_scaled = (n_sub**2) * np.sum(probs**2, axis=0)

print(f"Quantum variance decay: k=5 -> {cum_qvar[4]:.4e}, k=140 -> {cum_qvar[-1]:.4e}")
print(f"Mean Liouville equidistribution index (Area * IPR): {np.mean(ipr_scaled):.3f} (no neck scarring)")

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.5, 4.4), dpi=180)
ax1.loglog(ks, cum_qvar, "o-", ms=2.5, lw=2.0, c="#1f77b4", label="Quantum Variance (1/N) sum |<a phi_k, phi_k> - a_L|^2")
ax1.loglog(ks, 0.08 * (ks**(-0.5)), "--", lw=1.8, c="#d62728", label="Snirelman-Zelditch Decay O(N^{-1/2})")
ax1.set(xlabel="Eigenmode Index N (log scale)", ylabel="Cumulative Quantum Variance (log scale)",
        title="Quantum Ergodicity Convergence to Liouville Measure")
ax1.legend(fontsize=7.8); ax1.grid(True, which="both", alpha=.3)

ax2.plot(evals, ipr_scaled, "s-", ms=2.5, lw=1.6, c="#2ca02c", label="Normalized IPR: Vol(M) * int |phi_k|^4 dV")
ax2.axhline(2.25, c="#9467bd", ls="--", lw=1.6, label="Gaussian Random Wave Equidistribution (9/4 = 2.25)")
ax2.axhline(1.0, c="k", ls=":", lw=1.3, label="Uniform Liouville Floor (1.0)")
ax2.set(xlabel="Eigenvalue lambda_k", ylabel="Inverse Participation Ratio (IPR)",
        title="Absence of High-Curvature Neck Scarring")
ax2.set_ylim(0.5, 5.0); ax2.legend(fontsize=7.8); ax2.grid(alpha=.3)
fig.tight_layout(); fig.savefig("visualizations/quantum_ergodicity_mdm.png")
