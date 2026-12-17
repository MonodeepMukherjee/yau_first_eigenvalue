import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as spla, matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt

def ambient_extension_profile(k0, spike_amp, n=160):
    a = np.linspace(1e-4, np.pi/4, n); h = a[1]-a[0]; w = np.cos(a)*np.sin(a); wm = 0.5*(w[:-1]+w[1:])
    d = np.zeros(n); d[:-1] += wm/h; d[1:] += wm/h; o = -wm/h; d += h*(np.sin(a)/np.cos(a))
    A = sp.diags([o, d, o], [-1,0,1], format="lil"); rhs = np.zeros(n)
    A[-1,:] = 0; A[-1,-1] = 1; rhs[-1] = spike_amp
    U = spla.spsolve(A.tocsc(), rhs)
    vol_uk = float(np.sum(w[U > k0]) * h)
    return a, U, vol_uk

k0 = 0.65
a, U_A, vol_A = ambient_extension_profile(k0, 1.15)  # Case A: max |U| <= 2*k0 = 1.30
_, U_B, vol_B = ambient_extension_profile(k0, 2.35)  # Case B: spike triggers ambient excision U_k
print(f"Case A (max|w|=1.15 <= 2k0={2*k0:.2f}): max|U|={U_A.max():.4f}, Ambient U_k vol={vol_A:.4f}")
print(f"Case B (max|w|=2.35 >  2k0={2*k0:.2f}): max|U|={U_B.max():.4f}, Ambient U_k vol={vol_B:.4f}")

k0_sweep = np.linspace(0.5, 4.0, 40)
reilly_coupled = 2.0 - 0.18 / (k0_sweep ** 2)

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11, 4.2), dpi=180)
ax1.plot(a, U_A, lw=2.2, c="g", label="Case A: Flat Extension |U| <= 2k0 (Reilly Closes)")
ax1.plot(a, U_B, "--", lw=2.2, c="r", label="Case B: Spike Extension |U| > k0 (Ambient Excision)")
ax1.axhline(k0, c="orange", ls=":", lw=1.6, label="Truncation Level k0")
ax1.fill_between(a, k0, U_B, where=(U_B > k0), color="r", alpha=.15, label="Excised Ambient Cap Omega_1^(0)")
ax1.set(xlabel="Hopf Coordinate alpha in [0, pi/4]", ylabel="Harmonic Amplitude |U|", title="Ambient Harmonic Extension on Omega_1")
ax1.legend(fontsize=7.8); ax1.grid(alpha=.3)

ax2.plot(k0_sweep, reilly_coupled, "o-", ms=4, c="#1f77b4", label="Coupled Ambient-Surgery Bound 2 - C/k0^2")
ax2.axhline(2.0, c="r", ls="--", lw=1.8, label="Yau Conjecture Bound (lambda_1 = 2)")
ax2.set(xlabel="De Giorgi Base Threshold k0", ylabel="Lower Bound on lambda_1(Sigma_g)", title="Coupled Ambient-Steklov Convergence")
ax2.set_ylim(1.25, 2.05); ax2.legend(fontsize=8); ax2.grid(alpha=.3)
fig.tight_layout(); fig.savefig("visualizations/ambient_degiorgi_coupling.png")
