import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

# 1. Exact heat trace Z(t) = Tr(e^{t Delta}) vs Minakshisundaram-Pleijel a0, a1, a2 expansion
#    on Round S^2 (a0 = 4*pi, a1 = 4*pi/3, a2 = 4*pi/15) and Clifford Torus (a0 = 2*pi^2, a1 = 0, a2 = 0)
ts = np.linspace(0.02, 0.65, 80)

# Exact spectrum of Round S^2: eigenvalues l*(l+1) with multiplicity 2*l + 1 (lambda_1 = 2)
ls = np.arange(0, 60)
Z_s2_exact = np.array([np.sum((2*ls + 1) * np.exp(-ls*(ls + 1)*t)) for t in ts])
a0_s2, a1_s2, a2_s2 = 4*np.pi, 4*np.pi/3.0, 4*np.pi/15.0
Z_s2_mp2 = (a0_s2 + a1_s2*ts + a2_s2*(ts**2)) / (4*np.pi*ts)

# Exact spectrum of Clifford torus S^1(1/sqrt(2)) x S^1(1/sqrt(2)):
# eigenvalues 2*(m^2 + k^2) for (m, k) in Z^2 (lambda_1 = 2, flat K=0 => a1=0, a2=0!)
m = np.arange(-25, 26)
M, K = np.meshgrid(m, m, indexing="ij")
eigs_cliff = 2.0 * (M**2 + K**2).ravel()
Z_cliff_exact = np.array([np.sum(np.exp(-eigs_cliff * t)) for t in ts])
a0_cliff = 2.0 * (np.pi**2)
Z_cliff_mp2 = a0_cliff / (4*np.pi*ts)  # Exact to all polynomial orders because Clifford torus is flat!

# Hypothetical lambda_1 = 1.4 < 2 violation creates excess trace e^{-1.4 t} - e^{-2 t}
Z_cliff_viol = Z_cliff_exact + 4.0 * (np.exp(-1.4*ts) - np.exp(-2.0*ts))

print(f"Clifford torus t=0.05: Z_exact = {Z_cliff_exact[4]:.6f} vs MP a0/(4pi t) = {Z_cliff_mp2[4]:.6f} (rel err = {abs(Z_cliff_exact[4]-Z_cliff_mp2[4])/Z_cliff_exact[4]:.2e})")
print(f"Round S^2 t=0.05:      Z_exact = {Z_s2_exact[4]:.6f} vs MP (a0+a1 t+a2 t^2)/(4pi t) = {Z_s2_mp2[4]:.6f}")

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.5, 4.4), dpi=180)
ax1.plot(ts, ts * Z_cliff_exact, lw=2.3, c="#1f77b4", label="Clifford Torus t * Z(t) (Exact, lambda_1 = 2)")
ax1.axhline(a0_cliff / (4*np.pi), c="#d62728", ls="--", lw=1.8, label="MP Asymptotic a0/(4pi) = pi/2 (a1 = a2 = 0)")
ax1.plot(ts, ts * Z_cliff_viol, "--", lw=2.0, c="#ff7f0e", label="Putative lambda_1 = 1.4 Violation (Excess Trace)")
ax1.set(xlabel="Diffusion Time t", ylabel="Normalized Heat Trace t * Z(t)",
        title="Minakshisundaram-Pleijel Trace Ceiling on Clifford Torus")
ax1.legend(fontsize=7.8); ax1.grid(alpha=.3)

ax2.plot(ts, ts * Z_s2_exact, "o-", ms=2.5, lw=2.0, c="#2ca02c", label="Round S^2 Exact t * Z(t)")
ax2.plot(ts, ts * Z_s2_mp2, "--", lw=2.0, c="#9467bd", label="MP 2nd-Order (a0 + a1 t + a2 t^2)/(4pi)")
ax2.set(xlabel="Diffusion Time t", ylabel="Normalized Heat Trace t * Z(t)",
        title="a0, a1, a2 Curvature Expansion on S^2 (g=0, a1 = 4pi/3)")
ax2.legend(fontsize=8); ax2.grid(alpha=.3)
fig.tight_layout(); fig.savefig("visualizations/heat_kernel_trace.png")
