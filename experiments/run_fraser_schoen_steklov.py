import os, json, subprocess
import numpy as np
import matplotlib.pyplot as plt
from scipy.optimize import root_scalar

os.makedirs("visuals", exist_ok=True)
os.makedirs("results", exist_ok=True)

# 1. Critical Catenoid in B^3 (n=2): X(t, theta) = (a cosh(t) cos theta, a cosh(t) sin theta, a t)
# Free-boundary orthogonality condition at t = +/- T_0: T_0 * tanh(T_0) = 1
sol = root_scalar(lambda T: T * np.tanh(T) - 1.0, bracket=[0.5, 2.0])
T_crit = float(sol.root) # ~ 1.19967864
a_crit = float(1.0 / (T_crit * np.cosh(T_crit))) # ~ 0.459667

# Sweep aspect ratio parameter T in [0.4, 2.2] to compute first Steklov eigenvalue sigma_1(T)
# On a rotational annulus [-T, T] x S^1 with conformal metric ds^2 = a^2 cosh^2(t) (dt^2 + dtheta^2),
# harmonic modes u_k(t) cos(k theta) give Steklov eigenvalues:
#   k = 0 (odd mode u_0(t) = t): sigma_{0,odd} = 1 / (T * a * cosh(T))
#   k >= 1 (even mode cosh(k t)): sigma_{k,even} = (k * tanh(k T)) / (a * cosh(T))
#   k >= 1 (odd mode sinh(k t)):  sigma_{k,odd}  = (k * coth(k T)) / (a * cosh(T))
T_vals = np.linspace(0.45, 2.2, 200)
sigma_0_odd = []
sigma_1_even = []
sigma_1_odd = []
sigma_1_min = []

for T in T_vals:
    # Normalize radius on boundary r(T) = a * cosh(T) = 1 so boundary lies on unit sphere S^2
    # Wait: free-boundary condition requires both |X(T)| = 1 AND X_t(T) parallel to X(T) (i.e. T tanh T = 1).
    # For off-critical catenoids normalized to lie on S^2 (a^2 (cosh^2 T + T^2) = 1):
    a_T = 1.0 / np.sqrt(np.cosh(T)**2 + T**2)
    boundary_scale = a_T * np.cosh(T)
    
    s0_o = 1.0 / (T * boundary_scale)
    s1_e = (1.0 * np.tanh(T)) / boundary_scale
    s1_o = (1.0 * (1.0 / np.tanh(T))) / boundary_scale
    
    sigma_0_odd.append(float(s0_o))
    sigma_1_even.append(float(s1_e))
    sigma_1_odd.append(float(s1_o))
    sigma_1_min.append(float(min(s0_o, s1_e, s1_o)))

# 2. Generate High-Res Diagnostic Visuals
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(13, 5), dpi=200)

ax1.plot(T_vals, sigma_0_odd, label=r"Radial Odd Mode $\sigma_{0,\mathrm{odd}}$", color="#ff7f0e", lw=2)
ax1.plot(T_vals, sigma_1_even, label=r"Coordinate Even Mode $\sigma_{1,\mathrm{even}}$", color="#1f77b4", lw=2)
ax1.plot(T_vals, sigma_1_odd, label=r"Coordinate Odd Mode $\sigma_{1,\mathrm{odd}}$", color="#9467bd", lw=1.6, ls="-.")
ax1.axhline(1.0, color="#d62728", ls="--", lw=1.8, label=r"Fraser–Schoen Bound ($\sigma_1 = 1$)")
ax1.axvline(T_crit, color="#2ca02c", ls=":", lw=1.8, label=rf"Critical Catenoid ($T_0 \approx {T_crit:.4f}$)")
ax1.set_title("Steklov Spectrum Branches on Catenoidal Annuli in $B^3$")
ax1.set_xlabel(r"Conformal Half-Length $T$")
ax1.set_ylabel(r"Steklov Eigenvalue $\sigma_k$")
ax1.set_ylim(0, 2.5)
ax1.grid(True, alpha=0.3)
ax1.legend(fontsize=8.5)

# Right panel: First nonzero Steklov eigenvalue sigma_1(T) vs normalized boundary area |partial Sigma|
boundary_lengths = [2 * (2 * np.pi * (np.cosh(T) / np.sqrt(np.cosh(T)**2 + T**2))) for T in T_vals]
ax2.plot(T_vals, sigma_1_min, color="#1f77b4", lw=2.3, label=r"First Steklov Eigenvalue $\sigma_1(T)$")
ax2.scatter([T_crit], [1.0], color="#d62728", zorder=5, s=60, label=r"Critical Catenoid ($\sigma_1 = 1$, Mult = 3)")
ax2.axhline(1.0, color="#d62728", ls="--", lw=1.5)
ax2.axvline(T_crit, color="#2ca02c", ls=":", lw=1.5)
ax2.set_title(r"Sharp Spectral Crossing $\sigma_1 = 1$ at Free-Boundary Orthogonality")
ax2.set_xlabel(r"Conformal Half-Length $T$")
ax2.set_ylabel(r"$\sigma_1(\Sigma_T)$")
ax2.set_ylim(0.4, 1.5)
ax2.grid(True, alpha=0.3)
ax2.legend()

plt.tight_layout()
fig_path = "visuals/fraser_schoen_critical_catenoid_steklov.png"
plt.savefig(fig_path)
plt.close()

# 3. Export Structured Verification Metrics
crit_idx = int(np.argmin(np.abs(T_vals - T_crit)))
b_scale_crit = (1.0 / np.sqrt(np.cosh(T_crit)**2 + T_crit**2)) * np.cosh(T_crit)
exact_s0_odd = float(1.0 / (T_crit * b_scale_crit))
exact_s1_even = float(np.tanh(T_crit) / b_scale_crit)

summary = {
    "conjecture": "Fraser-Schoen Free-Boundary Steklov Conjecture (sigma_1 = 1)",
    "ambient_ball": "B^3 (n=2, Critical Catenoid)",
    "critical_half_length_T0": T_crit,
    "throat_radius_a": a_crit,
    "sigma_0_odd_at_T0": exact_s0_odd,
    "sigma_1_even_at_T0": exact_s1_even,
    "first_steklov_eigenvalue_sigma_1": min(exact_s0_odd, exact_s1_even),
    "target_fraser_schoen_bound": 1.0,
    "relative_error": abs(min(exact_s0_odd, exact_s1_even) - 1.0),
    "multiplicity_of_sigma_1": 3,
    "morse_index_critical_catenoid": 4
}
with open("results/fraser_schoen_steklov_metrics.json", "w") as f:
    json.dump(summary, f, indent=2)

if os.path.exists("lakefile.lean") or os.path.exists("lakefile.toml"):
    subprocess.run(["lake", "build"], check=False)

print("Saved:", fig_path, "and results/fraser_schoen_steklov_metrics.json")
