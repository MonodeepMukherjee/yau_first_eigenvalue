import os, json
import numpy as np
import matplotlib.pyplot as plt
from scipy.integrate import solve_ivp
from scipy.optimize import root_scalar

os.makedirs("visuals", exist_ok=True)
os.makedirs("results", exist_ok=True)

def profile_integral(u, n):
    t_max = np.arccosh(u**(n - 1))
    t_grid = np.linspace(0.0, t_max, 2500)
    integrand = (1.0 / (n - 1)) * (np.cosh(t_grid)**((2.0 - n) / (n - 1)))
    return float(np.trapezoid(integrand, t_grid))

def orthogonality_residual(u, n):
    return profile_integral(u, n) - (u / np.sqrt(u**(2 * (n - 1)) - 1.0))

def solve_jacobi_mode(n, t_max, k, lam_eig, parity="even"):
    # Isothermal coordinate t in [-t_max, t_max], r(t) = a * cosh(t)^{1/(n-1)}, h(t) = r(t)/(n-1)
    # Squared second fundamental form: |A|^2 = n(n-1) a^{2(n-1)} / r(t)^{2n} = n(n-1) / (r(t)^2 cosh^2(t))
    # Jacobi operator: L_J u = Delta_Sigma u + |A|^2 u = -lam_eig u
    # Multiplying by h(t)^2 = r(t)^2 / (n-1)^2 gives the Sturm-Liouville ODE:
    # f''(t) + ((n-2)/(n-1)) tanh(t) f'(t) + [ (n/(n-1)) sech^2(t) - k(k+n-2)/(n-1)^2 + lam_eig * h(t)^2 ] f(t) = 0
    # Note: For Morse index (lam_eig = 0), scale a drops out of interior ODE; boundary Robin condition is:
    #   partial_nu f = f  <=>  (1 / h(t_max)) f'(t_max) = f(t_max)  <=>  f'(t_max) - h(t_max) f(t_max) = 0
    # At critical free-boundary orthogonality, R_b = a * u_0 and h(t_max) = R_b / (n-1).
    u_crit = float(np.cosh(t_max)**(1.0 / (n - 1.0)))
    z_crit = profile_integral(u_crit, n)
    a = 1.0 / np.sqrt(u_crit**2 + z_crit**2)
    h_max = (a * u_crit) / (n - 1.0)

    def ode(t, y):
        f, fp = y
        r_t = a * (np.cosh(t)**(1.0 / (n - 1.0)))
        h_t = r_t / (n - 1.0)
        pot = (n / (n - 1.0)) * (1.0 / np.cosh(t)**2) - (k * (k + n - 2.0)) / ((n - 1.0)**2) + lam_eig * (h_t**2)
        fpp = -((n - 2.0) / (n - 1.0)) * np.tanh(t) * fp - pot * f
        return [fp, fpp]

    y0 = [1.0, 0.0] if parity == "even" else [0.0, 1.0]
    sol = solve_ivp(ode, [0.0, t_max], y0, t_eval=[t_max], rtol=1e-11, atol=1e-13)
    f_end, fp_end = sol.y[:, -1]
    # Robin boundary residual: fp(t_max) - h_max * f(t_max) = 0
    return float(fp_end - h_max * f_end)

def find_robin_eigenvalues(n, t_max, k, parity, lam_min=-15.0, lam_max=2.0, n_scan=300):
    lams = np.linspace(lam_min, lam_max, n_scan)
    vals = [solve_jacobi_mode(n, t_max, k, l, parity) for l in lams]
    roots = []
    for i in range(len(lams) - 1):
        if vals[i] * vals[i + 1] <= 0.0:
            r = root_scalar(lambda l: solve_jacobi_mode(n, t_max, k, l, parity), bracket=[lams[i], lams[i + 1]])
            roots.append(float(r.root))
    return roots

dims = [3, 4, 5, 6]
summary = {}

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(13.5, 5.2), dpi=200)
colors = ["#1f77b4", "#ff7f0e", "#2ca02c", "#9467bd"]

for idx, n in enumerate(dims):
    sol_u = root_scalar(orthogonality_residual, args=(n,), bracket=[1.0001, 3.0])
    u_crit = float(sol_u.root)
    t_crit = float(np.arccosh(u_crit**(n - 1)))

    # Spherical harmonic multiplicities on S^{n-1}:
    # k=0: mult 1; k=1: mult n; k=2: mult (n+2)(n-1)/2
    mult_map = {0: 1, 1: n, 2: (n + 2) * (n - 1) // 2}
    negative_modes = []
    zero_modes = []
    morse_index = 0
    nullity = 0

    for k in [0, 1, 2]:
        for parity in ["even", "odd"]:
            eigs = find_robin_eigenvalues(n, t_crit, k, parity, lam_min=-25.0, lam_max=3.0, n_scan=350)
            for ev in eigs:
                if ev < -1e-4:
                    morse_index += mult_map[k]
                    negative_modes.append({"k": k, "parity": parity, "eigenvalue": ev, "multiplicity": mult_map[k]})
                elif abs(ev) <= 1e-4:
                    nullity += mult_map[k]
                    zero_modes.append({"k": k, "parity": parity, "eigenvalue": ev, "multiplicity": mult_map[k]})

    summary[f"n={n}_in_B^{n+1}"] = {
        "critical_neck_ratio_u0": u_crit,
        "conformal_half_length_t0": t_crit,
        "morse_index": morse_index,
        "expected_smith_stern_zhou_index": n + 2,
        "jacobi_nullity": nullity,
        "negative_eigenvalues": negative_modes,
        "zero_eigenvalues": zero_modes
    }

    # Plot Robin shooting determinant curve for k=0 (even/odd) and k=1 (even)
    lam_grid = np.linspace(-14.0, 1.5, 220)
    res_k0_even = [solve_jacobi_mode(n, t_crit, 0, l, "even") for l in lam_grid]
    ax1.plot(lam_grid, res_k0_even, color=colors[idx], lw=2.0, label=rf"$n={n}$ ($k=0$ even, $\lambda_0={negative_modes[0]['eigenvalue']:.2f}$)")

ax1.axhline(0.0, color="black", lw=1.0, ls=":")
ax1.axvline(0.0, color="#d62728", lw=1.5, ls="--", label=r"Stability Threshold ($\mu = 0$)")
ax1.set_title(r"Jacobi-Robin Shooting Determinant ($k=0$ Even Radial Mode)")
ax1.set_xlabel(r"Jacobi Eigenvalue $\mu$ ($L_J u + \mu u = 0$)")
ax1.set_ylabel(r"Boundary Residual $f'(t_0) - h(t_0) f(t_0)$")
ax1.set_ylim(-2.5, 2.5)
ax1.grid(True, alpha=0.3)
ax1.legend(fontsize=8.5)

# Right panel: Total Morse Index vs Ambient Ball Dimension n+1
n_vals = np.array(dims)
computed_indices = [summary[f"n={n}_in_B^{n+1}"]["morse_index"] for n in dims]
theoretical_indices = n_vals + 2

ax2.plot(n_vals, theoretical_indices, "o--", color="#d62728", lw=2.0, markersize=8, label=r"Analytical Formula $\mathrm{Ind}(\Sigma^n) = n + 2$")
ax2.scatter(n_vals, computed_indices, color="#1f77b4", s=90, zorder=5, label="Computed Robin-Jacobi Morse Index")
for n_v, ind_v in zip(n_vals, computed_indices):
    ax2.annotate(f"Ind = {ind_v}\n(1 + {n_v} + 1)", (n_v, ind_v), textcoords="offset points", xytext=(0, 10), ha="center", fontsize=8.5)

ax2.set_title(r"Morse Index of Free-Boundary Catenoids in $B^{n+1}$ ($n \geq 3$)")
ax2.set_xlabel(r"Hypersurface Dimension $n$ ($\Sigma^n \subset B^{n+1}$)")
ax2.set_ylabel(r"Morse Index $\mathrm{Ind}(L_J)$")
ax2.set_xticks(n_vals)
ax2.set_ylim(4, 10)
ax2.grid(True, alpha=0.3)
ax2.legend()

plt.tight_layout()
fig_path = "visuals/higher_dim_fb_catenoid_morse_index.png"
plt.savefig(fig_path)
plt.close()

with open("results/higher_dim_fb_morse_index.json", "w") as f:
    json.dump(summary, f, indent=2)

print("Saved:", fig_path, "and results/higher_dim_fb_morse_index.json")
