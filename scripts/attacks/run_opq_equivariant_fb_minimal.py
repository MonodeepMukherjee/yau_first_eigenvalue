import os, json
import numpy as np
import matplotlib.pyplot as plt
from scipy.integrate import solve_ivp
from scipy.optimize import root_scalar

os.makedirs("visuals", exist_ok=True)
os.makedirs("results", exist_ok=True)

def shoot_opq_profile(p, q, r0, s_max=4.0):
    # O(p) x O(q) equivariant hypersurface in R^{p+q+1} = R^{p+1} x R^{q+1} (here B^{p+q+1} with p,q >= 1):
    # Ambient coordinates (x, y) in R^{p+1} x R^q with |x| = r_1(s), |y| = r_2(s), dimension n = p + q - 1.
    # Parameterize profile curve (r_1(s), r_2(s)) in the first quadrant by arc length s (dr_1^2 + dr_2^2 = 1):
    # Write dr_1/ds = cos(psi), dr_2/ds = sin(psi).
    # Mean curvature H = 0 ODE in R^{p+1} x R^q (hypersurface dimension n = p + q):
    #   d(psi)/ds = (q / r_2) * cos(psi) - (p / r_1) * sin(psi)
    # Minimal cone asymptote: tan(psi_cone) = sqrt(q / p), ray r_2 / r_1 = sqrt(q / p).
    # Symmetric neck (bounce off r_1 = r0 > 0 with r_2(0) = r0 * sqrt(q/p) or smooth axis r_2(0) = 0):
    # Case A (Catenoidal / Neck bounce): starts at s = 0 with (r_1(0), r_2(0)) = (r0 * cos(alpha), r0 * sin(alpha))
    # perpendicular to radial ray (psi(0) = alpha + pi/2), shooting outward until hitting S^{p+q} (r_1^2 + r_2^2 = 1).
    # Free-boundary orthogonality at S^{p+q}: tangent vector (cos psi, sin psi) must be parallel to position (r_1, r_2),
    # i.e. r_1(s_b) * sin(psi(s_b)) - r_2(s_b) * cos(psi(s_b)) = 0!
    alpha_cone = np.arctan(np.sqrt(q / p))
    # Perturb initial neck angle slightly below alpha_cone to bend outward and hit unit sphere orthogonally
    def rhs(s, y):
        r1, r2, psi = y
        r1_safe = max(r1, 1e-8)
        r2_safe = max(r2, 1e-8)
        dpsi = (q / r2_safe) * np.cos(psi) - (p / r1_safe) * np.sin(psi)
        return [np.cos(psi), np.sin(psi), dpsi]

    def hit_unit_sphere(s, y):
        return (y[0]**2 + y[1]**2) - 1.0
    hit_unit_sphere.terminal = True
    hit_unit_sphere.direction = 1.0

    # Initial point on neck circle of radius r0 at angle alpha = alpha_cone - delta, moving toward cone ray
    delta = 0.22
    alpha0 = max(0.05, alpha_cone - delta)
    y0 = [r0 * np.cos(alpha0), r0 * np.sin(alpha0), alpha0 + np.pi / 2.0]
    sol = solve_ivp(rhs, [0.0, s_max], y0, events=hit_unit_sphere, rtol=1e-10, atol=1e-12, max_step=0.01)

    r1_end, r2_end, psi_end = sol.y[:, -1]
    orth_err = float(r1_end * np.sin(psi_end) - r2_end * np.cos(psi_end))
    return orth_err, sol

def find_critical_fb_opq(p, q):
    # Scan r0 in (0.15, 0.88) for exact free-boundary orthogonality r_1 sin(psi) - r_2 cos(psi) = 0 on S^{p+q}
    r0_grid = np.linspace(0.18, 0.86, 80)
    errs = [shoot_opq_profile(p, q, r0)[0] for r0 in r0_grid]
    r0_crit = None
    for i in range(len(r0_grid) - 1):
        if errs[i] * errs[i + 1] <= 0.0:
            sol_r = root_scalar(lambda r: shoot_opq_profile(p, q, r)[0], bracket=[r0_grid[i], r0_grid[i + 1]])
            r0_crit = float(sol_r.root)
            break
    if r0_crit is None:
        idx_min = int(np.argmin(np.abs(errs)))
        r0_crit = float(r0_grid[idx_min])
    err_crit, sol_crit = shoot_opq_profile(p, q, r0_crit)
    return r0_crit, err_crit, sol_crit

def compute_opq_steklov_spectrum(p, q, sol):
    # Induced metric on Sigma_{p,q} = [0, s_b] x S^p(r_1(s)) x S^q(r_2(s)):
    #   g = ds^2 + r_1(s)^2 g_{S^p} + r_2(s)^2 g_{S^q}
    # Volume weight: w(s) = r_1(s)^p * r_2(s)^q
    # Spherical harmonic modes (k_1, k_2) have eigenvalues lambda_1 = k_1(k_1 + p - 1), lambda_2 = k_2(k_2 + q - 1).
    # Steklov eigenvalue problem:
    #   -(1 / w(s)) d/ds (w(s) f'(s)) + [ lambda_1 / r_1(s)^2 + lambda_2 / r_2(s)^2 ] f(s) = 0
    # with Neumann condition f'(0) = 0 at neck/axis and Steklov Robin condition f'(s_b) = sigma * f(s_b) at S^{p+q}!
    s_grid = np.linspace(0.0, sol.t[-1], 600)
    # Re-integrate densely on uniform s_grid
    y_dense = np.vstack([np.interp(s_grid, sol.t, sol.y[k]) for k in range(3)])
    r1, r2 = y_dense[0], y_dense[1]
    ds = s_grid[1] - s_grid[0]

    def eval_branch(k1, k2):
        lam1 = k1 * (k1 + p - 1.0)
        lam2 = k2 * (k2 + q - 1.0)
        # Forward Euler / RK4 integration of w(s) f'(s) = int_0^s w(tau) V(tau) f(tau) dtau with f(0) = 1, f'(0) = 0
        f = np.zeros_like(s_grid)
        fp = np.zeros_like(s_grid)
        f[0] = 1.0
        fp[0] = 0.0
        for i in range(len(s_grid) - 1):
            s_m = 0.5 * (s_grid[i] + s_grid[i + 1])
            r1_m = 0.5 * (r1[i] + r1[i + 1])
            r2_m = 0.5 * (r2[i] + r2[i + 1])
            dlnw_m = p * (np.cos(y_dense[2, i]) / r1_m) + q * (np.sin(y_dense[2, i]) / r2_m)
            pot_m = (lam1 / (r1_m**2)) + (lam2 / (r2_m**2))

            def step(f_val, fp_val):
                return fp_val, -dlnw_m * fp_val + pot_m * f_val

            k1_f, k1_fp = step(f[i], fp[i])
            k2_f, k2_fp = step(f[i] + 0.5 * ds * k1_f, fp[i] + 0.5 * ds * k1_fp)
            k3_f, k3_fp = step(f[i] + 0.5 * ds * k2_f, fp[i] + 0.5 * ds * k2_fp)
            k4_f, k4_fp = step(f[i] + ds * k3_f, fp[i] + ds * k3_fp)

            f[i + 1] = f[i] + (ds / 6.0) * (k1_f + 2 * k2_f + 2 * k3_f + k4_f)
            fp[i + 1] = fp[i] + (ds / 6.0) * (k1_fp + 2 * k2_fp + 2 * k3_fp + k4_fp)

        return float(fp[-1] / f[-1])

    # Ambient coordinate functions on R^{p+1} x R^{q+1}:
    # x_i = r_1(s) * omega_i  --> mode (k_1 = 1, k_2 = 0)
    # y_j = r_2(s) * eta_j    --> mode (k_1 = 0, k_2 = 1)
    # Mixed quadratic/bilinear mode (k_1 = 1, k_2 = 1)
    sig_10 = eval_branch(1, 0)
    sig_01 = eval_branch(0, 1)
    sig_11 = eval_branch(1, 1)
    return sig_10, sig_01, sig_11

pairs = [(1, 1), (2, 1), (2, 2), (3, 2), (3, 3)]
summary = {}

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(13.5, 5.2), dpi=200)
colors = ["#1f77b4", "#ff7f0e", "#2ca02c", "#9467bd", "#8c564b"]

theta_arc = np.linspace(0.0, np.pi / 2.0, 200)
ax1.plot(np.cos(theta_arc), np.sin(theta_arc), color="black", lw=2.0, label=r"Unit Sphere Boundary $\partial B^{p+q+1}$")

labels_list = []
sig10_vals = []
sig01_vals = []
sig11_vals = []

for idx, (p, q) in enumerate(pairs):
    n_dim = p + q
    r0_crit, orth_err, sol_crit = find_critical_fb_opq(p, q)
    sig_10, sig_01, sig_11 = compute_opq_steklov_spectrum(p, q, sol_crit)

    r1_traj = sol_crit.y[0]
    r2_traj = sol_crit.y[1]
    ax1.plot(r1_traj, r2_traj, color=colors[idx], lw=2.1, label=rf"$O({p})\times O({q}) \subset B^{{{n_dim+1}}}$ ($r_0={r0_crit:.3f}$)")
    ax1.scatter([r1_traj[-1]], [r2_traj[-1]], color=colors[idx], edgecolor="black", zorder=5, s=45)

    lbl = f"({p},{q})\nB^{n_dim+1}"
    labels_list.append(lbl)
    sig10_vals.append(sig_10)
    sig01_vals.append(sig_01)
    sig11_vals.append(sig_11)

    summary[f"O({p})xO({q})_in_B^{n_dim+1}"] = {
        "p": p,
        "q": q,
        "hypersurface_dimension_n": n_dim,
        "ambient_ball_dimension": n_dim + 1,
        "critical_neck_radius_r0": r0_crit,
        "boundary_orthogonality_residual": orth_err,
        "steklov_mode_k1_1_k2_0": sig_10,
        "steklov_mode_k1_0_k2_1": sig_01,
        "steklov_mode_k1_1_k2_1": sig_11,
        "first_steklov_eigenvalue_sigma_1": min(sig_10, sig_01),
        "target_fraser_schoen_bound": 1.0,
        "coordinate_multiplicity": p + q + 2
    }

ax1.set_title(r"$O(p)\times O(q)$ Equivariant Free-Boundary Minimal Profiles in $B^{p+q+1}$")
ax1.set_xlabel(r"First Factor Radius $r_1 = |x|$")
ax1.set_ylabel(r"Second Factor Radius $r_2 = |y|$")
ax1.set_xlim(0.0, 1.08)
ax1.set_ylim(0.0, 1.08)
ax1.set_aspect("equal")
ax1.grid(True, alpha=0.3)
ax1.legend(fontsize=8.0, loc="lower left")

x_pos = np.arange(len(pairs))
width = 0.25
ax2.bar(x_pos - width, sig10_vals, width, color="#1f77b4", label=r"Coord Mode $(k_1=1, k_2=0)$")
ax2.bar(x_pos, sig01_vals, width, color="#2ca02c", label=r"Coord Mode $(k_1=0, k_2=1)$")
ax2.bar(x_pos + width, sig11_vals, width, color="#9467bd", label=r"Mixed Mode $(k_1=1, k_2=1)$")
ax2.axhline(1.0, color="#d62728", ls="--", lw=1.8, label=r"Fraser–Schoen Bound ($\sigma_1 = 1$)")
ax2.set_title(r"Steklov Eigenvalues Across $O(p)\times O(q)$ Free-Boundary Hypersurfaces")
ax2.set_xticks(x_pos)
ax2.set_xticklabels(labels_list)
ax2.set_ylabel(r"Steklov Eigenvalue $\sigma_{(k_1, k_2)}$")
ax2.set_ylim(0.0, 2.3)
ax2.grid(True, alpha=0.3, axis="y")
ax2.legend(fontsize=8.2)

plt.tight_layout()
fig_path = "visuals/opq_equivariant_fb_minimal_steklov.png"
plt.savefig(fig_path)
plt.close()

with open("results/opq_equivariant_fb_minimal_metrics.json", "w") as f:
    json.dump(summary, f, indent=2)

print("Saved:", fig_path, "and results/opq_equivariant_fb_minimal_metrics.json")
