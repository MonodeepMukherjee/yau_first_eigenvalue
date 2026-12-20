import os, json
import numpy as np
import matplotlib.pyplot as plt
from scipy.optimize import minimize

os.makedirs("visuals", exist_ok=True)
os.makedirs("results", exist_ok=True)

def kulkarni_nomizu(h, k):
    # Algebraic Kulkarni-Nomizu product (h \owedge k)_{ijkl}:
    # (h \owedge k)_{ijkl} = h_{ik} k_{jl} + h_{jl} k_{ik} - h_{il} k_{jk} - h_{jk} k_{il}
    return (
        np.einsum("ik,jl->ijkl", h, k)
        + np.einsum("jl,ik->ijkl", h, k)
        - np.einsum("il,jk->ijkl", h, k)
        - np.einsum("jk,il->ijkl", h, k)
    )

def gauss_equation_riemann(g, A):
    # Gauss equation for minimal hypersurface Sigma^n in S^{n+1} (constant sectional curvature K_amb = 1):
    # R_{ijkl} = (1/2) (g \owedge g)_{ijkl} + (1/2) (A \owedge A)_{ijkl}
    # Check convention: for unit sphere g = I, (1/2)(I \owedge I)_{1212} = I_{11}I_{22} - I_{12}^2 = 1.
    return 0.5 * kulkarni_nomizu(g, g) + 0.5 * kulkarni_nomizu(A, A)

def ricci_from_riemann(R, g_inv):
    # Ric_{jl} = g^{ik} R_{ijkl}
    return np.einsum("ik,ijkl->jl", g_inv, R)

def scalar_from_ricci(Ric, g_inv):
    return float(np.einsum("jl,jl->", g_inv, Ric))

def weyl_tensor(R, Ric, S, g):
    # Weyl conformal curvature tensor W in dimension n >= 3:
    # Schouten tensor P = (1 / (n - 2)) * (Ric - (S / (2*(n - 1))) * g)
    # R = W + P \owedge g  ==>  W = R - P \owedge g
    n = g.shape[0]
    if n < 3:
        return np.zeros_like(R)
    P = (Ric - (S / (2.0 * (n - 1.0))) * g) / (n - 2.0)
    return R - kulkarni_nomizu(P, g)

def bochner_kulkarni_nomizu_bound(n, principal_curvatures):
    # For minimal hypersurface (tr(A) = 0) in S^{n+1}:
    # Gauss equation gives Ric_{ij} = (n - 1) g_{ij} - (A^2)_{ij}, Scalar S = n(n - 1) - |A|^2.
    # Bochner-Lichnerowicz formula on 1-forms df for eigenfunction Delta f = -lambda f:
    #   (1/2) Delta |df|^2 = |Hess f|^2 + Ric(df, df) - lambda |df|^2
    # Using traceless decomposition Hess f = E + (Delta f / n) g, |Hess f|^2 >= (lambda^2 / n) |df|^2:
    #   lambda >= (n / (n - 1)) * inf_Sigma lambda_min(Ric) = (n / (n - 1)) * (n - 1 - max_i kappa_i^2)
    # Sharp saturation occurs at Simons pinch |A|^2 = n (Clifford minimal hypersurfaces S^p(sqrt(p/n)) x S^q(sqrt(q/n)))
    # where principal curvatures are kappa_1 = sqrt(q/p) (mult p) and kappa_2 = -sqrt(p/q) (mult q),
    # giving |A|^2 = p*(q/p) + q*(p/q) = q + p = n, while coordinate functions satisfy lambda_1 = n identically!
    g = np.eye(n)
    A = np.diag(principal_curvatures)
    R = gauss_equation_riemann(g, A)
    Ric = ricci_from_riemann(R, g)
    S = scalar_from_ricci(Ric, g)
    W = weyl_tensor(R, Ric, S, g)

    norm_A2 = float(np.sum(A**2))
    norm_R2 = float(np.sum(R**2))
    norm_W2 = float(np.sum(W**2))
    norm_Ric2 = float(np.sum(Ric**2))
    ric_eigs = np.linalg.eigvalsh(Ric)
    ric_min = float(ric_eigs[0])

    # Lichnerowicz-Bochner spectral lower bound from Kulkarni-Nomizu Ricci contraction:
    lichnerowicz_bound = max(0.0, (n / (n - 1.0)) * ric_min)
    # Choi-Wang / Reilly-type integral lower bound (lambda_1 >= n/2 for embedded minimal hypersurfaces in S^{n+1}):
    choi_wang_bound = 0.5 * n

    return {
        "n": int(n),
        "norm_A2": norm_A2,
        "scalar_curvature_S": S,
        "ricci_min": ric_min,
        "riemann_norm2": norm_R2,
        "weyl_norm2": norm_W2,
        "ricci_norm2": norm_Ric2,
        "lichnerowicz_kn_bound": lichnerowicz_bound,
        "choi_wang_bound": choi_wang_bound,
        "yau_conjecture_target": float(n)
    }

# 1. Sweep Clifford Minimal Hypersurfaces S^p(sqrt(p/n)) x S^q(sqrt(q/n)) in S^{n+1} for n = 3..8
clifford_results = {}
n_list = [3, 4, 5, 6, 7, 8]
weyl_ratios_balanced = []
weyl_ratios_unbalanced = []

for n in n_list:
    # Balanced split p = floor(n/2), q = ceil(n/2)
    p_bal = n // 2
    q_bal = n - p_bal
    kappas_bal = [np.sqrt(q_bal / p_bal)] * p_bal + [-np.sqrt(p_bal / q_bal)] * q_bal
    res_bal = bochner_kulkarni_nomizu_bound(n, kappas_bal)

    # Unbalanced split p = 1, q = n - 1
    p_unb, q_unb = 1, n - 1
    kappas_unb = [np.sqrt(q_unb / p_unb)] * p_unb + [-np.sqrt(p_unb / q_unb)] * q_unb
    res_unb = bochner_kulkarni_nomizu_bound(n, kappas_unb)

    weyl_ratios_balanced.append(res_bal["weyl_norm2"] / max(res_bal["riemann_norm2"], 1e-12))
    weyl_ratios_unbalanced.append(res_unb["weyl_norm2"] / max(res_unb["riemann_norm2"], 1e-12))

    clifford_results[f"n={n}"] = {
        "balanced_clifford": {"p": p_bal, "q": q_bal, **res_bal},
        "unbalanced_clifford": {"p": p_unb, "q": q_unb, **res_unb}
    }

# 2. Continuous Anisotropy Deformation on Sigma^4 in S^5:
# Traceless principal curvatures kappa = (a, b, c, -(a+b+c)) at Simons pinch |A|^2 = 4
n_fix = 4
alphas = np.linspace(0.0, 1.0, 120)
lich_bounds = []
weyl_norms = []
ric_mins = []

for alpha in alphas:
    # Interpolate between balanced Clifford (1, 1, -1, -1) and unbalanced Clifford (sqrt(3), -1/sqrt(3), -1/sqrt(3), -1/sqrt(3))
    v0 = np.array([1.0, 1.0, -1.0, -1.0])
    v1 = np.array([np.sqrt(3.0), -1.0 / np.sqrt(3.0), -1.0 / np.sqrt(3.0), -1.0 / np.sqrt(3.0)])
    v = (1.0 - alpha) * v0 + alpha * v1
    v -= np.mean(v)
    v *= np.sqrt(float(n_fix) / np.sum(v**2))
    res = bochner_kulkarni_nomizu_bound(n_fix, v)
    lich_bounds.append(res["lichnerowicz_kn_bound"])
    weyl_norms.append(res["weyl_norm2"])
    ric_mins.append(res["ricci_min"])

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(13.5, 5.2), dpi=200)

# Left panel: Kulkarni-Nomizu Weyl-to-Riemann curvature energy ratio |W|^2 / |R|^2 across dimensions n >= 3
ax1.plot(n_list, weyl_ratios_balanced, "o-", color="#1f77b4", lw=2.2, label=r"Balanced Clifford $S^{\lfloor n/2\rfloor}\times S^{\lceil n/2\rceil}$")
ax1.plot(n_list, weyl_ratios_unbalanced, "s--", color="#ff7f0e", lw=2.2, label=r"Unbalanced Clifford $S^1\times S^{n-1}$")
ax1.set_title(r"Kulkarni–Nomizu Weyl Curvature Fraction $|W|^2 / |R|^2$ ($|A|^2 = n$)")
ax1.set_xlabel(r"Hypersurface Dimension $n$ ($\Sigma^n \subset S^{n+1}$)")
ax1.set_ylabel(r"Conformal Curvature Ratio $|W|^2 / |R|^2$")
ax1.set_xticks(n_list)
ax1.set_ylim(0.0, 0.85)
ax1.grid(True, alpha=0.3)
ax1.legend(fontsize=8.5)

# Right panel: Bochner-Kulkarni-Nomizu spectral lower bound vs Yau Conjecture lambda_1 = 4 across Simons pinch manifold
ax2.plot(alphas, lich_bounds, color="#2ca02c", lw=2.3, label=r"Kulkarni–Nomizu Bochner Bound $\frac{n}{n-1}\lambda_{\min}(\mathrm{Ric})$")
ax2.axhline(4.0, color="#d62728", ls="--", lw=1.8, label=r"Yau Conjecture Exact Target ($\lambda_1 = n = 4$)")
ax2.axhline(2.0, color="#9467bd", ls=":", lw=1.8, label=r"Choi–Wang Universal Lower Bound ($\lambda_1 \geq n/2 = 2$)")
ax2.fill_between(alphas, lich_bounds, 4.0, color="#2ca02c", alpha=0.12, label="Weyl–Traceless Hessian Spectral Gap")
ax2.set_title(r"Bochner–Kulkarni–Nomizu Spectral Gap on Simons Pinch ($n=4$)")
ax2.set_xlabel(r"Anisotropy Parameter $\alpha \in [0, 1]$ ($S^2\times S^2 \to S^1\times S^3$)")
ax2.set_ylabel(r"Eigenvalue Lower Bound")
ax2.set_ylim(0.0, 4.6)
ax2.grid(True, alpha=0.3)
ax2.legend(fontsize=8.2)

plt.tight_layout()
fig_path = "visuals/kulkarni_nomizu_yau_spectral_gap.png"
plt.savefig(fig_path)
plt.close()

output_payload = {
    "method": "Kulkarni-Nomizu Curvature Decomposition (R = 1/2 g otimes_KN g + 1/2 A otimes_KN A)",
    "clifford_family_analysis": clifford_results,
    "simons_pinch_n4_gap": {
        "balanced_S2xS2_lichnerowicz_bound": lich_bounds[0],
        "unbalanced_S1xS3_lichnerowicz_bound": lich_bounds[-1],
        "balanced_S2xS2_weyl_norm2": weyl_norms[0],
        "unbalanced_S1xS3_weyl_norm2": weyl_norms[-1],
        "yau_target_lambda_1": 4.0
    }
}

with open("results/kulkarni_nomizu_yau_metrics.json", "w") as f:
    json.dump(output_payload, f, indent=2)

print("Saved:", fig_path, "and results/kulkarni_nomizu_yau_metrics.json")
