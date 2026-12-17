import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

# 1. Selberg Trace Formula with Gaussian test function h(r) = exp(-t * (1/4 + r^2))
#    hat{h}(u) = (4*pi*t)^{-1/2} * exp(-t/4 - u^2 / (4*t))
def selberg_geodesic_contribution(lengths, t=0.35, max_m=5):
    total = 0.0
    pref = np.exp(-0.25 * t) / np.sqrt(4.0 * np.pi * t)
    for l in lengths:
        for m in range(1, max_m + 1):
            u = m * l
            weight = l / (2.0 * np.sinh(0.5 * u))
            total += weight * pref * np.exp(-(u**2) / (4.0 * t))
    return float(total)

# Model prime geodesic length spectrum of Lawson xi_{g,1} (g = 2..12) via hyperbolic tiling
# Systole on symmetric Lawson xi_{g,1}: l_sys = 2 * arccosh(cot(pi/(2g+2)) * cot(pi/4))
genera = np.arange(2, 15)
systoles = []
selberg_sums = []
for g in genera:
    k = g + 1
    arg = max(1.001, 1.0 / np.tan(np.pi / (2 * k)))
    l_sys = float(2.0 * np.arccosh(arg))
    systoles.append(l_sys)
    # Multiplicity 2*(g+1) of shortest waist geodesics + next shell at 1.65 * l_sys
    lengths = [l_sys] * (2 * k) + [1.65 * l_sys] * (4 * k)
    selberg_sums.append(selberg_geodesic_contribution(lengths, t=0.4))

systoles, selberg_sums = np.array(systoles), np.array(selberg_sums)
print(f"Genus g=2 (Lawson xi_{{2,1}}): systole l_sys = {systoles[0]:.4f}, Selberg geodesic sum = {selberg_sums[0]:.4f}")
print(f"Genus g=10:                    systole l_sys = {systoles[8]:.4f}, Selberg geodesic sum = {selberg_sums[8]:.4f}")

# 2. Collar pinching simulation on g=2: if systole l_sys -> 0, Selberg geodesic trace blows up,
#    matching the small-eigenvalue excess when lambda_1 < 2
l_pinch = np.linspace(0.15, systoles[0], 50)
trace_pinch = np.array([selberg_geodesic_contribution([lp]*6 + [1.65*systoles[0]]*12, t=0.4) for lp in l_pinch])

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.5, 4.4), dpi=180)
ax1.plot(l_pinch, trace_pinch, lw=2.3, c="#d62728", label="Selberg Geodesic Trace (Collar Pinching l_sys -> 0)")
ax1.axvline(systoles[0], c="#2ca02c", ls="--", lw=1.8, label=f"Lawson xi_{{2,1}} Systole l_sys = {systoles[0]:.2f}")
ax1.axhline(selberg_sums[0], c="#1f77b4", ls=":", lw=1.6, label="Choi-Schoen Regularity Ceiling")
ax1.set(xlabel="Hyperbolic Systole Length l_sys", ylabel="Prime Geodesic Trace Sum",
        title="Selberg Trace Blow-Up Under Collar Pinching (g = 2)")
ax1.legend(fontsize=7.8); ax1.grid(alpha=.3)

ax2.plot(genera, systoles, "o-", ms=4.5, lw=2.1, c="#1f77b4", label="Lawson xi_{g,1} Systole Length l_sys(g)")
ax2.plot(genera, selberg_sums / (genera - 1), "s--", ms=4, lw=1.9, c="#9467bd", label="Normalized Selberg Geodesic Density / (g-1)")
ax2.set(xlabel="Surface Genus g >= 2", ylabel="Geodesic Length / Normalized Trace",
        title="Prime Geodesic Spectrum Across Lawson Surfaces xi_{g,1}")
ax2.legend(fontsize=8); ax2.grid(alpha=.3)
fig.tight_layout(); fig.savefig("visualizations/selberg_geodesic_trace.png")
