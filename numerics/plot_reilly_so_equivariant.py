"""4K figures for the Reilly / SO(n+2) diagnostics (reads the jsonl from the attack script)."""
import json
import shutil
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib import cm

ROOT = Path(__file__).resolve().parents[1]
import sys
sys.path.insert(0, str(ROOT / "numerics"))
from reilly_so_equivariant_attack import clifford_spectrum

rows = [json.loads(l) for l in open(ROOT / "benchmarks/reilly_so_equivariant_results.jsonl")]
cl = [r for r in rows if r["family"] == "clifford"]
W, H, DPI = 12.8, 7.2, 300  # 3840 x 2160


def save(fig, name):
    p = ROOT / "visuals" / name
    fig.savefig(p, dpi=DPI)
    shutil.copy(p, ROOT / "docs/figures" / name)
    plt.close(fig)


fig, ax = plt.subplots(2, 2, figsize=(W, H), layout="constrained")
ns = np.arange(2, 11)
a = ax[0, 0]
a.fill_between(ns, ns / 2, ns, color="0.85", label="open gap [n/2, n]")
a.plot(ns, ns / 2, "--", c="0.4", label="Choi–Wang n/2")
a.plot(ns, ns, c="k", label="upper bound n")
a.scatter([r["n"] for r in cl], [r["lambda1"] for r in cl], c="C0", zorder=3, label="Clifford λ₁ (computed)")
iso = [r for r in rows if r["family"] == "isoparametric"]
a.scatter([r["n"] for r in iso if r["n"] <= 10], [r["lambda1"] for r in iso if r["n"] <= 10],
          marker="s", facecolors="none", edgecolors="C3", label="isoparametric (literature)")
a.set(title="A  λ₁ in the [n/2, n] gap", xlabel="n", ylabel="λ₁"); a.legend(fontsize=7)
a = ax[0, 1]
labels = [f"{r['n']},{r['k']}" for r in cl]
a.bar(labels, [r["w_k1"] for r in cl], color="C0", label="k = 1")
a.bar(labels, [r["w_k_ge2"] for r in cl], bottom=[r["w_k1"] for r in cl], color="C1", label="k ≥ 2")
a.set(title="B  SO(n+2) degree split of first eigenspace (Clifford)", xlabel="(n, k)", ylabel="fraction")
a.tick_params(axis="x", labelsize=6, rotation=90); a.legend(fontsize=7)
a = ax[1, 0]
a.scatter([r["II_coord_factor1"] for r in cl], [r["hess_uhat_sq"] for r in cl], c="C0", label="factor-1 coordinates")
a.scatter([r["II_coord_factor2"] for r in cl], [r["hess_uhat_sq"] for r in cl], c="C2", label="factor-2 coordinates")
a.axvline(0, c="0.6", lw=0.8)
a.set(title="C  ∫|Hess û|² vs ∫II(∇u,∇u) per coordinate (sum over coords = 0)",
      xlabel="∫ II(∇u, ∇u)", ylabel="∫ |Hess û|²"); a.legend(fontsize=7)
a = ax[1, 1]
for n in range(2, 11):
    k = n // 2
    sp_ = [s for s in clifford_spectrum(n, k, 4) if s[0] < 4 * n]
    a.scatter([n] * len(sp_), [s[0] / n for s in sp_], c=[s[1] + s[2] for s in sp_],
              cmap="viridis", vmin=0, vmax=6, s=14)
a.axhline(1, c="k", lw=0.8)
a.set(title="D  Clifford spectrum λ/n coloured by SO degree a+b (k = ⌊n/2⌋)", xlabel="n", ylabel="λ / n")
save(fig, "reilly_so_equivariant_spectral_bridge_4k.png")

# 3D: Clifford torus stereographically projected, coloured by d_nu(u_hat) for u = x1.
# For the linear extension u_hat = x1, d_nu u_hat = <e1, nu> with nu = (x1, x2, -x3, -x4).
t, p = np.meshgrid(np.linspace(0, 2 * np.pi, 400), np.linspace(0, 2 * np.pi, 400))
r = 1 / np.sqrt(2)
x1, x2, x3, x4 = r * np.cos(t), r * np.sin(t), r * np.cos(p), r * np.sin(p)
d = 1 - x4 + 1e-9
X, Y, Z = x1 / d, x2 / d, x3 / d
fig = plt.figure(figsize=(W, H), layout="constrained")
for i, (val, title) in enumerate([(x1, "∂_ν û for u = x₁ (Clifford torus)"),
                                  (np.sign(x1 * x3), "nodal domains of x₁x₃ (degree-2 sector)"),
                                  (x1**2 - x3**2, "SO(4) degree-2 flux density x₁² − x₃²")]):
    a = fig.add_subplot(1, 3, i + 1, projection="3d")
    c = (val - val.min()) / (np.ptp(val) + 1e-12)
    a.plot_surface(X, Y, Z, facecolors=cm.coolwarm(c), rstride=2, cstride=2, linewidth=0, antialiased=True)
    a.set_title(title, fontsize=9); a.set_axis_off(); a.set_box_aspect((1, 1, 0.6))
fig.suptitle("Stereographic Clifford torus (Lawson genus ≥ 2 surfaces not rendered: no mesh computed here)", fontsize=9)
save(fig, "so_n2_casimir_harmonic_extension_3d_4k.png")
print("ok")
