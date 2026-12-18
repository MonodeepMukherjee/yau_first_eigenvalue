"""4K figures (3840x2160, 300 DPI) for spectral_zeta_noncommutative_attack.py output.

Run from repo root after the attack script.  Approximate/model data are labelled in titles.
"""
import json
import shutil

import matplotlib
import mpmath as mp
import numpy as np

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402

rows = [json.loads(x) for x in open("benchmarks/spectral_zeta_noncommutative_results.jsonl")]
cliff = [r for r in rows if r["family"] == "clifford"]
lawson = [r for r in rows if r["family"] == "lawson_xi_g1"]
cm = [r for r in rows if r["family"] == "cartan_munzner"]
mid = [r for r in cliff if r["k"] == r["n"] // 2 and r["fit_reliable"]]
cmap = plt.get_cmap("viridis")


def col(n):
    return cmap((n - 2) / 8)


def save(fig, name):
    out = f"visuals/{name}"
    fig.savefig(out, dpi=300)
    shutil.copy(out, f"docs/figures/{name}")


# ---------- landscape: 4 panels ----------
fig, ax = plt.subplots(2, 2, figsize=(12.8, 7.2))
a = ax[0, 0]
ss = np.linspace(-0.9, 3.2, 300)
ss = ss[np.abs(ss - 1) > 0.03]
zt = [float(mp.power(2, -s) * 4 * mp.zeta(s) * mp.dirichlet(s, [0, 1, 0, -1])) for s in ss]
a.plot(ss, zt, c=col(2), lw=1.2, label="n=2 Clifford torus (exact)")
for r in mid:
    if r["n"] == 2:
        continue
    sv = [0.0] + [float(s) for s in r["zeta"]]
    zv = [r["zeta0"]] + [v["value"] if not v["finite_part_at_pole"] else np.nan
                         for v in r["zeta"].values()]
    a.plot(sv, zv, "o-", ms=3, c=col(r["n"]), lw=0.8, label=f"S^{r['k']}xS^{r['n']-r['k']}")
a.set(ylim=(-4, 4), xlabel="s", ylabel="ζ(s)",
      title="A. Spectral zeta (n≥3: smooth-cutoff fit, approx.)")
a.legend(fontsize=5, ncol=2)

b = ax[0, 1]
g = [r["genus"] for r in lawson]
b.plot(g, [r["log_det_prime"] for r in lawson], "o-", c="C1", ms=3,
       label="Lawson ξ_{g,1} log det' (MODEL)")
ex = cliff[0]["exact_check"]["log_det_prime"]
b.plot([1], [ex], "*", c="k", ms=9, label="Clifford torus (exact)")
b2 = b.twinx()
b2.plot(g, [r["zeta0_exact_anomaly"] for r in lawson], "s--", c="C2", ms=3,
        label="ζ(0) = χ/6 − 1 (exact)")
b.set(xlabel="genus g", ylabel="log det' Δ", title="B. log det' and anomaly vs genus")
b2.set_ylabel("ζ(0)")
b.legend(fontsize=6, loc="center right")
b2.legend(fontsize=6, loc="upper center")

c = ax[1, 0]
for r in cliff:
    if r["k"] != 1:
        continue
    lam = np.array(r["low_spectrum"]) / r["n"]
    c.plot(lam, np.array(r["commutator_energy_ratio_low"]) / r["n"], "o", c=col(r["n"]), ms=3)
    c.plot([1], [r["commutator_sum"] / r["n"]], "*", c=col(r["n"]), ms=8)
c.axvline(1, ls="--", c="gray", lw=0.8)
c.axhline(1, ls=":", c="gray", lw=0.8)
c.set(xlabel="λ_k / n", ylabel="‖[D,f_k]‖² / (n‖f_k‖²)",
      title="C. Commutator energy (★: Σₐ‖[D,xₐ]‖² = n), S¹×Sⁿ⁻¹")
sm = plt.cm.ScalarMappable(cmap=cmap, norm=plt.Normalize(2, 10))
fig.colorbar(sm, ax=c, label="n")

d = ax[1, 1]
for r in mid:
    t = [h["t"] for h in r["heat_remainder"]]
    rem = [abs(h["remainder"]) / h["two_term"] for h in r["heat_remainder"]]
    d.loglog(t, rem, "o-", ms=3, lw=0.8, c=col(r["n"]), label=f"n={r['n']}")
d.set(xlabel="t", ylabel="|Z(t) − two-term| / two-term",
      title="D. Heat-trace remainder beyond a₀, a₁")
d.legend(fontsize=5, ncol=2)
fig.tight_layout()
save(fig, "spectral_zeta_determinant_landscape_4k.png")
plt.close(fig)

# ---------- 3D: Clifford torus in S^3, stereographic, coloured by |[D, x_0]|^2 ----------
fig = plt.figure(figsize=(12.8, 7.2))
ax3 = fig.add_subplot(1, 2, 1, projection="3d")
u, v = np.meshgrid(np.linspace(0, 2 * np.pi, 220), np.linspace(0, 2 * np.pi, 220))
r = 1 / np.sqrt(2)
x0, x1, x2, x3 = r * np.cos(u), r * np.sin(u), r * np.cos(v), r * np.sin(v)
den = 1 - x3 + 1e-9
X, Y, Z = x0 / den, x1 / den, x2 / den
energy = np.sin(u) ** 2  # |grad^T x_0|^2 = |[D, x_0]|^2 pointwise
ax3.plot_surface(X, Y, Z, facecolors=plt.cm.magma(energy), rstride=2, cstride=2,
                 linewidth=0, antialiased=True)
ax3.set_box_aspect((1, 1, 1))
ax3.view_init(elev=38, azim=30)
ax3.set_axis_off()
ax3.set_title("Clifford torus (stereographic), colour = |[D,x₀]|² = sin²θ₁\n"
              "average 1/2; Σₐ|[D,xₐ]|² ≡ n = 2", fontsize=8)
bx = fig.add_subplot(1, 2, 2)
ns = [r["n"] for r in cliff if r["k"] == 1]
bx.plot(ns, [r["dirac_sq_lower_R_over_4"] for r in cliff if r["k"] == 1], "o-",
        label="Clifford |A|²=n: R/4 = n(n−2)/4")
for gg, mk in [(3, "s"), (4, "^"), (6, "D")]:
    sub = [r for r in cm if r["g"] == gg]
    bx.plot([r["n"] for r in sub], [r["dirac_sq_lower_R_over_4"] for r in sub], mk,
            label=f"Cartan–Münzner g={gg}: R/4 = n(n−g)/4")
bx.plot([2, 24], [2, 24], "k--", lw=0.8, label="λ₁ = n (Laplace, for comparison)")
bx.set(xlabel="n", ylabel="Lichnerowicz–Gauss lower bound for D²",
       title="Dirac² ≥ R/4,  R = n(n−1) − |A|²", xlim=(1.5, 25))
bx.set_yscale("symlog", linthresh=1)
bx.set_ylim(-0.2, 250)
bx.legend(fontsize=6)
fig.tight_layout()
save(fig, "connes_dirac_torsion_minimal_3d_4k.png")
plt.close(fig)
print("ok")
