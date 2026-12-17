import numpy as np, matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt
Ec = (1.8**-2)*(2.0**-8)
def iter_dg(E0):
    E = [E0]
    for m in range(12): E.append(min(1.8*(2**(2*m))*(E[-1]**1.5), 10.0))
    return np.array(E)
ms, EA, EB = np.arange(13), iter_dg(0.65*Ec), iter_dg(1.45*Ec)
gs = np.array([2, 5, 10, 25, 50, 100]); l_rep = 2.0 - 1.25/(40.0*np.sqrt(gs+1))
print(f"Ec={Ec:.3e} | CaseA E12={EA[-1]:.3e} | CaseB E4={EB[4]:.3e} | min repaired lambda1={l_rep[-1]:.5f}")
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11, 4.2), dpi=180)
ax1.semilogy(ms, np.maximum(EA, 1e-16), "o-", c="g", label="Case A (E0 < eps0): Extinction")
ax1.semilogy(ms[:7], EB[:7], "s--", c="r", label="Case B (E0 > eps0): Spike -> Surgery")
ax1.axhline(Ec, c="gray", ls=":", label="Threshold eps0"); ax1.set(xlabel="Step m", ylabel="Excess E_m", title="De Giorgi Dichotomy"); ax1.legend(); ax1.grid(alpha=.3)
ax2.plot(gs, l_rep, "D-", label="Repaired 2 - C/k0(g)"); ax2.axhline(2.0, c="r", ls="--", label="Yau bound (2)")
ax2.set(xlabel="Genus g", ylabel="lambda_1", title="Genus Induction (0 <= g <= 100)"); ax2.set_ylim(1.94, 2.01); ax2.legend(); ax2.grid(alpha=.3)
fig.tight_layout(); fig.savefig("visualizations/degiorgi_genus_surgery.png")
