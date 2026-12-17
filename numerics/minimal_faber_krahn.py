import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as spla, matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt
def cap_l1(r, k_curv=1.0, n=220):
    th = np.linspace(1e-5, r, n); h = th[1]-th[0]; w = np.sin(th) + (1-k_curv)*(th**3)/6; wm = 0.5*(w[:-1]+w[1:])
    d = np.zeros(n); d[:-1] += wm/h; d[1:] += wm/h; o = -wm/h
    return float(np.min(spla.eigsh(sp.diags([o[:-1], d[:-1], o[:-1]], [-1,0,1], format="csc"), k=2, M=sp.diags(w[:-1], format="csc"), sigma=-1e-3, which="LM", return_eigenvectors=False)))
rs = np.linspace(0.25, 2.35, 32); A = 2*np.pi*(1-np.cos(rs)); ls, lm = [cap_l1(r,1.0) for r in rs], [cap_l1(r,0.4) for r in rs]
print(f"Hemisphere (A=2pi) lambda1^D = {cap_l1(np.pi/2):.5f} | All A<2pi > 2: {all(l>2 for l,a in zip(ls,A) if a<2*np.pi)}")
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11, 4.2), dpi=180)
ax1.axvspan(0, 2*np.pi, color="g", alpha=.14, label="Area < 2pi => lambda1^D > 2"); ax1.axvline(2*np.pi, c="r", ls="--", label="Hemisphere (2pi, 2)")
ax1.plot(A, lm, "^-", c="purple", label="Minimal Disk (K < 1)"); ax1.plot(A, ls, "o-", label="Spherical Cap (K=1)"); ax1.plot(A, 4*np.pi/A, "--", label="4pi/Area")
ax1.set(xlabel="Disk Area", ylabel="Dirichlet lambda1^D", title="Minimal Surface Faber-Krahn"); ax1.set_ylim(0.5, 10); ax1.legend(fontsize=8); ax1.grid(alpha=.3)
k0 = np.linspace(0.35, 3.0, 60); ax2.plot(k0, 1/k0**2, lw=2, label="Max Area <= k0^-2"); ax2.axhline(2*np.pi, c="r", ls="--", label="2pi Cutoff")
ax2.set(xlabel="Threshold k0", ylabel="Area", title="Contractible Spike Exclusion"); ax2.set_ylim(0, 8.5); ax2.legend(fontsize=8); ax2.grid(alpha=.3)
fig.tight_layout(); fig.savefig("visualizations/minimal_faber_krahn.png")
