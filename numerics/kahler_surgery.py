import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as spla, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

def run(eps, n=56, steps=40):
    u = np.linspace(0, 2*np.pi, n, endpoint=False)
    U, V = np.meshgrid(u, u, indexing="ij")
    a = np.pi/4 + 0.35*eps*np.sin(2*U)/np.sqrt(1 + (eps*np.cos(2*U))**2)
    t = V + 0.25*eps*np.sin(2*U)
    x = np.stack([np.cos(a)*np.cos(U), np.cos(a)*np.sin(U), np.sin(a)*np.cos(t), np.sin(a)*np.sin(t)], -1)
    for _ in range(steps if eps > 0 else 0):
        lap = sum(np.roll(x, s, ax) for ax in (0, 1) for s in (-1, 1)) - 4*x
        x += 0.14*(lap - np.sum(lap*x, -1, keepdims=True)*x)
        x /= np.linalg.norm(x, -1, keepdims=True)
    du = 0.5*(np.linalg.norm(np.roll(x,-1,0)-x,-1) + np.linalg.norm(x-np.roll(x,1,0),-1))
    dv = 0.5*(np.linalg.norm(np.roll(x,-1,1)-x,-1) + np.linalg.norm(x-np.roll(x,1,1),-1))
    area = (du*dv).ravel() + 1e-12
    idx = (np.arange(n*n)).reshape(n, n)
    w = [(dv/(du+1e-12)).ravel(), (du/(dv+1e-12)).ravel()]
    nb = [np.roll(idx,-1,0).ravel(), np.roll(idx,1,0).ravel(), np.roll(idx,-1,1).ravel(), np.roll(idx,1,1).ravel()]
    c = idx.ravel()
    L = sp.coo_matrix((np.r_[2*w[0]+2*w[1], -w[0], -w[0], -w[1], -w[1]], (np.tile(c, 5), np.r_[c, nb])), shape=(n*n, n*n)).tocsc()
    ev = np.sort(spla.eigsh(L, k=5, M=sp.diags(area), sigma=-1e-3, which="LM", return_eigenvectors=False))
    nz = ev[ev > 1e-3]
    return float(nz[0]), float(nz[1]), float(area.sum())

eps_grid = np.linspace(0, 0.85, 9)
res = [run(e) for e in eps_grid]
for e, (l1, l2, ar) in zip(eps_grid, res):
    print(f"eps={e:.2f}: lambda1={l1:.4f}, lambda2={l2:.4f}, area={ar:.3f}")

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11, 4.3), dpi=180)
ax1.axhline(2.0, c="r", ls="--", label="Yau bound (2)")
ax1.plot(eps_grid, [r[0] for r in res], "o-", label="lambda_1")
ax1.plot(eps_grid, [r[1] for r in res], "s--", label="lambda_2")
ax1.set(xlabel="Surgery neck eps", ylabel="Eigenvalue", title="Kahler Surgery Spectrum"); ax1.legend(); ax1.grid(alpha=.3)
ax2.plot(eps_grid, [max(0, 2-r[0]) for r in res], "D-", c="purple", label="Neck loss max(0, 2-l1)")
ax2.plot(eps_grid, [abs(r[2]-2*np.pi**2) for r in res], "o--", c="brown", label="|Area - 2pi^2|")
ax2.set(xlabel="Surgery neck eps", ylabel="Defect", title="Gluing Defect vs Area"); ax2.legend(); ax2.grid(alpha=.3)
fig.tight_layout(); fig.savefig("visualizations/kahler_surgery_summary.png")
