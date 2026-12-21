"""Richardson extrapolation / error control for results_lawson/lawson_convergence.json.

Choe-Soret: lambda_1(xi_{m,k}) = 2 exactly, so the FEM error e(h) = lambda_1(h) - 2 is known.
For each (m,k) we estimate the observed order p from successive refinements, fit
lambda(h) = L + a h^p by least squares on the finest 4 meshes, and report |L - 2|.
"""
import json, os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
d = json.load(open(os.path.join(ROOT, "results_lawson", "lawson_convergence.json")))
groups = {}
for r in d:
    groups.setdefault((r["m"], r["k"]), []).append((r["h"], r["lambda1"]))
out, fig = [], plt.figure(figsize=(6, 4.5))
for (m, k), rows in sorted(groups.items()):
    h, lam = map(np.array, zip(*sorted(rows, reverse=True)))
    e = lam - 2.0
    p_obs = np.log(np.abs(e[:-1] / e[1:])) / np.log(h[:-1] / h[1:])
    # fit L + a h^p on finest 4 meshes, scan p
    best = None
    for p in np.linspace(1.0, 3.0, 201):
        A = np.vstack([np.ones(4), h[-4:] ** p]).T
        c, res, *_ = np.linalg.lstsq(A, lam[-4:], rcond=None)
        r2 = float(np.sum((A @ c - lam[-4:]) ** 2))
        if best is None or r2 < best[0]:
            best = (r2, p, c[0])
    # classical 3-point Richardson with p=2 on the two finest
    rich2 = (lam[-1] * h[-2] ** 2 - lam[-2] * h[-1] ** 2) / (h[-2] ** 2 - h[-1] ** 2)
    out.append(dict(m=m, k=k, p_obs=[round(float(x), 3) for x in p_obs],
                    fit_p=round(float(best[1]), 3), fit_L=float(best[2]),
                    rich_p2=float(rich2), finest_err=float(e[-1])))
    plt.loglog(h, np.abs(e), "o-", label=f"xi({m},{k})")
plt.loglog([0.02, 0.1], [2e-4, 5e-3], "k--", label="slope 2")
plt.xlabel("mesh size h"); plt.ylabel("|lambda_1(h) - 2|"); plt.legend(fontsize=7)
plt.title("Lawson P1-FEM: lambda_1 error vs h (exact value 2)")
plt.tight_layout()
os.makedirs(os.path.join(ROOT, "visuals_lawson"), exist_ok=True)
plt.savefig(os.path.join(ROOT, "visuals_lawson", "lawson_richardson.png"), dpi=120)
json.dump(out, open(os.path.join(ROOT, "results_lawson", "lawson_richardson.json"), "w"),
          indent=1)
for o in out:
    print(o["m"], o["k"], o["p_obs"], o["fit_p"], f"{o['fit_L']-2:+.2e}",
          f"{o['rich_p2']-2:+.2e}", f"{o['finest_err']:+.2e}")
