"""Microlocal covariance ratio on the Clifford torus (exact grid computation).

R(u) = sum_a <u, x_a^2 u> + (1/lam) sum_a <<grad x_a, grad u>^2>, u L2-normalised.
Since sum_a x_a^2 = 1 and sum_a <grad x_a, v>^2 = |v|^2 on S^3, R = 1 + 1 = 2 for
every eigenmode: there is no phase transition at lam = n. Lawson / isoparametric
surfaces are NOT computed here.
"""
import os
os.environ.setdefault("OMP_NUM_THREADS", "4")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "4")
import json
import numpy as np

N = 128
r = 1 / np.sqrt(2)
t = np.linspace(0, 2 * np.pi, N, endpoint=False)
T1, T2 = np.meshgrid(t, t, indexing="ij")
X = [r * np.cos(T1), r * np.sin(T1), r * np.cos(T2), r * np.sin(T2)]
# derivative of x_a in arclength coordinates s_i = r t_i
dX = [(-np.sin(T1), 0 * T1), (np.cos(T1), 0 * T1), (0 * T1, -np.sin(T2)), (0 * T1, np.cos(T2))]


def modes(kmax=8):
    out = []
    for p in range(kmax):
        for q in range(kmax):
            lam = 2 * (p * p + q * q)
            if lam == 0:
                continue
            for f in (np.cos, np.sin):
                out.append((lam, p, q, f))
    out.sort(key=lambda m: m[0])
    return out[:50]


rows = []
for k, (lam, p, q, f) in enumerate(modes()):
    ph = p * T1 + q * T2
    u = f(ph)
    norm = np.sqrt(np.mean(u * u))
    u = u / norm
    fp = np.cos(ph) if f is np.sin else -np.sin(ph)
    du = (p * fp / (r * norm), q * fp / (r * norm))
    pos = float(np.mean(sum(x * x for x in X) * u * u))
    grad = float(np.mean(sum((a * du[0] + b * du[1]) ** 2 for a, b in dX)))
    obs = np.cos(T1) ** 2  # QE observable
    qe = float(np.mean(obs * u * u)) - float(np.mean(obs))
    rows.append(dict(surface="clifford_T2", k=k + 1, lam=lam, pos=pos,
                     grad_over_lam=grad / lam, R_micro=pos + grad / lam, qe_dev=qe))

with open("benchmarks/microlocal_quantum_chaos_results.jsonl", "w") as fh:
    for row in rows:
        fh.write(json.dumps(row) + "\n")
Rs = np.array([x["R_micro"] for x in rows])
with open("results/microlocal_quantum_chaos_summary.md", "w") as fh:
    fh.write("# Microlocal covariance ratio (Clifford torus, 50 modes)\n\n"
             f"R_micro: min {Rs.min():.12f}, max {Rs.max():.12f}.\n\n"
             "R = 2 identically (pointwise identities on S^3), independent of lambda: the ratio\n"
             "carries no spectral information and shows no transition at lambda = 2.\n"
             "Lawson and isoparametric surfaces were not computed.\n")
print(Rs.min(), Rs.max())
