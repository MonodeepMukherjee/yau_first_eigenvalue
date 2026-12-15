#!/usr/bin/env python3
"""Discrete varifold mean curvature flow on S^3 with spectral tracking.

Surfaces are triangle meshes in R^4 constrained to S^3. The S^3 mean curvature
vector of a surface Sigma^2 in S^3 is H = Delta_Sigma X + 2X, so the flow is the
semi-implicit cotan scheme

    (M - dt L) X^{k+1} = M (1 + 2 dt) X^k,   then  X <- X/|X|,

(L = cotan Laplacian, M = lumped mass). Sparse, CPU-only (fast on Apple M1).
Along the flow we record mass |mu_t|, the Willmore term int |H|^2, a spherical
Gaussian (Huisken-type) density ratio, and lambda_1 of the discrete
Laplace-Beltrami operator. Stationary limits here are the Clifford torus and the
great sphere, both with lambda_1 = 2 = n.

Initial data are chosen inside the symmetry classes that kill the unstable
Jacobi modes, so the flow converges back to the minimal surface:
  * Clifford torus, normal perturbation eps*(cos 2a - cos 2b)
    (odd under the circle swap -> no constant mode; pi-periodic -> no eigen-2 modes)
  * bumpy great sphere, normal graph eps*x1*x2*x3 (odd under (x1,x4)->(-x1,-x4)).
Lawson xi_{g,1}, g>=2, and the Allen-Cahn phase-field variant are not included.
"""
import json, os, sys
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
VIS = os.path.join(ROOT, "visualizations")


# ---------------- meshes ----------------
def torus_mesh(N, eps):
    a, b = np.meshgrid(2 * np.pi * np.arange(N) / N, 2 * np.pi * np.arange(N) / N, indexing="ij")
    psi = np.pi / 4 + eps * (np.cos(2 * a) - np.cos(2 * b))
    X = np.stack([np.cos(psi) * np.cos(a), np.cos(psi) * np.sin(a),
                  np.sin(psi) * np.cos(b), np.sin(psi) * np.sin(b)], -1).reshape(-1, 4)
    idx = lambda i, j: (i % N) * N + (j % N)
    F = []
    for i in range(N):
        for j in range(N):
            F += [[idx(i, j), idx(i + 1, j), idx(i + 1, j + 1)], [idx(i, j), idx(i + 1, j + 1), idx(i, j + 1)]]
    return X, np.array(F)


def sphere_mesh(level, eps):
    t = (1 + 5 ** 0.5) / 2
    V = np.array([[-1, t, 0], [1, t, 0], [-1, -t, 0], [1, -t, 0], [0, -1, t], [0, 1, t], [0, -1, -t], [0, 1, -t],
                  [t, 0, -1], [t, 0, 1], [-t, 0, -1], [-t, 0, 1]], float)
    F = [[0, 11, 5], [0, 5, 1], [0, 1, 7], [0, 7, 10], [0, 10, 11], [1, 5, 9], [5, 11, 4], [11, 10, 2], [10, 7, 6],
         [7, 1, 8], [3, 9, 4], [3, 4, 2], [3, 2, 6], [3, 6, 8], [3, 8, 9], [4, 9, 5], [2, 4, 11], [6, 2, 10],
         [8, 6, 7], [9, 8, 1]]
    V = list(V / np.linalg.norm(V, axis=1)[:, None])
    for _ in range(level):
        cache, NF = {}, []
        def mid(i, j):
            k = (min(i, j), max(i, j))
            if k not in cache:
                m = V[i] + V[j]; V.append(m / np.linalg.norm(m)); cache[k] = len(V) - 1
            return cache[k]
        for a, b, c in F:
            ab, bc, ca = mid(a, b), mid(b, c), mid(c, a)
            NF += [[a, ab, ca], [b, bc, ab], [c, ca, bc], [ab, bc, ca]]
        F = NF
    V = np.array(V)
    u = eps * 6 * V[:, 0] * V[:, 1] * V[:, 2]
    X = np.c_[np.cos(u)[:, None] * V, np.sin(u)]
    return X, np.array(F)


# ---------------- discrete operators ----------------
def operators(X, F):
    n = len(X)
    I, J, W = [], [], []
    area = np.zeros(len(F))
    for k in range(3):
        i, j, o = F[:, k], F[:, (k + 1) % 3], F[:, (k + 2) % 3]
        u, v = X[i] - X[o], X[j] - X[o]
        uu, vv, uv = (u * u).sum(1), (v * v).sum(1), (u * v).sum(1)
        cr = np.sqrt(np.maximum(uu * vv - uv ** 2, 1e-30))
        cot = uv / cr
        I += [i, j]; J += [j, i]; W += [0.5 * cot, 0.5 * cot]
        if k == 0:
            area = 0.5 * cr
    I, J, W = np.concatenate(I), np.concatenate(J), np.concatenate(W)
    Lw = sp.csr_matrix((W, (I, J)), shape=(n, n))
    L = Lw - sp.diags(np.asarray(Lw.sum(1)).ravel())            # negative semidefinite
    m = np.bincount(F.ravel(), np.repeat(area / 3, 3), minlength=n)
    return L.tocsc(), m, area.sum()


def lambda1(L, m):
    vals = spla.eigsh(-L, k=3, M=sp.diags(m), sigma=-1e-3, which="LM", return_eigenvectors=False)
    vals = np.sort(vals)
    return float(vals[vals > 1e-6][0])


def huisken_density(X, m, x0, tau):
    """Spherical Gaussian density ratio int (4 pi tau)^-1 exp(-d^2/4tau) dmu."""
    d = np.arccos(np.clip(X @ x0, -1, 1))
    return float((m * np.exp(-d ** 2 / (4 * tau))).sum() / (4 * np.pi * tau))


# ---------------- flow ----------------
def flow(X, F, dt, steps, every, x0, T0):
    hist = []
    for k in range(steps + 1):
        L, m, A = operators(X, F)
        if k % every == 0:
            Hv = (L @ X) / m[:, None] + 2 * X
            Hv -= (Hv * X).sum(1, keepdims=True) * X            # tangent to S^3
            W = float((m * (Hv ** 2).sum(1)).sum())
            t = k * dt
            hist.append(dict(t=t, mass=A, willmore=W, lambda1=lambda1(L, m),
                             huisken=huisken_density(X, m, x0, T0 - t)))
        if k == steps:
            break
        Mx = sp.diags(m)
        X = spla.splu((Mx - dt * L).tocsc()).solve((1 + 2 * dt) * (m[:, None] * X))
        X /= np.linalg.norm(X, axis=1, keepdims=True)
    return hist


def run(quick=False):
    cases = {}
    N = 24 if quick else 64
    X, F = torus_mesh(N, 0.12)
    cases["perturbed Clifford torus"] = flow(X, F, 2e-3, 150 if quick else 600, 10, X[0].copy(), 2.0)
    X, F = sphere_mesh(2 if quick else 4, 0.25)
    cases["bumpy great sphere"] = flow(X, F, 2e-3, 150 if quick else 600, 10, X[0].copy(), 2.0)
    return cases


def plot(cases):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    os.makedirs(VIS, exist_ok=True)
    col = {"perturbed Clifford torus": "#2a6fdb", "bumpy great sphere": "#d9480f"}
    plt.rcParams.update({"font.size": 11, "axes.spines.top": False, "axes.spines.right": False})

    fig, ax = plt.subplots(figsize=(7, 4.2))
    for name, h in cases.items():
        ax.plot([r["t"] for r in h], [r["lambda1"] for r in h], color=col[name], lw=2, label=name)
    ax.axhline(2, color="0.4", ls="--", lw=1, label=r"$n=2$ (Yau / Takahashi)")
    ax.set_xlabel("flow time $t$"); ax.set_ylabel(r"$\lambda_1(\mu_t)$")
    ax.set_title(r"First eigenvalue along discrete Brakke flow in $S^3$")
    ax.legend(frameon=False); fig.tight_layout()
    fig.savefig(os.path.join(VIS, "brakke_lambda1_trajectory.png"), dpi=220); plt.close(fig)

    fig, axs = plt.subplots(1, 3, figsize=(13, 4))
    for name, h in cases.items():
        t = [r["t"] for r in h]
        axs[0].plot(t, [r["mass"] for r in h], color=col[name], lw=2, label=name)
        axs[1].semilogy(t, [max(r["willmore"], 1e-16) for r in h], color=col[name], lw=2)
        axs[2].plot([r["huisken"] for r in h], [r["lambda1"] for r in h], "o-", ms=3, color=col[name])
    axs[0].set(xlabel="$t$", ylabel=r"mass $|\mu_t|$", title="Varifold mass (Brakke: nonincreasing)")
    axs[1].set(xlabel="$t$", ylabel=r"$\int|H|^2\,d\mu_t$", title="Mass dissipation rate")
    axs[2].set(xlabel=r"Gaussian density $\Theta(\mu_t,X_0,t_0)$", ylabel=r"$\lambda_1$",
               title="Huisken density vs spectrum")
    axs[2].axhline(2, color="0.4", ls="--", lw=1)
    axs[0].legend(frameon=False, fontsize=9); fig.tight_layout()
    fig.savefig(os.path.join(VIS, "huisken_monotonicity_vs_spectrum.png"), dpi=220); plt.close(fig)


def summarize(cases):
    out = {}
    for name, h in cases.items():
        masses = np.array([r["mass"] for r in h])
        out[name] = dict(lambda1_initial=h[0]["lambda1"], lambda1_final=h[-1]["lambda1"],
                         mass_initial=masses[0], mass_final=masses[-1],
                         mass_monotone=bool(np.all(np.diff(masses) <= 1e-9)),
                         willmore_final=h[-1]["willmore"])
    return out


if __name__ == "__main__":
    quick = "--quick" in sys.argv
    cases = run(quick)
    plot(cases)
    s = summarize(cases)
    os.makedirs(os.path.join(ROOT, "benchmarks"), exist_ok=True)
    with open(os.path.join(ROOT, "benchmarks", "brakke_flow_spectrum.json"), "w") as f:
        json.dump(s, f, indent=2)
    print(json.dumps(s, indent=2))
