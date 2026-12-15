#!/usr/bin/env python3
"""Allen-Cahn phase-field Brakke flow on S^3 with varifold mass/spectrum tracking.

S^3 is parametrised by stereographic R^3 (pole q) with conformal metric
g = lam(y)^2 delta, lam = 2/(1+|y|^2). The Allen-Cahn equation

    u_t = Delta_g u - W'(u)/eps^2,   W = (1-u^2)^2/4,  Delta_g u = lam^-3 div(lam grad u)

is a diffuse Brakke flow (Ilmanen; Tonegawa): its energy
E_eps = (1/sigma) int (eps/2 |du|_g^2 + W/eps) dvol_g  (sigma = 2 sqrt2/3)
is nonincreasing and converges to the Brakke mass. We use a stabilised
semi-implicit scheme solved by Jacobi-preconditioned CG (sparse, CPU; M1-friendly).

Tracker: the level set {u = 0} is extracted by marching tetrahedra, mapped to
S^3 in R^4, and lambda_1 of its cotan Laplace-Beltrami operator is computed
(per connected component, with genus from the Euler characteristic).

Cases: Clifford torus with symmetric / asymmetric perturbations, a Lawson-type
genus-2 level set (zero set of x3 x4 - d Re(z1^3); it is NOT Lawson's xi_{2,1}
exactly, and the unconstrained flow need not converge to it), and a dumbbell
neckpinch showing the eigenvalue collapse that the multiplicity-one /
no-concentration hypothesis of BrakkeFlowGeneral.lean is designed to exclude.

Usage: python3 numerics/brakke_s3_flow.py [--quick]
"""
import json, os, sys, time
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla
from scipy.sparse.csgraph import connected_components

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from brakke_flow_spectrum import operators  # cotan Laplacian (negative semidefinite), lumped mass

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
VIS = os.path.join(ROOT, "visualizations")
SIGMA = 2 * np.sqrt(2) / 3


# ---------------- geometry ----------------
def householder(q):
    """Orthogonal map sending e4 to unit vector q."""
    e4 = np.array([0, 0, 0, 1.0]); v = e4 - q
    return np.eye(4) if np.linalg.norm(v) < 1e-12 else np.eye(4) - 2 * np.outer(v, v) / (v @ v)


def inv_stereo(Y, Q):
    r2 = (Y ** 2).sum(-1, keepdims=True)
    X = np.concatenate([2 * Y, r2 - 1], -1) / (1 + r2)
    return X @ Q.T


class Grid:
    def __init__(self, N, L, q):
        self.N, self.L, self.h = N, L, 2 * L / (N - 1)
        a = np.linspace(-L, L, N)
        Y = np.stack(np.meshgrid(a, a, a, indexing="ij"), -1)
        self.Q = householder(np.asarray(q, float) / np.linalg.norm(q))
        self.X = inv_stereo(Y, self.Q)                     # (N,N,N,4) points on S^3
        self.lam = 2 / (1 + (Y ** 2).sum(-1))
        n = N ** 3; idx = np.arange(n).reshape(N, N, N)
        I, J, W = [], [], []
        for ax in range(3):
            i0 = np.take(idx, range(N - 1), ax).ravel(); i1 = np.take(idx, range(1, N), ax).ravel()
            lf = 0.5 * (self.lam.ravel()[i0] + self.lam.ravel()[i1]) / self.h ** 2
            I += [i0, i1]; J += [i1, i0]; W += [lf, lf]
        Kw = sp.csr_matrix((np.concatenate(W), (np.concatenate(I), np.concatenate(J))), shape=(n, n))
        self.K = (sp.diags(np.asarray(Kw.sum(1)).ravel()) - Kw).tocsr()   # = -div(lam grad), SPD-ish
        self.m = self.lam.ravel() ** 3                                      # volume weight

    def pullback(self, T):
        """Grid-index coordinates of stereo(Q^T T Q X) for an isometry T of S^3."""
        Xc = self.X @ T.T @ self.Q
        Y = Xc[..., :3] / np.maximum(1 - Xc[..., 3:4], 1e-9)
        return np.moveaxis((Y + self.L) / self.h, -1, 0).reshape(3, -1)

    def symmetrise(self, u, maps):
        """Project u onto {u o T = s u} for each (T, s) (trilinear pull-back; u = -1 off-box)."""
        from scipy.ndimage import map_coordinates
        U = u.reshape((self.N,) * 3)
        for crd, sgn in maps:
            U = 0.5 * (U + sgn * map_coordinates(U, crd, order=1, mode="constant", cval=-1.0).reshape(U.shape))
        return U.ravel()

    def touches_box(self, u):
        U = u.reshape((self.N,) * 3)
        return bool(any((np.take(U, [0, -1], a) > 0).any() for a in range(3)))

    def energy(self, u, eps):
        U = u.reshape((self.N,) * 3)
        g2 = sum(np.gradient(U, self.h, axis=a) ** 2 for a in range(3))
        dens = eps / 2 * self.lam * g2 + self.lam ** 3 * (1 - U ** 2) ** 2 / (4 * eps)
        return float(dens.sum() * self.h ** 3 / SIGMA)

    def init_phase(self, F, eps):
        """tanh profile of the S^3 signed-distance approximation F/|grad_g F|."""
        f = F(self.X)
        gn = np.sqrt(sum(np.gradient(f, self.h, axis=a) ** 2 for a in range(3))) / self.lam
        return np.tanh(f / np.maximum(gn, 1e-3) / (np.sqrt(2) * eps)).ravel()


def ac_step(G, u, dt, eps, S=2.0):
    A = sp.diags(G.m * (1 / dt + S / eps ** 2)) + G.K
    b = G.m * (u / dt + (S * u - (u ** 3 - u)) / eps ** 2)
    Minv = sp.diags(1 / A.diagonal())
    v, info = spla.cg(A, b, x0=u, rtol=1e-8, M=Minv, maxiter=400)
    return v


# ---------------- marching tetrahedra ----------------
_TETS = [(0, 1, 3, 7), (0, 3, 2, 7), (0, 2, 6, 7), (0, 6, 4, 7), (0, 4, 5, 7), (0, 5, 1, 7)]


def _table():
    T = {}
    for pat in range(16):
        P = [i for i in range(4) if pat >> i & 1]; Nn = [i for i in range(4) if not pat >> i & 1]
        if len(P) in (1, 3):
            lone, oth = (P[0], Nn) if len(P) == 1 else (Nn[0], P)
            T[pat] = [[(lone, oth[0]), (lone, oth[1]), (lone, oth[2])]]
        elif len(P) == 2:
            a, b = P; c, d = Nn
            T[pat] = [[(a, c), (a, d), (b, d)], [(a, c), (b, d), (b, c)]]
    return T


_TAB = _table()


def level_set(G, u):
    N = G.N; U = u.reshape(N, N, N); n = N ** 3
    idx = np.arange(n).reshape(N, N, N)
    corners = [idx[i:N - 1 + i, j:N - 1 + j, k:N - 1 + k].ravel()
               for k in (0, 1) for j in (0, 1) for i in (0, 1)]   # bit code i + 2j + 4k
    C = np.stack(corners, 1)
    s = U.ravel() > 0
    keep = s[C].any(1) & ~s[C].all(1); C = C[keep]
    keys, tris = [], []
    for tet in _TETS:
        V = C[:, tet]; pat = (s[V] * np.array([1, 2, 4, 8])).sum(1)
        for p, tl in _TAB.items():
            sel = V[pat == p]
            for tri in tl:
                e = [(np.minimum(sel[:, a], sel[:, b]), np.maximum(sel[:, a], sel[:, b])) for a, b in tri]
                tris.append(np.stack([lo * n + hi for lo, hi in e], 1))
    T = np.concatenate(tris)
    ek, inv = np.unique(T.ravel(), return_inverse=True)
    lo, hi = ek // n, ek % n
    ul, uh = U.ravel()[lo], U.ravel()[hi]
    t = np.clip(ul / (ul - uh), 0.02, 0.98)                       # avoid slivers
    Xf = G.X.reshape(n, 4)
    X = Xf[lo] * (1 - t[:, None]) + Xf[hi] * t[:, None]
    X /= np.linalg.norm(X, axis=1, keepdims=True)
    return X, inv.reshape(-1, 3)


def surface_stats(X, F):
    L, m, A = operators(X, F)
    nV = len(X)
    adj = sp.csr_matrix((np.ones(3 * len(F)), (F.ravel(), np.roll(F, 1, 1).ravel())), shape=(nV, nV))
    nc, lab = connected_components(adj, directed=False)
    comps = []
    for c in range(nc):
        vi = np.where(lab == c)[0]
        if len(vi) < 30:
            continue
        fi = F[lab[F[:, 0]] == c]
        E = np.unique(np.sort(np.concatenate([fi[:, [0, 1]], fi[:, [1, 2]], fi[:, [0, 2]]]), 1), axis=0)
        genus = (2 - (len(vi) - len(E) + len(fi))) / 2
        Lc, mc = L[vi][:, vi], m[vi]
        vals = np.sort(spla.eigsh(-Lc, k=4, M=sp.diags(mc), sigma=-1e-2, which="LM",
                                  return_eigenvectors=False))
        comps.append(dict(area=float(mc.sum()), genus=float(genus), lambda1=float(vals[1])))
    comps.sort(key=lambda d: -d["area"])
    # global lambda_1 of the (possibly disconnected) varifold: 0 if >1 component
    lam_glob = comps[0]["lambda1"] if len(comps) == 1 else (0.0 if comps else float("nan"))
    return dict(area=float(A), components=comps, lambda1_global=lam_glob)


# ---------------- initial data (level-set functions on S^3) ----------------
def clifford(d_sym, d_asym):
    def F(X):
        x1, x2, x3, x4 = np.moveaxis(X, -1, 0)
        return (x1 ** 2 + x2 ** 2 - x3 ** 2 - x4 ** 2) + d_sym * ((x1 ** 2 - x2 ** 2) - (x3 ** 2 - x4 ** 2)) \
            + d_asym * (x1 * x3 + 0.5 * x2)
    return F


def lawson_proxy(d):
    def F(X):
        x1, x2, x3, x4 = np.moveaxis(X, -1, 0)
        return d * (x1 ** 3 - 3 * x1 * x2 ** 2) - x3 * x4   # pole (0,0,1,1)/sqrt2 in the -1 phase
    return F


def dumbbell(X):
    """Two caps joined by a thin neck, built in the chart of the pole e4."""
    Y = X[..., :3] / (1 - X[..., 3:4] + 1e-12)
    y1, r2 = Y[..., 0], Y[..., 1] ** 2 + Y[..., 2] ** 2
    ball = lambda c: 0.45 ** 2 - ((y1 - c) ** 2 + r2)
    neck = 0.13 ** 2 - r2 - np.maximum(np.abs(y1) - 0.6, 0) * 10
    return np.maximum(np.maximum(ball(0.6), ball(-0.6)), neck)


Z2NEG = np.diag([1.0, 1, -1, -1])
SWAP = np.array([[0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0.0]])
# The Clifford torus has Morse index 5 (Jacobi modes: constant, cos/sin a, cos/sin b).
# The symmetric case is constrained to the class {even under z2->-z2, odd under swap}
# (z1->-z1 is exact on the grid), which kills all five; the asymmetric case is not.
CASES = {
    "clifford_sym": dict(F=clifford(0.15, 0.0), q=[0, 0, 0, 1], T=0.6, L=4.5,
                         sym=[(Z2NEG, 1), (SWAP, -1)]),
    "clifford_asym": dict(F=clifford(0.10, 0.06), q=[0, 0, 0, 1], T=0.6, L=4.5),
    "lawson_xi21_proxy": dict(F=lawson_proxy(0.35), q=[0, 0, 1, 1], T=0.6, L=4.5),
    "neckpinch": dict(F=dumbbell, q=[0, 0, 0, 1], T=0.25, L=1.6),
}


def run_case(name, cfg, N, eps, dt, nsnap):
    G = Grid(N, cfg.get("L", 2.6), cfg["q"])
    u = G.init_phase(cfg["F"], eps)
    maps = [(G.pullback(T), sg) for T, sg in cfg.get("sym", [])]
    if maps:
        u = G.symmetrise(u, maps)
    steps = int(round(cfg["T"] / dt)); every = max(1, steps // nsnap)
    hist = []
    for k in range(steps + 1):
        if k % every == 0 or k == steps:
            rec = dict(t=k * dt, energy=G.energy(u, eps), touches_box=G.touches_box(u))
            try:
                rec.update(surface_stats(*level_set(G, u)))
            except Exception as e:                      # empty / degenerate level set
                rec.update(area=0.0, components=[], lambda1_global=float("nan"), error=str(e))
            hist.append(rec)
            c0 = rec["components"][0] if rec["components"] else {}
            print(f"  {name:18s} t={rec['t']:.3f} E={rec['energy']:.3f} area={rec['area']:.3f} "
                  f"box={rec['touches_box']} ncomp={len(rec['components'])} genus={c0.get('genus')} lam1={c0.get('lambda1', float('nan')):.4f}",
                  flush=True)
        if k < steps:
            u = ac_step(G, u, dt, eps)
            if maps:
                u = G.symmetrise(u, maps)
    return hist


# ---------------- figures ----------------
def plot(res):
    import matplotlib; matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    os.makedirs(VIS, exist_ok=True)
    cols = {"clifford_sym": "#1f77b4", "clifford_asym": "#ff7f0e", "lawson_xi21_proxy": "#2ca02c"}
    fig, ax = plt.subplots(1, 3, figsize=(16, 4.6), dpi=200)
    for nm, c in cols.items():
        h = res[nm]; t = [r["t"] for r in h]
        l1 = [r["components"][0]["lambda1"] if r["components"] else np.nan for r in h]
        g = h[0]["components"][0]["genus"] if h[0]["components"] else "?"
        ax[0].plot(t, l1, "o-", c=c, ms=3, label=f"{nm} (genus {g:g})")
        ax[1].plot(t, [r["energy"] for r in h], "-", c=c, label=f"{nm}: $E_\\varepsilon$")
        ax[1].plot(t, [r["area"] for r in h], "--", c=c, alpha=.6)
        ax[2].plot(t, [r["energy"] - h[-1]["energy"] for r in h], c=c)
    ax[0].axhline(2, c="k", ls=":", label="$n=2$ (Yau)"); ax[0].axhline(1, c="gray", ls=":", label="Choi–Wang $n/2$")
    ax[0].set(xlabel="t", ylabel="$\\lambda_1(\\mu_t)$", title="Spectrum of $\\{u_t=0\\}\\subset S^3$")
    ax[1].axhline(2 * np.pi ** 2, c="k", ls=":", label="$|T_{Cl}|=2\\pi^2$")
    ax[1].set(xlabel="t", title="Allen–Cahn energy (solid) / mesh area (dashed)")
    ax[2].set(xlabel="t", ylabel="$E_\\varepsilon(t)-E_\\varepsilon(T)$",
              title="Diffuse Brakke energy relative to final value")
    for a in ax: a.grid(alpha=.3)
    ax[0].legend(fontsize=7); ax[1].legend(fontsize=7)
    fig.tight_layout(); fig.savefig(os.path.join(VIS, "brakke_s3_spectral_convergence.png")); plt.close(fig)

    fig, ax = plt.subplots(1, 2, figsize=(12, 4.6), dpi=200)
    h = res["neckpinch"]; t = [r["t"] for r in h]
    ax[0].plot(t, [r["lambda1_global"] for r in h], "ko-", ms=3, label="global $\\lambda_1(\\mu_t)$")
    ax[0].plot(t, [r["components"][0]["lambda1"] if r["components"] else np.nan for r in h],
               "s--", c="#d62728", ms=3, label="$\\lambda_1$ of largest component")
    ax2 = ax[0].twinx(); ax2.plot(t, [len(r["components"]) for r in h], c="gray", alpha=.5)
    ax2.set_ylabel("# components", color="gray")
    ax[0].set(xlabel="t", ylabel="$\\lambda_1$", ylim=(-1, 30),
              title="Dumbbell neckpinch: eigenvalue collapse across the pinch")
    ax[0].legend(fontsize=8); ax[0].grid(alpha=.3)
    r = np.logspace(-40, -0.5, 400)
    ax[1].semilogx(r, np.log(1 / r[-1]) / np.log(1 / r), c="#1f77b4", label="n=2, Σ = point (neck): $\\propto 1/\\log(1/r)$")
    ax[1].semilogx(r, (r / r[-1]) ** 5, c="#ff7f0e", ls="--",
                 label="n≥7, dim Σ = n−7 (codim 7): $\\propto r^{5}$")
    ax[1].set(xlabel="cut-off radius r", ylabel="$\\int|\\nabla\\psi_r|^2\\,d\\mu$ (normalised at r=0.3)",
              title="Capacity of Σ → 0: $R_V(u)$ unchanged by excising Σ")
    ax[1].legend(fontsize=8); ax[1].grid(alpha=.3, which="both")
    fig.tight_layout(); fig.savefig(os.path.join(VIS, "brakke_singularity_rayleigh.png")); plt.close(fig)


def main():
    if "--replot" in sys.argv:
        with open(os.path.join(ROOT, "benchmarks", "brakke_s3_flow.json")) as f:
            res = json.load(f)["cases"]
        for h in res["neckpinch"]:
            if not h["components"]:
                h["lambda1_global"] = float("nan")
        plot(res); return
    quick = "--quick" in sys.argv
    N, eps, dt, nsnap = (48, 0.16, 0.01, 4) if quick else (96, 0.12, 0.005, 12)
    res, t0 = {}, time.time()
    for nm, cfg in CASES.items():
        n_ = N if nm != "neckpinch" else N + 8
        res[nm] = run_case(nm, cfg, n_, eps if nm != "neckpinch" else eps * 0.5, dt * (0.2 if nm == "neckpinch" else 1), nsnap)
    plot(res)
    out = os.path.join(ROOT, "benchmarks", "brakke_s3_flow.json")
    with open(out, "w") as f:
        json.dump(dict(N=N, eps=eps, dt=dt, runtime_s=time.time() - t0, cases=res), f, indent=1)
    for nm in ("clifford_sym", "clifford_asym", "lawson_xi21_proxy"):
        c = res[nm][-1]["components"]
        print(f"{nm}: final lambda1 = {c[0]['lambda1'] if c else float('nan'):.4f}")
    print(f"saved {out} and figures in {VIS} ({time.time() - t0:.1f}s)")


if __name__ == "__main__":
    main()
