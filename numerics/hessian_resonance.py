"""Two-sided Hessian (Reilly) attack on Yau's conjecture for minimal surfaces in S^3 (n = 2).

For a density phi on Sigma let f solve -Lap f = mu f on S^3 \\ Sigma with jump of normal
derivative phi, and u = f|Sigma = S_mu phi (single layer).  Adding Reilly's formula on the two
sides, the second-fundamental-form terms cancel, H = 0, and with W = <S_mu phi, phi>
    2 <L S_mu phi, phi> - n W = T + n mu (1 - mu/(n+1)) F,          L = -Lap_Sigma,
T = int |trace-free Hess f|^2, F = int f^2.  At the resonance mu = n+1 only the Hessian is left:
    T(phi) / W(phi) = 2 <L S phi, phi>/<S phi, phi> - n,   phi _|_ x_i.
kappa = inf T/W.  For an eigenfunction T/W = 2 lambda - n, so kappa > n (over phi _|_ 1, x_i)
forces lambda_1 = n with eigenspace exactly the coordinates.

Kernel of (-Lap - mu)^{-1} on S^3, nu = sqrt(1 + mu), rho = distance:
    G = sin(nu (pi - rho)) / (4 pi sin(nu pi) sin rho);
finite parts at the poles: (pi-rho) cos(rho)/(4 pi^2 sin rho) (mu=0, mod constants),
(pi-rho) cos(2 rho)/(4 pi^2 sin rho) (mu=3, mod linear functions).

Usage: python3 numerics/hessian_resonance.py   (one to two minutes on 4 cores)
"""
import os
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import json
import pathlib
import sys
import time
from multiprocessing import Pool

import numpy as np
from scipy.integrate import quad, solve_ivp
from scipy.linalg import eigh
from scipy.sparse import csr_matrix
from scipy.spatial import cKDTree

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import lawson_spectrum as L  # noqa: E402

OUT = ROOT / "results_hessian"
N = 2
MUS = [0.0, 0.5, 1.0, 1.5, 2.0, 2.5, 2.8]  # non-resonant sweep, phi _|_ 1
MUS2 = [-40.0, -20.0, -8.0, -3.0, 0.0, 1.5, 3.0, 4.5, 6.0, 7.0]  # phi _|_ 1, x_i


# --------------------------------------------------------------------------- kernel
def polar(d2):
    """(rho, sin rho) from squared chordal distance."""
    h = np.minimum(np.sqrt(d2) / 2, 1.0)
    return 2 * np.arcsin(h), np.maximum(2 * h * np.sqrt(1 - h * h), 1e-9)


def kernel(rs, mu):
    rho, s = rs
    if mu == 0:
        return (np.pi - rho) * np.cos(rho) / (4 * np.pi ** 2 * s)
    if mu == 3:
        return (np.pi - rho) * np.cos(2 * rho) / (4 * np.pi ** 2 * s)
    if mu < -1:
        a = np.sqrt(-1 - mu)
        return np.exp(-a * rho) * (1 - np.exp(-2 * a * (np.pi - rho))) / (
            4 * np.pi * (1 - np.exp(-2 * a * np.pi)) * s)
    nu = np.sqrt(1 + mu)
    return np.sin(nu * (np.pi - rho)) / (4 * np.pi * np.sin(nu * np.pi) * s)


# 6-point degree-4 rule on the triangle
_a, _b = 0.445948490915965, 0.091576213509771
_W = np.r_[np.full(3, 0.223381589678011), np.full(3, 0.109951743655322)]
_B = np.array([[_a, _a, 1 - 2 * _a], [_a, 1 - 2 * _a, _a], [1 - 2 * _a, _a, _a],
               [_b, _b, 1 - 2 * _b], [_b, 1 - 2 * _b, _b], [1 - 2 * _b, _b, _b]])


def _unit(Y):
    return Y / np.linalg.norm(Y, axis=-1, keepdims=True)


CHUNK = 8  # base vertices per block: memory of rows_at scales with this


def rows_at(base, X, T, area, mus):
    """Dense rows S_mu[base, :] in the P1 basis: 6-point rule, Duffy on incident triangles."""
    nv, nf = len(X), len(T)
    Q = _unit(np.einsum("qa,fad->fqd", _B, X[T])).reshape(-1, 4)
    wq = (area[:, None] * _W).ravel()
    P = csr_matrix((np.tile(_B, (nf, 1)).ravel() * np.repeat(wq, 3),
                    (np.repeat(np.arange(6 * nf), 3), np.repeat(T, 6, axis=0).ravel())),
                   shape=(6 * nf, nv))
    pos = -np.ones(nv, int)
    pos[base] = np.arange(len(base))
    out = [np.zeros((len(base), nv)) for _ in mus]
    inc = np.concatenate([np.c_[pos[T[:, c]], np.arange(nf)] for c in range(3)])
    inc = inc[inc[:, 0] >= 0]
    for i in range(0, len(base), CHUNK):
        j = min(len(base), i + CHUNK)
        rs = polar(np.maximum(2 - 2 * X[base[i:j]] @ Q.T, 1e-14))
        sel = inc[(inc[:, 0] >= i) & (inc[:, 0] < j)]
        for o, mu in zip(out, mus):
            G = kernel(rs, mu)
            for q in range(6):
                G[sel[:, 0] - i, sel[:, 1] * 6 + q] = 0.0
            o[i:j] = (P.T @ G.T).T
    gs, ws = np.polynomial.legendre.leggauss(5)
    gs, ws = (gs + 1) / 2, ws / 2
    for c in range(3):  # Duffy: y = p + s((1-t)(a-p) + t(b-p)), jacobian 2 A s
        f = np.where(pos[T[:, c]] >= 0)[0]
        p, a, b = T[f, c], T[f, (c + 1) % 3], T[f, (c + 2) % 3]
        for s, w1 in zip(gs, ws):
            for t, w2 in zip(gs, ws):
                Y = (1 - s) * X[p] + s * ((1 - t) * X[a] + t * X[b])
                rs = polar(((X[p] - _unit(Y)) ** 2).sum(1))
                for o, mu in zip(out, mus):
                    g = kernel(rs, mu) * 2 * area[f] * s * w1 * w2
                    for v, h in ((p, 1 - s), (a, s * (1 - t)), (b, s * t)):
                        np.add.at(o, (pos[p], v), g * h)
    return out


def single_layer(X, T, area, U, mus, base, perms):
    """S_mu U at all vertices.  S commutes with isometries g of the surface, so
    (S U)(g p) = sum_q S[p, q] U(g q): only the rows of one tile are integrated."""
    R = rows_at(base, X, T, area, mus)
    out = [np.empty_like(U) for _ in mus]
    for pm in perms:
        Ug = U[pm]
        for o, r in zip(out, R):
            o[pm[base]] = r @ Ug
    return out


# --------------------------------------------------------------------------- surfaces
def lawson_mesh(m, k, n):
    s = L.assemble(L.solve_quad(m, k, n))
    X, G = s["X"], s["G"]
    seen, perms, base, tree = np.zeros(len(X), bool), [], np.unique(s["base_idx"]), cKDTree(X)
    for g in G:
        pm = tree.query(X @ g.T)[1]
        if not seen[pm[base]].all():
            perms.append(pm)
            seen[pm[base]] = True
    return X, s["T"], base, perms


def tau_mesh(m, k, nx, ny):
    """Immersed (not embedded) Lawson torus tau_{m,k}, m and k odd: x in [0,2pi), y in [0,pi)."""
    i, j = np.meshgrid(np.arange(nx), np.arange(ny), indexing="ij")
    x, y = 2 * np.pi * i.ravel() / nx, np.pi * j.ravel() / ny
    X = np.c_[np.cos(m * x) * np.cos(y), np.sin(m * x) * np.cos(y),
              np.cos(k * x) * np.sin(y), np.sin(k * x) * np.sin(y)]

    def nd(a, b):  # (x, y + pi) ~ (x + pi, y)
        return ((a + (b // ny) * (nx // 2)) % nx) * ny + b % ny
    a, b = i.ravel(), j.ravel()
    p, q, r, s = nd(a, b), nd(a + 1, b), nd(a + 1, b + 1), nd(a, b + 1)
    perms = [nd(a + c, b) for c in range(nx)]  # x-translations are isometries
    return X, np.vstack([np.c_[p, q, r], np.c_[p, r, s]]), np.arange(ny), perms


def kappa(lam, S, idx):
    """min over span(idx) of 2<LS phi,phi>/<S phi,phi> - n; also the minimiser."""
    lam, S = lam[idx], S[np.ix_(idx, idx)]
    A = (lam[:, None] + lam[None]) * S
    w, V = eigh(A, S)
    return w - N, V


def study(job):
    name, kind, p, K, sweep = job
    t0 = time.time()
    X, T, base, perms = lawson_mesh(*p) if kind == "xi" else tau_mesh(*p)
    F = L.fem(X, T)
    lam, U = L.lowest(F["K"], F["M"], K + 1)
    ov = L.coord_overlap(X[:, np.ptp(X, axis=0) > 1e-6], F["M"], U)
    nc = 3 if np.ptp(X, axis=0).min() < 1e-6 else 4
    coord = np.sort(np.argsort(-ov)[:nc])
    rest = np.setdiff1d(np.arange(1, K + 1), coord)
    mus = [0.0, 3.0] + (sorted(set(MUS + MUS2) - {0.0, 3.0}) if sweep else [])
    SU = single_layer(X, T, F["A"], U, mus, base, perms)
    MU = F["M"] @ U
    Sh, asym = [], []
    for V in SU:
        G = MU.T @ V
        asym.append(float(np.abs(G - G.T).max() / np.abs(G).max()))
        Sh.append((G + G.T) / 2)
    S0, S3 = Sh[:2]
    allx = np.arange(1, K + 1)
    k0 = kappa(lam, S0, allx)[0]
    w3, V3 = kappa(lam, S3, rest)
    # rigidity defect: does S_0 map coordinates into the eigenspace E_n ?
    defect = np.linalg.norm(S0[np.ix_(rest, coord)]) / np.linalg.norm(S0[np.ix_(coord, coord)])
    conv = {int(q): float(kappa(lam, S3, rest[rest <= q])[0][0])
            for q in (10, 20, 30, 45, 60, 80, 100, 120, 160, 200) if q <= K and (rest <= q).any()}
    rec = dict(name=name, kind=kind, params=list(p), V=len(X), K=K, area=F["area"],
               eigenvalues=lam[:30].tolist(), coord_idx=coord.tolist(),
               coord_eigs=lam[coord].tolist(), lam_next=float(lam[rest].min()),
               kappa0=float(k0[0]), kappa_res=float(w3[0]), kappa_res_spectrum=w3[:12].tolist(),
               ceiling=float(2 * lam[rest].min() - N), coord_defect=float(defect),
               minS_res=float(np.linalg.eigvalsh(S3[np.ix_(rest, rest)])[0]),
               conv=conv, asym=max(asym[:2]))
    if sweep:
        by = dict(zip(mus, Sh))
        rec["mu_sweep"] = {str(mu): float(kappa(lam, by[mu], allx)[0][0]) for mu in MUS}
        rec["mu_sweep_perp"] = {str(mu): float(kappa(lam, by[mu], rest)[0][0]) for mu in MUS2}
    if name == "xi_1_1":
        rec["S_diag"] = dict(mu0=np.diag(S0)[1:9].tolist(), mu3=np.diag(S3)[5:13].tolist())
    rec["seconds"] = round(time.time() - t0, 1)
    np.savez_compressed(OUT / f"{name}_{p[2]}.npz", X=X, T=T, U=U[:, :40], lam=lam, S3=S3,
                        S0=S0, coord=coord, rest=rest, w3=w3, minimiser=U[:, rest] @ V3[:, 0])
    return rec


# --------------------------------------------------------------------------- closed-form check
def clifford_mode(j, l, mu):
    """Solve -Lap f = mu f in both solid tori with trace e^{i(j a + l b)} on the Clifford torus;
    returns per side E, F, |Hess|^2, |trace-free Hess|^2, flux, int A(grad u, grad u), all by
    quadrature and per unit torus area (metric dr^2 + cos^2 r da^2 + sin^2 r db^2)."""
    sides = []
    for a, b in ((j, l), (l, j)):  # second side: exchange the circles
        r0, R = 1e-4, np.pi / 4
        c2 = (a * a - mu + b * (2 * b + 1) / 3 * 0 + b) / (4 * b + 4)  # crude series, r0 tiny

        def rhs(r, y):
            g, h = y
            return [h, -(1 / np.tan(r) - np.tan(r)) * h
                    + (a * a / np.cos(r) ** 2 + b * b / np.sin(r) ** 2 - mu) * g]
        sol = solve_ivp(rhs, (r0, R), [r0 ** b * (1 + c2 * r0 ** 2),
                                       b * r0 ** (b - 1) if b else 2 * c2 * r0],
                        rtol=1e-11, atol=1e-14, dense_output=True, method="DOP853")
        gR = sol.y[0, -1]

        def dens(r):
            g, h = sol.sol(r) / gR
            c, s, t = np.cos(r), np.sin(r), np.tan(r)
            g2 = rhs(r, (g, h))[1]
            H = (g2, -a * a * g / c ** 2 - t * h, -b * b * g / s ** 2 + h / t)
            off = (a * (h + t * g) / c, b * (h - g / t) / s, a * b * g / (c * s))
            hs = sum(x * x for x in H) + 2 * sum(x * x for x in off)
            v = 2 * c * s
            return np.array([h * h + (a * a / c ** 2 + b * b / s ** 2) * g * g, g * g, hs,
                             hs - mu ** 2 * g * g / 3]) * v
        E, F, D, T = [quad(lambda r: dens(r)[i], r0, R, epsabs=1e-10, limit=200)[0]
                      for i in range(4)]
        # outward normal d/dr: principal curvatures of r = pi/4 are -tan, +cot = -1, +1
        sides.append(dict(E=E, F=F, D=D, T=T, flux=sol.y[1, -1] / gR,
                          B=2.0 * (b * b - a * a)))
    return sides


def closed_form():
    rows = []
    for mu in (0.0, 1.5, 3.0):
        for j, l in ((1, 0), (0, 1), (1, 1), (2, 0), (2, 1), (3, 1), (2, 2)):
            if mu == 3.0 and j + l == 1:
                continue  # resonance: coordinates
            lam = 2.0 * (j * j + l * l)
            s = clifford_mode(j, l, mu)
            W, T, F = (sum(x[q] for x in s) for q in ("flux", "T", "F"))
            r1 = [2 * lam * x["flux"] - (mu ** 2 * x["F"] * -1 + x["D"] + N * x["E"] + x["B"])
                  for x in s]
            r2 = (2 * lam - N) * W - T - N * mu * (1 - mu / 3) * F
            rows.append(dict(mu=mu, j=j, l=l, lam=lam, W=W, T=T, one_sided_residual=r1,
                             two_sided_residual=r2, S_exact=1 / W,
                             one_sided_quotient=[x["D"] / x["E"] for x in s],
                             two_sided_quotient=(T + N * mu * (1 - mu / 3) * F) / W))
    return rows


SWEEP = {(1, 2), (1, 5), (2, 2), (1, 9), (1, 15), (1, 24)}
JOBS = ([("equator", "xi", (0, 1, 16), 60, False), ("xi_1_1", "xi", (1, 1, 8), 80, False),
         ("xi_1_1", "xi", (1, 1, 16), 80, False)]
        + [(f"xi_{m}_{k}", "xi", (m, k, n), 160, n == 8 and (m, k) in SWEEP)
           for m, k, ns in ((1, 2, (8, 16)), (1, 3, (8, 16)), (1, 4, (12,)), (1, 5, (8, 16)),
                            (1, 7, (12,)), (1, 9, (8, 12)), (1, 11, (8,)), (1, 13, (8, 12)),
                            (1, 15, (8, 12)), (1, 17, (8, 12)), (1, 19, (8, 12)), (1, 24, (8,)),
                            (2, 2, (8, 12)), (2, 3, (12,)), (3, 3, (8, 12)), (2, 5, (12,)),
                            (3, 4, (8,)), (4, 4, (8,)), (2, 8, (8,)), (3, 7, (8,)))
           for n in ns]
        + [(f"tau_{m}_{k}", "tau", (m, k, nx, ny), 120, False)
           for m, k, nx, ny in ((3, 1, 120, 40), (5, 1, 180, 32), (5, 3, 180, 32))])

if __name__ == "__main__":
    OUT.mkdir(exist_ok=True)
    t0 = time.time()
    cf = closed_form()
    for r in cf:
        print(f"mu={r['mu']} ({r['j']},{r['l']}) one-sided res "
              f"{max(map(abs, r['one_sided_residual'])):.1e} two-sided {r['two_sided_residual']:.1e}"
              f" quotient {r['two_sided_quotient']:.5f} = 2lam-2 = {2 * r['lam'] - 2}"
              f"  D/E per side {np.round(r['one_sided_quotient'], 4)}")
    jobs = sorted(JOBS, key=lambda j: -np.prod(j[2]) * (5 if j[4] else 1))
    with Pool(4) as pool:
        recs = list(pool.imap_unordered(study, jobs))
    recs.sort(key=lambda r: [(j[0], j[2]) for j in JOBS].index((r["name"], tuple(r["params"]))))
    for r in recs:
        print(f"{r['name']:8s} {str(r['params']):18s} V={r['V']:5d} l1={r['eigenvalues'][1]:.4f} "
              f"next={r['lam_next']:.4f} k0={r['kappa0']:.4f} k_res={r['kappa_res']:.4f} "
              f"ceil={r['ceiling']:.4f} defect={r['coord_defect']:.4f} minS={r['minS_res']:.4f} "
              f"asym={r['asym']:.1e} {r['seconds']}s\n   conv {r['conv']} {r.get('mu_sweep', '')}"
              f"{r.get('mu_sweep_perp', '')}")
    (OUT / "hessian_resonance.json").write_text(json.dumps(
        dict(n=N, closed_form=cf, surfaces=recs), indent=1))
    print("total", round(time.time() - t0, 1), "s")
