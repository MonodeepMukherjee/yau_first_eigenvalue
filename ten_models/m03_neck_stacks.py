"""Model 3.  Stacks of k sheets over a minimal surface S0, joined by many small necks.

Many small catenoidal necks between consecutive sheets act as a conductance density C_i(x) >= 0.
With heights phi_1 > ... > phi_k (embedded = ordered) and V = |A|^2 + n, force balance reads
        -Lap phi_i + (L_C phi)_i = V phi_i,        L_C = weighted path-graph Laplacian,
and the Laplace spectrum of the stack is that of  -Lap + L_C  on k-tuples of functions.  The same
conductances appear twice, so the height is itself a (Schroedinger) eigenfunction.
Theorem: an eigenvalue of the stack is an eigenvalue of S0, or it is >= n + min |A|^2.

Checks: (a) linearised doubling with real necks, by Green's functions on S^2 and the Clifford torus;
(b) unordered heights (immersed stacks), where the bound fails; (c) finite elements over Lawson
surfaces, where |A|^2 is not constant.
"""
from math import gcd

import numpy as np
from common import (AQUA, BLUE, DIV, INK, INK2, ORANGE, draw_lines, fem, figure, ref_line,
                    render_mesh, run, save)
from scipy.optimize import brentq, fsolve
from scipy.sparse import block_diag, bmat, diags
from scipy.sparse.linalg import eigsh
from scipy.spatial import ConvexHull
from scipy.special import digamma, lpmv


# --------------------------------------------------------------- Green's functions of -Lap - lam
def green_s2(lam, c):
    """Unit sphere, c = cos(distance)."""
    nu = (np.sqrt(1 + 4 * lam) - 1) / 2
    return -lpmv(0, nu, -c) / (4 * np.sin(np.pi * nu))


def green_s2_reg(lam):
    """lim G + log(r)/(2 pi) as r -> 0."""
    nu = (np.sqrt(1 + 4 * lam) - 1) / 2
    return -(np.euler_gamma - np.log(2) + digamma(nu + 1) + np.pi / 2 / np.tan(np.pi * nu)
             ) / (2 * np.pi)


def matrix_s2(lam, P, Q=None):
    """G(p, q) for all pairs; diagonal = regular part.  At lam = 2 the l = 1 pole is dropped."""
    if abs(lam - 2) < 1e-9:
        return (matrix_s2(2 + 1e-3, P, Q) + matrix_s2(2 - 1e-3, P, Q)) / 2
    c = np.clip(P @ (P if Q is None else Q).T, -1, 1)
    if Q is not None:
        return green_s2(lam, c)
    np.fill_diagonal(c, 0.5)
    G = green_s2(lam, c)
    np.fill_diagonal(G, green_s2_reg(lam))
    return G


def lattice_torus(lam, s, shifted):
    """Sum of G over a square lattice of spacing s, at a lattice point (regular part) or at a cell
    centre; one Fourier sum is done in closed form, the other converges fast."""
    a = np.arange(1, 4000 if not shifted else 60)
    k, w = 2 * np.pi * a / s, np.sqrt(lam)
    kap = np.sqrt(k * k - lam + 0j)
    if shifted:
        tail = (np.cos(np.pi * a) / (kap * np.sinh(np.minimum(kap.real, 600 / s) * s / 2 +
                                                   1j * kap.imag * s / 2))).real
        return (-1 / (2 * w * np.sin(w * s / 2)) + tail.sum()) / s
    tail = (1 / (np.tanh(kap * s / 2) * kap)).real - 1 / k
    return (-1 / (2 * w * np.tan(w * s / 2)) + tail.sum()) / s - np.log(2 * np.pi / s) / 2 / np.pi


def icosahedral():
    g = (1 + 5 ** 0.5) / 2
    V = np.array([[0, a, b * g] for a in (1, -1) for b in (1, -1)])
    V = np.vstack([V, np.roll(V, 1, 1), np.roll(V, 2, 1)]) / np.hypot(1, g)
    F = ConvexHull(V).simplices
    faces = V[F].sum(1)
    E = {tuple(sorted(e)) for t in F for e in ((t[0], t[1]), (t[1], t[2]), (t[0], t[2]))}
    edges = np.array([V[i] + V[j] for i, j in E])
    return {12: V, 20: faces / np.linalg.norm(faces, axis=1)[:, None],
            30: edges / np.linalg.norm(edges, axis=1)[:, None]}


# ------------------------------------------------------------------- linearised doubling networks
def coupling(eps):
    """B^T B for the path graph; eps = +1/-1 when the lower-numbered sheet is above/below."""
    m = len(eps)
    W = 2 * np.eye(m)
    for i in range(m - 1):
        W[i, i + 1] = W[i + 1, i] = -eps[i] * eps[i + 1]
    return W


def solve_necks(A, eps):
    """Neck radii tau_e from W*A tau + tau log(2/tau)/pi = 0 (A = summed Green matrix at V)."""
    W = coupling(eps) * A

    def F(x):
        r = np.exp(x[:, None] - x)                    # ratios tau_i / tau_j
        return np.pi * (W * r.T).sum(1) + np.log(2) - x
    m = len(eps)
    best = None
    for start in np.linspace(-1, -40, 40):
        x, _, ok, _ = fsolve(F, np.full(m, start), full_output=True, xtol=1e-13)
        if ok == 1 and np.abs(F(x)).max() < 1e-9 and x.max() < 0:
            best = x if best is None or x.max() > best.max() else best
    return None if best is None else np.exp(best)


def exchange(Afun, tau, eps, top, mult=None):
    """All sheet-exchange eigenvalues in the symmetric sector: zeros of the increasing branches of
    W*A(lam) + diag(log(2/tau))/pi, symmetrised by the number of necks (mult) on each level."""
    r = np.sqrt(np.ones(len(tau)) if mult is None else mult)
    W, D = coupling(eps) * np.outer(r, 1 / r), np.diag(np.log(2 / tau)) / np.pi

    def branch(lam, j):
        return np.linalg.eigvalsh(W * Afun(lam) + D)[j]
    return [brentq(branch, 1e-5, top, args=(j,), xtol=1e-12) for j in range(len(tau))][::-1]


def pattern(k, j):
    """Neck orientations of the j-th standing wave on a path of k sheets (j = 1: ordered)."""
    v = np.cos(np.pi * j * (np.arange(k) + 0.5) / k)
    return np.sign(v[:-1] - v[1:]).astype(int)


def torus_stack(k, j, m):
    s = np.sqrt(2) * np.pi / m

    def A(lam):
        a, b = lattice_torus(lam, s, False), lattice_torus(lam, s, True)
        e = np.arange(k - 1)
        return np.where((e[:, None] - e) % 2 == 0, a, b)
    eps = pattern(k, j)
    tau = solve_necks(A(4.0), eps)
    if tau is None:
        return None
    lam = exchange(A, tau, eps, 2 * m * m * 0.999)
    return dict(k=k, j=j, m=m, tau=tau, lam=lam, predicted=4 * (1 - np.cos(np.pi / k)) /
                (1 - np.cos(np.pi * j / k)))


def sphere_stack(sets, j=1):
    """Stack over the equator S^2 with the necks of level e on the icosahedral orbit sets[e]."""
    orb, k = icosahedral(), len(sets) + 1
    pts = [orb[s] for s in sets]

    def A(lam):
        return np.array([[0 if abs(e - f) > 1 else
                          (matrix_s2(lam, P) if e == f else matrix_s2(lam, P, Q))[0].sum()
                          for f, Q in enumerate(pts)] for e, P in enumerate(pts)])
    eps = pattern(k, j)
    tau = solve_necks(A(2.0), eps)
    lam = exchange(A, tau, eps, 41.9, [len(P) for P in pts])
    # full (non-symmetric) problem: negative directions just below lam = 2 minus those near 0
    allp, lev = np.vstack(pts), np.concatenate([[e] * len(P) for e, P in enumerate(pts)])
    W = coupling(eps)[np.ix_(lev, lev)]
    D = np.diag(np.log(2 / tau[lev])) / np.pi

    def neg(x):
        G = np.where(W == 0, 0, np.nan_to_num(matrix_s2(x, allp), posinf=0, neginf=0))
        return int((np.linalg.eigvalsh(W * G + D) < 0).sum())
    # the height x4 sits exactly at 2; near that pole lpmv is only good to a few 1e-6
    return dict(k=k, j=j, sets=sets, tau=tau, lam=lam, below_2=neg(1e-4) - neg(2 - 1e-4))


# ------------------------------------------------------------------ finite elements over Lawson
def lawson_stack(arg):
    m, k_, n, sheets, seeds = arg
    import lawson_spectrum as ls
    s = ls.assemble(ls.solve_quad(m, k_, n))
    X, T = s["X"], s["T"]
    N = ls.vertex_normals(X, T)
    K, M, A = fem(X, T)
    e = [X[T[:, 2]] - X[T[:, 1]], X[T[:, 0]] - X[T[:, 2]], X[T[:, 1]] - X[T[:, 0]]]
    g = [N[T[:, i]] for i in range(3)]                # |A|^2 = |grad nu|^2 on each triangle
    dots = [(e[0] * e[1]).sum(1), (e[1] * e[2]).sum(1), (e[2] * e[0]).sum(1)]
    a2 = -(dots[0] * ((g[0] - g[1]) ** 2).sum(1) + dots[1] * ((g[1] - g[2]) ** 2).sum(1) +
           dots[2] * ((g[2] - g[0]) ** 2).sum(1)) / (4 * A * A)
    lump = np.bincount(T.ravel(), np.repeat(A / 3, 3), len(X))
    a2 = np.bincount(T.ravel(), np.repeat(a2 * A / 3, 3), len(X)) / lump
    Q = np.linalg.svd(np.ones((1, sheets)))[2][1:].T  # basis of sum-zero vectors
    d = sheets - 1
    KK, MM = block_diag([K] * d).tocsc(), diags(np.tile(lump, d)).tocsc()
    AA = diags(np.tile(lump * a2, d)).tocsc()
    out = []
    for seed in seeds:
        rng = np.random.default_rng(seed)
        if seed < 2:                                  # necks where |A|^2 is large / small
            c = [np.exp((4 - 8 * seed) * a2 / a2.max())] * d
        else:
            c = [np.exp(X @ rng.normal(size=4) * rng.random() + (X ** 2) @ rng.normal(size=4))
                 for _ in range(d)]
        L = np.zeros((sheets, sheets, len(X)))
        for i, ci in enumerate(c):
            L[i, i] += ci
            L[i + 1, i + 1] += ci
            L[i, i + 1] -= ci
            L[i + 1, i] -= ci
        R = np.einsum("ia,ijx,jb->abx", Q, L, Q)
        LC = bmat([[diags(lump * R[p, q]) for q in range(d)] for p in range(d)]).tocsc()
        t, v = 1.0, None                              # Newton: scale the density until balanced
        for _ in range(40):
            val, v = eigsh(KK + t * LC - AA, k=1, M=MM, sigma=-3 - a2.max(), v0=v)
            v = v[:, 0]
            if abs(val[0] - 2) < 1e-9:
                break
            t = max(t / 4, t + (2 - val[0]) / (v @ (LC @ v)))
        gaps = -np.diff(Q @ v.reshape(d, -1), axis=0)
        gaps *= np.sign(gaps.sum())
        lam = eigsh(KK + t * LC, k=1, M=MM, sigma=-1, v0=v)[0][0]
        out.append(dict(lam=lam, balanced=abs(val[0] - 2), min_gap=gaps.min() / gaps.max()))
    return dict(m=m, k=k_, genus=m * k_, sheets=sheets, min_a2=a2.min(), max_a2=a2.max(), runs=out)


def compute():
    from multiprocessing import Pool
    out = dict(torus=[], sphere=[])
    for k in range(2, 7):
        for j in range(1, k):
            if gcd(j, k) > 1:                         # neighbouring sheets of equal height
                continue
            r = next(r for r in (torus_stack(k, j, m) for m in range(6, 40, 2))
                     if r and max(r["tau"]) * r["m"] < 0.35)
            out["torus"].append(r)
            print(f"torus k={k} wave {j}: m={r['m']} max neck={max(r['tau']):.4f} "
                  f"exchange={np.round(r['lam'], 6)} homogenised lowest={r['predicted']:.4f}")
    for sets, j in (((12,), 1), ((30,), 1), ((12, 20), 1), ((20, 30), 1), ((20, 30, 20), 1),
                    ((12, 20), 2), ((20, 30, 20), 3)):
        r = sphere_stack(sets, j)
        out["sphere"].append(r)
        print(f"S^2 necks {sets} wave {j}: tau={np.round(r['tau'], 4)} "
              f"exchange={np.round(r['lam'], 6)} modes below 2 (all sectors): {r['below_2']}")
    jobs = [(m, k, 8, s, range(10)) for m, k in ((1, 1), (2, 1), (3, 1), (2, 2), (3, 2))
            for s in (2, 3)]
    with Pool(3) as pool:
        out["lawson"] = pool.map(lawson_stack, jobs, chunksize=1)
    for r in out["lawson"]:
        lam = [x["lam"] for x in r["runs"]]
        print(f"xi_{r['m']},{r['k']} {r['sheets']} sheets: |A|^2 in [{r['min_a2']:.4f}, "
              f"{r['max_a2']:.3f}], exchange in [{min(lam):.4f}, {max(lam):.4f}], smallest gap/max "
              f"{min(x['min_gap'] for x in r['runs']):.1e}")
    return out


# --------------------------------------------------------------------------------------- figure
def stack_mesh(sets, tau, scale):
    """The stack over S^2 from the linearised doubling solution, with catenoids at the necks, cut
    open along two mirror planes.  Returns [(V, T, height, cut edges)] for each sheet."""
    orb, k = icosahedral(), len(sets) + 1
    pts = [orb[s] for s in sets]
    g = np.arange(9000) + 0.5
    z, a = 1 - 2 * g / 9000, np.pi * (1 + 5 ** 0.5) * g
    far = np.stack([np.sqrt(1 - z * z) * np.cos(a), np.sqrt(1 - z * z) * np.sin(a), z], 1)
    far = far[(np.abs(far[:, 0]) > 0.02) & (np.abs(far[:, 1]) > 0.02)]
    b = np.linspace(0, 2 * np.pi, 400)[:-1]
    far = np.vstack([far, np.c_[0 * b, np.cos(b), np.sin(b)], np.c_[np.cos(b), 0 * b, np.sin(b)]])

    def green_sum(x, e):
        return 2 * np.pi * tau[e] * matrix_s2(2.0, x, pts[e]).sum(1)
    out = []
    for i in range(k):
        dirs, corr, ring0 = [far], [np.zeros(len(far))], [np.full(len(far), -1)]
        necks = [(p, tau[e], s) for e, s in ((i, 1), (i - 1, -1)) if 0 <= e < k - 1
                 for p in pts[e]]
        P = np.array([n[0] for n in necks])
        d = 0.45 * np.arccos(np.sort(np.clip(P @ P.T, -1, 1), 1)[:, -2].max())
        keep = np.arccos(np.clip(far @ P.T, -1, 1)).min(1) > d
        dirs[0], corr[0], ring0[0] = far[keep], corr[0][keep], ring0[0][keep]
        for c, (p, t, s) in enumerate(necks):
            e1 = np.eye(3)[0 if abs(p[0]) < 1e-9 else 1 if abs(p[1]) < 1e-9 else 2]
            e1 = e1 - (e1 @ p) * p
            e1 /= np.linalg.norm(e1)
            e2 = np.cross(p, e1)
            for j, r in enumerate(t * np.cosh(np.linspace(0, np.arccosh(d / t), 9))):
                w = np.arange(32) * np.pi / 16
                u = np.outer(np.cos(w), e1) + np.outer(np.sin(w), e2)
                dirs.append(np.cos(r) * p + np.sin(r) * u)
                corr.append(np.full(32, s * t * (np.arccosh(max(r / t, 1)) - np.log(2 * r / t))))
                ring0.append(np.full(32, c if j == 0 else -1))
        D, corr, ring0 = np.vstack(dirs), np.concatenate(corr), np.concatenate(ring0)
        h = corr + (green_sum(D, i - 1) if i > 0 else 0) - (green_sum(D, i) if i < k - 1 else 0)
        T = ConvexHull(D).simplices
        T = T[~((ring0[T] >= 0).all(1) & (np.ptp(ring0[T], axis=1) == 0))]
        m = D[T].mean(1)
        T = T[~((m[:, 0] > 0) & (m[:, 1] > 0))]
        E = np.sort(np.vstack([T[:, [0, 1]], T[:, [1, 2]], T[:, [2, 0]]]), 1)
        E, cnt = np.unique(E, axis=0, return_counts=True)
        E = E[(cnt == 1) & ~(ring0[E] >= 0).all(1)]
        V = D * (1 + scale * h)[:, None]
        out.append((V, T, h, V[E]))
    return out


def draw(out):
    fig = figure("3 · Stacks of sheets joined by many small necks",
                 "In the many-neck limit the height of the sheets solves the same network equation "
                 "as the Laplace eigenfunctions. If the sheets are ordered (embedded), the height "
                 "is the ground state\nof that network, so no sheet-exchange mode can drop below "
                 "n + min |A|². If sheets may cross, it can.", (16, 10.6))
    ax = fig.add_axes([0.0, 0.03, 0.46, 0.80])
    sph = next(r for r in out["sphere"] if r["sets"] == [12, 20] and r["j"] == 1)
    sheets, view = stack_mesh(sph["sets"], np.array(sph["tau"]), 1.25), (45, 20)
    off = np.cumsum([0] + [len(s[0]) for s in sheets])
    top = max(np.abs(s[2]).max() for s in sheets)
    render_mesh(ax, np.vstack([s[0] for s in sheets]),
                np.vstack([s[1] + o for s, o in zip(sheets, off)]),
                np.concatenate([s[2] for s in sheets]), DIV, -top, top, view, ambient=0.5)
    for s in sheets:
        draw_lines(ax, s[3], view, INK, 1.1)
    ax.text(0.5, 0.0, "Three sheets over the equator S² with 12 and 20 necks, cut open (heights "
            "×1.25).\nColour is the height x₄. It is also the lowest exchange mode, with λ = 2.",
            transform=ax.transAxes, ha="center", va="top", fontsize=10.5, color=INK2)

    k = 4
    low = np.cos(np.pi * (np.arange(k) + 0.5) / k)
    for col, (j, title) in enumerate(((1, "Ordered heights: embedded"),
                                      (3, "Zigzag heights: sheets must cross"))):
        ax = fig.add_axes([0.52 + 0.24 * col, 0.565, 0.21, 0.25])
        phi = np.cos(np.pi * j * (np.arange(k) + 0.5) / k)
        colors = DIV((low / np.abs(low).max() + 1) / 2)
        for e in range(k - 1):
            for x in np.arange(0.12 + 0.12 * e, 1, 0.36):
                y0, y1 = phi[e], phi[e + 1]
                yy = np.linspace(y0, y1, 40)
                w = 0.012 * np.cosh(3.2 * (yy - (y0 + y1) / 2) / (abs(y1 - y0) / 2))
                ax.fill_betweenx(yy, x - w / 6, x + w / 6, color="#c2c2c2", lw=0, zorder=2)
        for i in range(k):
            ax.plot([0, 1], [phi[i]] * 2, color=colors[i], lw=5, zorder=3)
            ax.text(1.03, phi[i], f"sheet {i + 1}", va="center", fontsize=9.5, color=INK2)
        lam = next(r for r in out["torus"] if r["k"] == k and r["j"] == j)["lam"][0]
        ax.set_title(title, fontsize=11.5)
        ax.text(0, -1.33, f"over the Clifford torus: lowest λ = {lam:.3f}", fontsize=10, color=INK2)
        ax.set(xlim=(-0.02, 1.2), ylim=(-1.15, 1.1))
        ax.axis("off")
        ax.set_title(title, fontsize=11.5)

    ax = fig.add_axes([0.52, 0.09, 0.19, 0.35])
    for r in out["torus"]:
        ok = r["j"] == 1
        ax.plot(r["k"] - 0.09 * ok, r["lam"][0], "o", ms=9, color=AQUA if ok else ORANGE,
                mec="white", mew=1.2, zorder=3)
    for r in out["sphere"]:
        if r["j"] == 1:
            ax.plot(r["k"] + 0.09, r["lam"][0], "o", ms=9, color=BLUE, mec="white", mew=1.2,
                    zorder=4)
    for c, lab in ((AQUA, "ordered, over Clifford torus"), (BLUE, "ordered, over S²"),
                   (ORANGE, "crossing, over Clifford torus")):
        ax.plot([], [], "o", ms=8, color=c, label=lab)
    ref_line(ax, 2, "n = 2", side="right")
    ax.set(xlim=(1.6, 6.4), ylim=(0, 5.6), xlabel="number of sheets", ylabel="lowest exchange λ",
           title="Order protects the bound", xticks=range(2, 7))
    ax.legend(loc="upper left", fontsize=9, handletextpad=0.3, borderaxespad=0.1)

    ax = fig.add_axes([0.775, 0.09, 0.21, 0.35])
    rows = [r for r in out["lawson"] if r["sheets"] == 2]
    for i, r in enumerate(rows):
        lo = 2 + r["min_a2"]
        ax.plot([i, i], [lo, 2 + r["max_a2"]], color="#cce3fd", lw=11, solid_capstyle="butt")
        for q, c, dx in ((r, AQUA, -0.08), (next(x for x in out["lawson"] if x["sheets"] == 3 and (
                x["m"], x["k"]) == (r["m"], r["k"])), BLUE, 0.08)):
            y = [x["lam"] for x in q["runs"]]
            ax.plot([i + dx] * len(y), y, "o", ms=6, color=c, mec="white", mew=0.7, zorder=3)
    ax.plot([], [], "o", ms=7, color=AQUA, label="2 sheets")
    ax.plot([], [], "o", ms=7, color=BLUE, label="3 sheets")
    ax.plot([], [], color="#cce3fd", lw=9, label="range of n + |A|²", solid_capstyle="butt")
    ref_line(ax, 2, "n = 2", side="left", dy=-3)
    names = {(1, 1): "Clifford"}
    ax.set_xticks(range(len(rows)), [names.get((r["m"], r["k"]), f"ξ({r['m']},{r['k']})")
                                     for r in rows], fontsize=9.5)
    ax.set_yscale("log")
    ax.set_yticks([2, 4, 8, 16], ["2", "4", "8", "16"])
    ax.minorticks_off()
    ax.set(ylim=(1.6, 60), ylabel="lowest exchange λ", title="Curved bases, random neck densities")
    ax.legend(loc="upper left", fontsize=9, borderaxespad=0.1)
    save(fig, "m03_neck_stacks")


if __name__ == "__main__":
    run("m03_neck_stacks", compute, draw)
