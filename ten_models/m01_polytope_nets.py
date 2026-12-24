"""Model 1.  Polyhedral minimal hypersurfaces are convex polytopes, and lambda_1 = n for them is
the Alexandrov-Fenchel inequality.

Let X be a stationary n-varifold in S^{n+1} made of totally geodesic convex pieces X_i with
weights w_i > 0.  The cone over X is a balanced codimension-1 fan in R^{n+2}, hence the
codimension-1 skeleton of the normal fan of a convex polytope P, and w_i is the length of the edge
of P dual to X_i.  For f in C^2(S^{n+1}), integrating by parts on each piece (balancing kills the
boundary terms) gives, with B the unit ball,

    Q(f) := sum_i w_i int_{X_i} |grad f|^2 - n f^2  =  -c V(f, f, B[n-1], P),   c > 0.

Alexandrov-Fenchel says V(., ., B[n-1], P) has exactly one positive direction, so Q >= 0 on
{sum w_i int f = 0}, i.e. lambda_1(X) >= n.  Linear functions give equality.

Checks: (a) the identity Q = -6 V(K,K,P) for n = 1; (b) lambda_1 of 2,000 random nets on S^2,
against the same graphs with scrambled weights; (c) finite elements for n = 2 on the 2-skeleta of
all six regular 4-polytopes and of random 4-polytopes.
"""
import itertools
from multiprocessing import Pool

import numpy as np
from common import (AQUA, AXIS, BLUE, DIV, INK, INK2, ORANGE, SEQ, draw_lines, fem, figure,
                    ref_line, render_mesh, run, save, stereo, view_matrix)
from matplotlib.collections import LineCollection
from scipy.optimize import brentq
from scipy.sparse.linalg import eigsh
from scipy.spatial import ConvexHull, cKDTree


# ------------------------------------------------------------------ polytope -> weighted net
def random_polytope(N, d, rng, spread=0.25):
    U = rng.normal(size=(N, d))
    U /= np.linalg.norm(U, axis=1, keepdims=True)
    while ConvexHull(U).equations[:, -1].max() > -0.05:  # origin well inside: P is bounded
        U = rng.normal(size=(N, d))
        U /= np.linalg.norm(U, axis=1, keepdims=True)
    return U, 1 + spread * rng.uniform(-1, 1, N)


def net_of_polytope(U, h):
    """P = {x : U x <= h}.  Returns vertices of P, the (d-1)-tuples of facets meeting along each
    edge of P, the edge lengths, and the vertex pairs of the edges."""
    hull = ConvexHull(U / h[:, None])
    S, nb = hull.simplices, hull.neighbors
    X = np.linalg.solve(U[S], h[S][..., None])[..., 0]
    R, W, E = [], [], []
    for f in range(len(S)):
        for k in range(S.shape[1]):
            g = nb[f, k]
            if g > f:
                R.append(np.delete(S[f], k))
                W.append(np.linalg.norm(X[f] - X[g]))
                E.append((f, g))
    return X, np.array(R), np.array(W), np.array(E)


# ------------------------------------------------------------------ n = 1: weighted metric graphs
def vertex_form(U, R, W, k):
    """Quadratic form int w (f'^2 - k^2 f^2) in terms of the vertex values (edges shorter than
    pi/k), so its number of negative eigenvalues is the number of eigenvalues below k^2."""
    L = np.arccos(np.clip((U[R[:, 0]] * U[R[:, 1]]).sum(1), -1, 1))
    M = np.zeros((len(U), len(U)))
    c, s = W * k / np.tan(k * L), W * k / np.sin(k * L)
    np.add.at(M, (R[:, 0], R[:, 0]), c)
    np.add.at(M, (R[:, 1], R[:, 1]), c)
    np.add.at(M, (R[:, 0], R[:, 1]), -s)
    np.add.at(M, (R[:, 1], R[:, 0]), -s)
    used = np.unique(R)
    return M[np.ix_(used, used)], L.max()


def lambda1_graph(U, R, W):
    kmax = np.pi / vertex_form(U, R, W, 0.5)[1] * (1 - 1e-9)

    def mu2(k):
        return np.linalg.eigvalsh(vertex_form(U, R, W, k)[0])[1]
    hi = min(kmax, 1.8)
    ks = np.linspace(0.05, hi, 12)
    v = [mu2(k) for k in ks]
    for a, b, fa, fb in zip(ks, ks[1:], v, v[1:]):
        if fa > 0 >= fb:
            return brentq(mu2, a, b, xtol=1e-14) ** 2
    return np.nan


def balance_residual(U, R, W):
    i, j = R.T
    c = (U[i] * U[j]).sum(1)[:, None]
    s = np.sqrt(1 - c ** 2)
    F = np.zeros_like(U)
    np.add.at(F, i, W[:, None] * (U[j] - c * U[i]) / s)
    np.add.at(F, j, W[:, None] * (U[i] - c * U[j]) / s)
    return np.linalg.norm(F, axis=1).max()


def identity_error(rng):
    """|Q(h_K) + 6 V(K,K,P)| / |6 V| for random polytopes K, P in R^3."""
    U, h = random_polytope(14, 3, rng)
    X, R, W, _ = net_of_polytope(U, h)
    Y = rng.normal(size=(9, 3))
    Y = Y[ConvexHull(Y).vertices]
    vol = [ConvexHull((X[:, None] + s * Y[None]).reshape(-1, 3)).volume if s else
           ConvexHull(X).volume for s in (0, 1, 2, 3)]
    vkkp = np.polyfit([0, 1, 2, 3], vol, 3)[1] / 3
    q = 0.0
    for (i, j), w in zip(R, W):
        c = U[i] @ U[j]
        L = np.arccos(c)
        s = np.linspace(0, L, 6001)
        e = (U[j] - c * U[i]) / np.sin(L)
        pts, tan = np.outer(np.cos(s), U[i]) + np.outer(np.sin(s), e), None
        tan = -np.outer(np.sin(s), U[i]) + np.outer(np.cos(s), e)
        sup = pts @ Y.T
        a = sup.argmax(1)
        f, df = sup.max(1), (tan * Y[a]).sum(1)
        q += w * np.trapezoid(df ** 2 - f ** 2, s)
    return abs(q + 6 * vkkp) / abs(6 * vkkp)


# ------------------------------------------------------------------ n = 2: 2-complexes in S^3
def regular_complex(name):
    """Vertices, 2-faces (index cycles) of the regular 4-polytope `name`."""
    phi = (1 + 5 ** 0.5) / 2
    if name in ("600-cell", "120-cell"):
        V = [v for i in range(4) for v in (np.eye(4)[i], -np.eye(4)[i])]
        V += [np.array(s) / 2 for s in itertools.product((1, -1), repeat=4)]
        for p in itertools.permutations(range(4)):
            if sum(p[a] > p[b] for a in range(4) for b in range(a + 1, 4)) % 2 == 0:
                for s in itertools.product((1, -1), repeat=3):
                    v = np.zeros(4)
                    v[[p[0], p[1], p[2]]] = np.array(s) * [phi, 1, 1 / phi]
                    V.append(v / 2)
        V, dot = np.array(V), phi / 2
    elif name == "24-cell":
        V = np.array([v for i in range(4) for v in (np.eye(4)[i], -np.eye(4)[i])]
                     + [np.array(s) / 2 for s in itertools.product((1, -1), repeat=4)])
        dot = 0.5
    elif name == "16-cell":
        V, dot = np.vstack([np.eye(4), -np.eye(4)]), 0.0
    elif name == "5-cell":
        E = np.eye(5) - 0.2
        B = np.linalg.svd(E)[2][:4]
        V = E @ B.T
        V, dot = V / np.linalg.norm(V[0]), -0.25
    else:  # tesseract
        V = np.array(list(itertools.product((1, -1), repeat=4))) / 2
        F = []
        for a, b in itertools.combinations(range(4), 2):
            for s in itertools.product((1, -1), repeat=2):
                o = [c for c in range(4) if c not in (a, b)]
                cyc = []
                for x, y in ((1, 1), (1, -1), (-1, -1), (-1, 1)):
                    v = np.zeros(4)
                    v[[a, b]], v[o] = np.array([x, y]) / 2, np.array(s) / 2
                    cyc.append(int(np.argmin(np.abs(V - v).sum(1))))
                F.append(cyc)
        return V, F
    G = np.abs(V @ V.T - dot) < 1e-9
    F = [(i, j, k) for i in range(len(V)) for j in np.nonzero(G[i])[0] if j > i
         for k in np.nonzero(G[i] & G[j])[0] if k > j]
    if name != "120-cell":
        return V, F
    cells = [(i, j, k, m) for i, j, k in F for m in np.nonzero(G[i] & G[j] & G[k])[0] if m > k]
    C = V[np.array(cells)].sum(1)
    C /= np.linalg.norm(C, axis=1, keepdims=True)
    F5 = []
    for i in range(len(V)):
        for j in np.nonzero(G[i])[0]:
            if j > i:
                ids = [c for c, cell in enumerate(cells) if i in cell and j in cell]
                m = C[ids].mean(0)
                a = C[ids[0]] - m
                a /= np.linalg.norm(a)
                b = max((C[t] - m - ((C[t] - m) @ a) * a for t in ids), key=np.linalg.norm)
                b /= np.linalg.norm(b)
                ang = np.arctan2((C[ids] - m) @ b, (C[ids] - m) @ a)
                F5.append([ids[t] for t in np.argsort(ang)])
    return C, F5


def mesh_complex(V, faces, m, weights=None):
    """Subdivide spherical polygons into P1 triangles; nodes on shared edges are identified."""
    g = [(i, j) for i in range(m + 1) for j in range(m + 1 - i)]
    idx = {p: q for q, p in enumerate(g)}
    B = np.array([(m - i - j, i, j) for i, j in g]) / m
    t = [(idx[i, j], idx[i + 1, j], idx[i, j + 1]) for i, j in g if i + j < m]
    t += [(idx[i + 1, j], idx[i + 1, j + 1], idx[i, j + 1]) for i, j in g if i + j < m - 1]
    t = np.array(t)
    P, T, W, fid = [], [], [], []
    for q, F in enumerate(faces):
        F = list(F)
        tri = [F] if len(F) == 3 else [(-1, a, b) for a, b in zip(F, F[1:] + F[:1])]
        c = V[F].sum(0)
        for a in tri:
            K = np.array([c / np.linalg.norm(c) if i < 0 else V[i] for i in a])
            T.append(t + len(P) * len(g))
            P.append(B @ K)
            W.append(np.full(len(t), 1.0 if weights is None else weights[q]))
            fid.append(np.full(len(t), q))
    P = np.vstack(P)
    P /= np.linalg.norm(P, axis=1, keepdims=True)
    tree = cKDTree(P)
    rep = np.arange(len(P))
    for a, b in tree.query_pairs(1e-7, output_type="ndarray"):
        rep[max(a, b)] = min(rep[max(a, b)], min(a, b))
    while (rep[rep] != rep).any():
        rep = rep[rep]
    u, inv = np.unique(rep, return_inverse=True)
    return P[u], inv[np.vstack(T)], np.concatenate(W), np.concatenate(fid)


def low_spectrum(X, T, W, nev=8):
    K, M, _ = fem(X, T, W)
    v0 = np.random.default_rng(0).normal(size=len(X))
    return np.sort(eigsh(K, nev, M, sigma=-0.05, v0=v0)[0])


def net_trial(seed):
    rng = np.random.default_rng(seed)
    U, h = random_polytope(int(rng.integers(6, 26)), 3, rng)
    _, R, W, _ = net_of_polytope(U, h)
    ev = np.linalg.eigvalsh(vertex_form(U, R, W, 1.0)[0])
    tol = 1e-8 * np.abs(ev).max()
    return (lambda1_graph(U, R, W), lambda1_graph(U, R, W * np.exp(0.6 * rng.normal(size=len(W)))),
            balance_residual(U, R, W), int((ev < -tol).sum()), int((np.abs(ev) <= tol).sum()))


def regular_trial(arg):
    name, m = arg
    V, F = regular_complex(name)
    a, b = (low_spectrum(*mesh_complex(V, F, q)[:3]) for q in (m, 2 * m))
    return name, dict(faces=len(F), coarse=a, fine=b, richardson=(4 * b - a) / 3)


def random_trial(seed):
    U, h = random_polytope(14, 4, np.random.default_rng(seed))
    _, R, W, _ = net_of_polytope(U, h)
    a, b = (low_spectrum(*mesh_complex(U, R, q, W)[:3], nev=7) for q in (5, 10))
    return (4 * b - a) / 3


def compute():
    rng = np.random.default_rng(7)
    out = dict(identity_max_rel_error=max(identity_error(rng) for _ in range(8)))
    with Pool(3) as pool:
        nets = np.array(pool.map(net_trial, range(2000), chunksize=50))
        regular = dict(pool.map(regular_trial, [("600-cell", 3), ("120-cell", 2), ("24-cell", 8),
                                                ("16-cell", 12), ("tesseract", 10),
                                                ("5-cell", 16)], chunksize=1))
        rand = np.array(pool.map(random_trial, range(100, 140), chunksize=2))
    lam, scr = nets[:, 0], nets[:, 1]
    out["n1"] = dict(polytopes=len(lam), max_abs_lambda1_minus_1=np.abs(lam - 1).max(),
                     balance_residual=nets[:, 2].max(),
                     all_index_1_nullity_3=bool((nets[:, 3:] == [1, 3]).all()),
                     scrambled_below_1=float((scr < 1 - 1e-9).mean()), scrambled=np.round(scr, 5))
    out["n2_regular"] = {k: regular[k] for k in ("5-cell", "tesseract", "16-cell", "24-cell",
                                                 "120-cell", "600-cell")}
    out["n2_random"] = dict(polytopes=len(rand), spectra=np.round(rand, 6),
                            lambda1_range=[rand[:, 1].min(), rand[:, 1].max()])
    print("identity error", out["identity_max_rel_error"])
    print({k: v for k, v in out["n1"].items() if k != "scrambled"})
    for k, v in out["n2_regular"].items():
        print(k, v["faces"], np.round(v["richardson"], 4))
    print("random 4-polytopes, lambda_1 range", out["n2_random"]["lambda1_range"])
    return out


def draw(out):
    scr = np.array(out["n1"]["scrambled"])
    fig = figure("1 · Polyhedral minimal hypersurfaces: Yau's bound is the "
                 "Alexandrov–Fenchel inequality",
                 "A stationary net of great arcs is the normal fan of a convex polytope; its "
                 "weights are the edge lengths. Alexandrov–Fenchel then forces λ₁ = n, in every "
                 "dimension.", (16, 10.6))
    rng = np.random.default_rng(3)
    U, h = random_polytope(13, 3, rng, 0.12)
    X, R, W, E = net_of_polytope(U, h)
    view = (35, 22)
    ax = fig.add_axes([0.02, 0.50, 0.27, 0.36])
    hull = ConvexHull(X)
    render_mesh(ax, X, hull.simplices, view=view, color="#b6d5f8", ambient=0.62)
    Rv = view_matrix(*view)
    f, zc = np.array(view_matrix(*view)[2]), X.mean(0)
    front = [(U[list(set(np.nonzero(np.abs(U @ X[a] - h) < 1e-7)[0])
                      & set(np.nonzero(np.abs(U @ X[b] - h) < 1e-7)[0]))] @ f).max() > 0
             for a, b in E]
    norm = (W - W.min()) / (W.max() - W.min())
    for (a, b), c, fr in zip(E, norm, front):
        if fr:
            draw_lines(ax, [X[[a, b]]], view, SEQ(0.25 + 0.75 * c), 1.2 + 3.5 * c)
    ax.set_title("Polytope P (edges by length)", x=0.08)
    ax = fig.add_axes([0.29, 0.50, 0.27, 0.36])
    th = np.linspace(0, 2 * np.pi, 200)
    ax.fill(np.cos(th), np.sin(th), color="#f3f6fa", zorder=0)
    ax.plot(np.cos(th), np.sin(th), color=AXIS, lw=0.8, zorder=0.5)
    e = Rv.T @ np.array([0.75, 0.45, 0.4])
    for (i, j), c in zip(R, norm):
        L = np.arccos(U[i] @ U[j])
        s = np.linspace(0, L, 40)[:, None]
        G = (np.sin(L - s) * U[i] + np.sin(s) * U[j]) / np.sin(L)
        Q = G @ Rv.T
        seg = np.stack([Q[:-1, :2], Q[1:, :2]], 1)
        vis = Q[:-1, 2] > 0
        col = DIV(0.5 + 0.5 * np.clip((G @ e) / 0.95, -1, 1))
        ax.add_collection(LineCollection(seg[~vis], colors="#d5dbe3", linewidths=1, zorder=1))
        ax.add_collection(LineCollection(seg[vis], colors=col[:-1][vis], zorder=2,
                                         linewidths=1.6 + 5 * c, capstyle="round"))
    ax.set_aspect("equal")
    ax.axis("off")
    ax.set_title("Its normal fan: a stationary net on S²", x=0.05)
    ax.text(0.5, -0.03, "width = weight, colour = a first eigenfunction (a coordinate)",
            transform=ax.transAxes, ha="center", color=INK2, fontsize=9.5)
    ax = fig.add_axes([0.63, 0.55, 0.34, 0.29])
    bins = np.linspace(0.3, 1.2, 46)
    ax.hist(scr, bins, color=ORANGE, rwidth=0.86, label="same graphs, weights scrambled")
    ax.plot([], [], color=BLUE, lw=3, label="stationary weights: all 2,000 at λ₁ = 1")
    ax.axvline(1, color=BLUE, lw=3, zorder=3)
    ax.set(xlabel="λ₁ of the net", ylabel="number of nets", xlim=(0.3, 1.2),
           title="n = 1: 2,000 random polytopes")
    ax.set_ylim(0, ax.get_ylim()[1] * 1.3)
    ax.legend(loc="upper left", fontsize=9.5)
    for box, name, m, vw, al in (([0.015, 0.02, 0.29, 0.42], "tesseract", 14, (28, 18), 0.42),
                                 ([0.305, 0.02, 0.28, 0.42], "24-cell", 16, (20, 14), 0.30)):
        V, F = regular_complex(name)
        c = np.array([1, 1, 0, 0.0] if name == "24-cell" else [0, 0, 0, 1.0])  # a cell centre
        Q = np.linalg.qr(np.c_[c, np.eye(4)[:, :3] + 1e-3])[0]
        O = np.c_[Q[:, 1:], c / np.linalg.norm(c)].T
        P, T, _, _ = mesh_complex(V @ O.T, F, m)
        ax = fig.add_axes(box)
        render_mesh(ax, stereo(P), T, P @ np.array([0.6, 0.5, 0.62, 0]), view=vw, alpha=al,
                    ambient=0.6, vmin=-0.95, vmax=0.95)
        lines = []
        for Fc in F:
            Fc = list(Fc)
            for a, b in zip(Fc, Fc[1:] + Fc[:1]):
                if a < b:
                    s = np.linspace(0, 1, 30)[:, None]
                    G = (1 - s) * (V[a] @ O.T) + s * (V[b] @ O.T)
                    lines.append(stereo(G / np.linalg.norm(G, axis=1, keepdims=True)))
        draw_lines(ax, lines, vw, INK, 0.9, 0.55)
        ax.set_title(f"n = 2: {name} film in S³", x=0.10, y=0.96)
    ax = fig.add_axes([0.63, 0.085, 0.34, 0.33])
    names = list(out["n2_regular"]) + ["random"]
    for i, name in enumerate(names):
        if name == "random":
            sp = np.array(out["n2_random"]["spectra"])
            x = i + np.linspace(-0.3, 0.3, len(sp))
            for col, c in ((sp[:, 5], ORANGE), (sp[:, 1:5].mean(1), BLUE), (sp[:, 0], AQUA)):
                ax.plot(x, col, "o", ms=4, color=c)
        else:
            sp = np.array(out["n2_regular"][name]["richardson"])
            ax.plot(i, sp[0], "o", ms=9, color=AQUA, mec="white", mew=1.5)
            ax.plot(i + np.linspace(-0.21, 0.21, 4), sp[1:5], "o", ms=9, color=BLUE, mec="white",
                    mew=1.5)
            ax.plot(i, sp[5], "o", ms=9, color=ORANGE, mec="white", mew=1.5)
    for c, t in ((AQUA, "λ₀ = 0"), (BLUE, "λ₁ … λ₄ (coordinates)"), (ORANGE, "λ₅")):
        ax.plot([], [], "o", ms=8, color=c, label=t)
    ref_line(ax, 2, "n = 2", side="left")
    ax.set_xticks(range(len(names)), [n if n != "random" else "40 random" for n in names],
                  fontsize=9.5)
    ax.set(ylabel="eigenvalue", ylim=(-0.4, 6.4),
           title="n = 2: nothing in (0, 2), multiplicity 4 at 2")
    ax.legend(loc="upper left", ncols=3, fontsize=9.5, handletextpad=0.2, columnspacing=1)
    save(fig, "m01_polytope_nets")


if __name__ == "__main__":
    run("m01_polytope_nets", compute, draw)
