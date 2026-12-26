"""Doublings of the Clifford torus: two sheets joined by an m x m lattice of catenoidal necks (genus m^2 + 1).

The minimal surface is found by Newton's method on a quarter of one lattice cell, which is bounded by four great
spheres that it meets at right angles.  Eigenvalues of -Lap on the closed surface come from one cell with Bloch phases.

    python3 numerics/doubling_yau.py        writes results_gluing/doubling.json
"""
import json
import multiprocessing as mp
import sys

import gluing_yau as gy
import numpy as np
from scipy.sparse import coo_matrix, diags
from scipy.sparse.linalg import eigsh, spsolve

ETA = 0.7682254223260567                                     # Dedekind's eta(i)


def waist(m):
    """Predicted neck radius: phi = tau log(2 r / tau) + ..., Lap phi + 4 phi = 0 off the necks."""
    L = np.sqrt(2) * np.pi / m
    return L / (np.pi * ETA ** 2) * np.exp(-m * m / (4 * np.pi))


def green(x, y):
    """2 pi G on the unit square torus: Lap G = delta - 1, mean zero, G = log(r) / 2 pi + ..."""
    x, y = x - np.round(x), y - np.round(y)
    z, q = np.pi * (x + 1j * y), np.exp(-np.pi)
    t = sum(2 * (-1) ** n * q ** ((n + 0.5) ** 2) * np.sin((2 * n + 1) * z) for n in range(6))
    return np.log(np.abs(t) / ETA) - np.pi * y ** 2


def embed(a, b, t):
    return np.stack([np.cos(np.pi / 4 + t) * np.cos(a), np.cos(np.pi / 4 + t) * np.sin(a),
                     np.sin(np.pi / 4 + t) * np.cos(b), np.sin(np.pi / 4 + t) * np.sin(b)], 1)


def quarter(m, n):
    """Quarter cell 0 <= arg z1, arg z2 <= pi / m.  Returns X[ring, ray], triangles and the scaled waist."""
    c, tau = np.pi / m, waist(m)
    th = np.linspace(0, np.pi / 2, n + 1)
    R = c / np.sqrt(2) / np.maximum(np.cos(th), np.sin(th))
    ns = max(4, int(np.ceil(np.arccosh(R.min() / tau) / (np.pi / 2 / n))))
    s = np.linspace(-1, 1, 2 * ns + 1)[:, None] * np.arccosh(R / tau)
    r = tau * np.cosh(s)
    x, y = r * np.cos(th), r * np.sin(th)
    L = np.sqrt(2) * c
    far = tau * (green(x / L, y / L) - np.log(2 * np.pi * ETA ** 2 * r / L))
    t = tau * s + np.sign(s) * far
    X = embed(np.sqrt(2) * x.ravel(), np.sqrt(2) * y.ravel(), t.ravel())
    i = np.arange(len(X)).reshape(s.shape)
    p, q, u, v = i[:-1, :-1].ravel(), i[1:, :-1].ravel(), i[1:, 1:].ravel(), i[:-1, 1:].ravel()
    left = (np.arange(n) < n // 2)[None].repeat(2 * ns, 0).ravel()[:, None]       # symmetric diagonals
    T = np.concatenate([np.where(left, np.stack([p, q, u], 1), np.stack([p, q, v], 1)),
                        np.where(left, np.stack([p, u, v], 1), np.stack([q, u, v], 1))])
    e = np.array([[0, 1, 0, 0], [0, 0, 0, 1], [-np.sin(c), np.cos(c), 0, 0], [0, 0, -np.sin(c), np.cos(c)]])
    k = n // 2
    walls = [(e[1], i[:, 0]), (e[0], i[:, -1]), (e[2], np.r_[i[0, :k + 1], i[-1, :k + 1]]),
             (e[3], np.r_[i[0, k:], i[-1, k:]])]
    shift = 0.0
    for it in range(150):
        N = gy.normals(X, T)
        for w, j in walls * 3:                               # stay on the four great spheres
            N[j] -= np.outer(N[j] @ w, w)
        N /= np.linalg.norm(N, axis=1)[:, None]
        g, H = gy.area_derivatives(X, T, N)
        M = diags(np.bincount(T.ravel(), np.repeat(gy.fem(X, T)[2] / 3, 3)))
        res = np.sqrt((g ** 2 / M.diagonal()).sum())
        du = -spsolve((H + shift * M).tocsc(), g)
        X = X + (du * min(1, 0.3 * tau / np.abs(du).max()))[:, None] * N
        X /= np.linalg.norm(X, axis=1)[:, None]
        if np.abs(du).max() < 1e-10:
            break
    else:
        raise RuntimeError(f"m = {m}: residual {res:.1e}, step {np.abs(du).max():.1e}")
    return X.reshape(*s.shape, 4), T


def doubling(arg):
    m, n = arg
    X, T = quarter(m, n)
    t = np.arctan2(np.hypot(X[..., 2], X[..., 3]), np.hypot(X[..., 0], X[..., 1])) - np.pi / 4
    k = X.shape[0] // 2
    embedded = bool(t[k + n // 2:].min() > 0 and t[:k - n // 2].max() < 0)
    # one cell: four reflected copies, welded inside the cell, with phases across it
    F = [np.array([1, a, 1, b]) for a in (1, -1) for b in (1, -1)]
    P = X.reshape(-1, 4)
    Y = np.concatenate([P * f for f in F])
    Q = np.concatenate([T + len(P) * i for i in range(4)])
    K, M, A = gy.fem(Y, Q)
    c = np.pi / m
    a, b = np.arctan2(Y[:, 1], Y[:, 0]), np.arctan2(Y[:, 3], Y[:, 2])
    ia, ib = np.abs(a + c) < 1e-9, np.abs(b + c) < 1e-9      # moved to the opposite wall
    W = Y.copy()
    W[ia, 1] *= -1
    W[ib, 3] *= -1
    idx = gy.weld(W)
    lam, odd = [], None
    for p in range(m // 2 + 1):
        for q in range(m // 2 + 1):
            ph = np.exp(-2j * np.pi * (p * ia + q * ib) / m)
            B = coo_matrix((ph, (np.arange(len(Y)), idx))).tocsc()
            k_, m_ = B.conj().T @ K @ B, B.conj().T @ M @ B
            v = eigsh(k_, 5, m_, sigma=-0.5, return_eigenvectors=False)
            mult = (1 if 2 * p % m == 0 else 2) * (1 if 2 * q % m == 0 else 2)
            lam += list(v) * mult
            odd = float(np.sort(v)[1]) if p == q == 0 else odd  # periodic: opposite signs on the two sheets
    lam = sorted(lam)[:12]
    ring = X[k]
    r = np.hypot(np.arctan2(ring[:, 1], ring[:, 0]), np.arctan2(ring[:, 3], ring[:, 2])) / np.sqrt(2)
    out = dict(m=m, n=n, genus=m * m + 1, lam=lam, odd=odd, waist=float(r.mean()), waist_pred=waist(m), embedded=embedded,
               height=float(np.abs(t).max()), area=float(4 * m * m * gy.fem(P, T)[2].sum() / (2 * np.pi ** 2)))
    print(m, n, "genus", m * m + 1, "lam", np.round(lam[:9], 4), "waist %.5f (%.5f)" % (r.mean(), waist(m)),
          "area %.4f" % out["area"], embedded, flush=True)
    return out


def couplings(h):
    """Couplings c with L h = 4 h for heights h of mean zero, and the eigenvalues of L (see StackGap.lean)."""
    c = -4 * np.cumsum(h)[:-1] / np.diff(h)
    return c, np.linalg.eigvalsh(np.diag(np.r_[c, 0] + np.r_[0, c]) - np.diag(c, 1) - np.diag(c, -1))


def figure(S):
    import gluing_figures as gf
    import matplotlib.pyplot as plt
    fig = gf.canvas("Stacked sheets: the order of the sheets protects Yau’s bound",
                    "A mode with opposite signs on neighbouring sheets could fall below 2. For ordered, balanced sheets its "
                    "eigenvalue tends to 4 or more.")
    a = fig.add_axes([0.07, 0.15, 0.41, 0.66])
    R = [r for r in S if r["n"] == 20]
    a.axhspan(0.06, 1.94, color="#ff2e88", alpha=0.10, lw=0)
    for r in R:
        a.scatter([r["m"]], [0], s=500, color=gf.INK, zorder=3)
        a.scatter([r["m"]] * 4, r["lam"][1:5], s=900, color=gf.ORANGE, edgecolor=gf.BG, lw=3, zorder=3)
        a.scatter([r["m"]] * 7, r["lam"][5:12], s=500, color=gf.BLUE, edgecolor=gf.BG, lw=3, zorder=3)
        a.scatter([r["m"]], [r["odd"]], s=900, color=gf.AQUA, edgecolor=gf.BG, lw=3, zorder=4)
    a.axhline(4, color=gf.INK, lw=2, ls=(0, (6, 6)))
    gf.style(a, "", "eigenvalue")
    a.set(xlim=(R[0]["m"] - 0.5, R[-1]["m"] + 0.5), ylim=(-0.3, 6.6), xticks=[r["m"] for r in R])
    a.set_xticklabels([f"{r['m']} × {r['m']} necks\ngenus {r['genus']}" for r in R], fontsize=24)
    fig.text(0.07, 0.845, "Two sheets: computed minimal surfaces", fontsize=36, va="center")
    b = fig.add_axes([0.56, 0.15, 0.40, 0.66])
    b.axhspan(0.06, 1.94, color="#ff2e88", alpha=0.10, lw=0)
    for x, n in enumerate(range(2, 8)):
        h = np.arange(n) - (n - 1) / 2
        e = couplings(h)[1]
        b.scatter([x], [0], s=500, color=gf.INK, zorder=3)
        b.scatter([x], [e[1]], s=900, color=gf.AQUA, edgecolor=gf.BG, lw=3, zorder=3)
        b.scatter([x] * len(e[2:]), e[2:], s=500, color=gf.BLUE, edgecolor=gf.BG, lw=3, zorder=3)
    e = couplings(np.array([1.0, -2, 1]))[1]
    b.scatter([6.4], [0], s=500, color=gf.INK, zorder=3)
    b.scatter([6.4], [e[1]], s=900, color="#ff2e88", edgecolor=gf.INK, lw=3, zorder=3)
    b.scatter([6.4], [e[2]], s=500, color=gf.BLUE, edgecolor=gf.BG, lw=3, zorder=3)
    b.text(6.15, e[1], "4/3: bound fails", ha="right", va="center", fontsize=27)
    b.axhline(4, color=gf.INK, lw=2, ls=(0, (6, 6)))
    gf.style(b, "", "coupling eigenvalue")
    b.set(xlim=(-0.5, 6.9), ylim=(-0.6, 25), xticks=[*range(6), 6.4], yticks=[0, 2, 4, 10, 15, 20, 25])
    b.set_xticklabels([f"{n}\nsheets" for n in range(2, 8)] + ["3 sheets,\nnot ordered"], fontsize=24)
    fig.text(0.56, 0.845, "Any number of sheets: the limit", fontsize=36, va="center")
    fig.legend(handles=[plt.Line2D([], [], ls="", marker="o", ms=26, color=c, label=t) for c, t in
                        ((gf.ORANGE, "2: the coordinates"), (gf.AQUA, "first mode that differs between sheets"),
                         (gf.BLUE, "other modes"), ("#ff2e88", "sheets out of order"))],
               loc="lower center", ncol=4, fontsize=28, bbox_to_anchor=(0.5, 0.01))
    gf.save(fig, "11_stacks_8k.png")


if __name__ == "__main__":
    ms = [int(x) for x in sys.argv[1:]] or [4, 5, 6, 7, 8]
    with mp.Pool(4) as pool:
        S = pool.map(doubling, [(m, n) for m in ms[::-1] for n in (20, 12)], chunksize=1)
    S.sort(key=lambda r: (r["m"], r["n"]))
    if len(sys.argv) == 1:
        (gy.OUT / "doubling.json").write_text(json.dumps(S, indent=1) + "\n")
        figure(S)
