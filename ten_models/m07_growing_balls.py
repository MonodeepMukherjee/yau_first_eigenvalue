"""Model 7.  From the Fraser-Li conjecture to Yau's conjecture by growing a ball.

B_R is the geodesic ball of radius R <= pi/2 around c in S^3, and S in B_R an embedded minimal
surface that meets the boundary sphere orthogonally.  Let 0 = tau_0 < tau_1 <= ... be the critical
values of
        int_S |grad f|^2  /  ( 2 int_S f^2 + cot(R) int_{boundary} f^2 ).
The three coordinates orthogonal to c have tau = 1.  Conjecture C(R): tau_1 = 1.
For R = pi/2 the surface doubles by reflection to a closed one and C is Yau's conjecture for it.
For R -> 0 it is the Fraser-Li conjecture sigma_1 = 1 in the flat unit ball.

Theorem A.  tau_1 > 1/2 for every embedded S and every R < pi/2 (proof in the README).
Theorem B.  tau_1 = 1 if S is a disc with one arc on each of the four sides of a mirror chamber.

Numerics: start with half of the Lawson surface xi_{m,1} (genus 0, m + 1 boundary curves, R = pi/2)
and follow it with Newton's method down to R = 0.
"""
import numpy as np
from common import (AQUA, BLUE, DIV, GRID, INK, INK2, ORANGE, RED, fem, figure, ref_line,
                    render_mesh, run, save)
from m06_cone_spheres import chamber, quad
from scipy.sparse import coo_matrix, diags
from scipy.sparse.linalg import eigsh, spsolve
from scipy.spatial import cKDTree

C = np.array([0.0, -1.0, 0.0, 0.0])


def area_derivatives(X, T, N, XX):
    """Gradient and Hessian of the area when vertex i moves as X_i + u N_i + u^2 XX_i / 2."""
    x, nn, xx = X[T], N[T], XX[T]
    e = [x[:, 1] - x[:, 0], x[:, 2] - x[:, 0]]
    Z = np.zeros_like(x[:, 0])
    d = [[-nn[:, 0], nn[:, 1], Z], [-nn[:, 0], Z, nn[:, 2]]]
    dd = [[-xx[:, 0], xx[:, 1], Z], [-xx[:, 0], Z, xx[:, 2]]]

    def dot(p, q):
        return (p * q).sum(1)
    G = {(i, j): dot(e[i], e[j]) for i in range(2) for j in range(2)}
    D = G[0, 0] * G[1, 1] - G[0, 1] ** 2
    G1 = {(i, j, a): dot(d[i][a], e[j]) + dot(e[i], d[j][a])
          for i, j in ((0, 0), (1, 1), (0, 1)) for a in range(3)}

    def G2(i, j, a, b):
        r = dot(d[i][a], d[j][b]) + dot(d[i][b], d[j][a])
        return r + dot(dd[i][a], e[j]) + dot(e[i], dd[j][a]) if a == b else r
    D1 = [G1[0, 0, a] * G[1, 1] + G[0, 0] * G1[1, 1, a] - 2 * G[0, 1] * G1[0, 1, a]
          for a in range(3)]
    grad = np.bincount(T.T.ravel(), np.concatenate([w / (4 * np.sqrt(D)) for w in D1]), len(X))
    I, J, V = [], [], []
    for a in range(3):
        for b in range(3):
            D2 = (G2(0, 0, a, b) * G[1, 1] + G1[0, 0, a] * G1[1, 1, b] + G1[0, 0, b] * G1[1, 1, a]
                  + G[0, 0] * G2(1, 1, a, b) - 2 * G1[0, 1, a] * G1[0, 1, b]
                  - 2 * G[0, 1] * G2(0, 1, a, b))
            I.append(T[:, a])
            J.append(T[:, b])
            V.append(D2 / (4 * np.sqrt(D)) - D1[a] * D1[b] / (8 * D ** 1.5))
    return grad, coo_matrix((np.concatenate(V), (np.concatenate(I), np.concatenate(J))),
                            (len(X), len(X))).tocsr()


class Piece:
    """The surface in one chamber: sides on three mirrors and one free side on the sphere dB_R."""
    def __init__(self, m, n=16):
        q = quad(1.0, 1.0, 4, 2 * (m + 1), n)
        self.m, self.R = m, np.pi / 2
        self.X, self.T, flat = chamber(q)
        x, y = flat.T
        w = 2 * np.pi / (2 * (m + 1))                 # chamber width in phi
        self.free = np.abs(x + y - 1) < 1e-9
        self.mirrors = [(np.abs(x - y - 1) < 1e-9, np.array([1.0, 0, 0, 0])),
                        (np.abs(x - y) < 1e-9, np.array([0, 0, 0, 1.0])),
                        (np.abs(x + y) < 1e-9, np.array([0, 0, np.sin(w), np.cos(w)])),
                        (x + np.abs(y) < 1e-9, np.array([0, 0, 1.0, 0])),   # corner P lies on two
                        (x + np.abs(y) < 1e-9, np.array([0, 0, 0, 1.0]))]
        self.place(self.X)
        idx = np.flatnonzero(self.free)
        self.side = idx[np.argsort(y[idx])]           # free boundary polygon, from Q to the centre

    def tangent(self, W):
        W = W - (W * self.X).sum(1, keepdims=True) * self.X
        f = self.free
        W[f] -= np.outer(W[f] @ C, C)
        Y = self.X[f] - np.outer(self.X[f] @ C, C)
        Y /= np.linalg.norm(Y, axis=1, keepdims=True)
        W[f] -= (W[f] * Y).sum(1, keepdims=True) * Y
        for on, e in self.mirrors:
            W[on] -= np.outer(W[on] @ e, e)
        return W

    def normals(self):
        from lawson_spectrum import vertex_normals
        N = self.tangent(vertex_normals(self.X, self.T))
        return N / np.linalg.norm(N, axis=1, keepdims=True)

    def place(self, X):
        """Back to the sphere, the mirrors, and the free side back to dB_R."""
        for on, e in self.mirrors:
            X[on] -= np.outer(X[on] @ e, e)
        X = X / np.linalg.norm(X, axis=1, keepdims=True)
        f = self.free
        Y = X[f] - np.outer(X[f] @ C, C)
        X[f] = np.cos(self.R) * C + np.sin(self.R) * Y / np.linalg.norm(Y, axis=1, keepdims=True)
        self.X = X

    def newton(self, tol=1e-10, itmax=30):
        self.hist = []
        for _ in range(itmax):
            N = self.normals()
            XX = -self.X
            f = self.free
            XX[f] = -(self.X[f] - np.cos(self.R) * C) / np.sin(self.R) ** 2
            g, H = area_derivatives(self.X, self.T, N, XX)
            A = fem(self.X, self.T)[2]
            lump = np.bincount(self.T.ravel(), np.repeat(A / 3, 3), len(self.X))
            self.hist.append(np.abs(g / lump).max() * np.sin(self.R))
            if self.hist[-1] < tol:
                break
            u = spsolve(H.tocsc(), -g)
            u *= min(1, 0.1 * np.sin(self.R) / np.abs(u).max())
            self.place(self.X + u[:, None] * N)
        return self

    def shrink(self, R):
        """Scale distances to the centre c, a starting guess for the smaller ball."""
        t = self.X @ C
        rho = np.arccos(np.clip(t, -1, 1)) * R / self.R
        W = self.X - np.outer(t, C)
        W /= np.maximum(np.linalg.norm(W, axis=1, keepdims=True), 1e-300)
        self.R = R
        self.place(np.outer(np.cos(rho), C) + np.sin(rho)[:, None] * W)
        return self

    def relax(self, sweeps=20):
        """Tangential smoothing towards the mean of the neighbours (one-sided on the sides)."""
        T = self.T
        n = len(self.X)
        W = coo_matrix((np.ones(6 * len(T)), (np.r_[T[:, 0], T[:, 1], T[:, 2], T[:, 1], T[:, 2],
                       T[:, 0]], np.r_[T[:, 1], T[:, 2], T[:, 0], T[:, 0], T[:, 1], T[:, 2]])),
                       (n, n)).tocsr()
        W = diags(1 / np.asarray(W.sum(1)).ravel()) @ W
        corner = sum(on.astype(int) for on, _ in self.mirrors) + self.free > 1
        for _ in range(sweeps):
            N = self.normals()
            D = self.tangent(W @ self.X - self.X)
            D -= (D * N).sum(1, keepdims=True) * N
            D[corner] = 0
            self.place(self.X + 0.5 * D)
        return self

    def full(self):
        """All mirror images glued: the whole surface in B_R, with its free boundary edges."""
        w = 2 * np.pi / (2 * (self.m + 1))
        ops = []
        for j in range(self.m + 1):
            c, s = np.cos(2 * w * j), np.sin(2 * w * j)
            rot = np.eye(4)
            rot[2:, 2:] = [[c, -s], [s, c]]
            for flip in (np.eye(4), np.diag([1.0, 1, 1, -1])):
                for ref in (np.eye(4), np.diag([-1.0, 1, 1, 1])):
                    ops.append(rot @ flip @ ref)
        P = np.vstack([self.X @ o.T for o in ops])
        n = len(self.X)
        tree = cKDTree(P)
        rep = np.arange(len(P))
        for i, j in tree.query_pairs(1e-7 * np.sin(self.R)):
            a, b = sorted((i, j))
            rep[b] = min(rep[b], rep[a], a)
        for _ in range(4):
            rep = rep[rep]
        used, lab = np.unique(rep, return_inverse=True)
        T = np.vstack([lab[self.T + k * n] for k in range(len(ops))])
        E = np.vstack([lab[np.c_[self.side[:-1], self.side[1:]] + k * n] for k in range(len(ops))])
        return P[used], T, E, lab.reshape(len(ops), n)


def boundary_mass(X, E):
    L = np.linalg.norm(X[E[:, 0]] - X[E[:, 1]], axis=1)
    I, J = np.r_[E[:, 0], E[:, 1], E[:, 0], E[:, 1]], np.r_[E[:, 0], E[:, 1], E[:, 1], E[:, 0]]
    return coo_matrix((np.r_[L / 3, L / 3, L / 6, L / 6], (I, J)), (len(X), len(X))).tocsr()


def spectrum(p, nev=8):
    """tau_0 = 0 <= tau_1 <= ...: int |grad f|^2 against 2 int f^2 + cot(R) int_{boundary} f^2."""
    X, T, E, lab = p.full()
    K, M, A = fem(X, T)
    B = boundary_mass(X, E)
    v, u = eigsh(K.tocsc(), k=nev, M=(2 * M + B / np.tan(p.R)).tocsc(), sigma=-0.3)
    o = np.argsort(v)
    return v[o], u[:, o], X, T, E, A.sum()


def path(arg):
    """Follow one surface through the balls; one record per radius."""
    m, n, radii = arg
    p, out = Piece(m, n).newton(), []
    for R in radii:
        p.shrink(R * np.pi / 2).relax(5 * (n // 12) ** 2).newton()
        tau, _, X, T, E, area = spectrum(p)
        Q = p.X[p.side[0]]
        out.append(dict(tau=tau, res=p.hist[-1], area=area / np.sin(p.R) ** 2,
                        length=np.linalg.norm(X[E[:, 0]] - X[E[:, 1]], axis=1).sum() / np.sin(p.R),
                        rib=np.degrees(np.arctan2(Q[3], Q[2]) + np.pi / (m + 1)),
                        chi=len(X) + len(T) - (3 * len(T) + len(E)) // 2))
    return out


def reilly_check(R=1.1, seed=1, n=24):
    """Both sides of Reilly's formula with a right-angled edge, for a random quadratic function on
    the half ball {x3 > 0} of B_R: S is the flat disc x3 = 0, G the hemisphere of the boundary."""
    rng, k = np.random.default_rng(seed), 1 / np.tan(R)
    A, b = rng.normal(size=(4, 4)), rng.normal(size=4)
    A = A + A.T
    gx, gw = np.polynomial.legendre.leggauss(n)
    rho, wr, th, wt = R * (gx + 1) / 2, R * gw / 2, np.pi * (gx + 1) / 4, np.pi * gw / 4
    phi, wp = np.arange(n) * 2 * np.pi / n, 2 * np.pi / n

    def pt(r, t, p):
        return np.array([np.cos(r), np.sin(r) * np.sin(t) * np.cos(p),
                         np.sin(r) * np.sin(t) * np.sin(p), np.sin(r) * np.cos(t)])

    def jet(x):
        D, P = 2 * A @ x + b, np.eye(4) - np.outer(x, x)
        return P @ D, 2 * P @ A @ P - (x @ D) * P     # gradient and Hessian on the sphere
    left = right = 0
    down = np.array([0, 0, 0, -1.0])
    for p in phi:
        for r, w in zip(rho, wr):
            for t, v in zip(th, wt):
                g, H = jet(pt(r, t, p))
                left += (np.trace(H) ** 2 - (H * H).sum() - 2 * g @ g) * np.sin(r) ** 2 \
                    * np.sin(t) * w * v * wp
            g, H = jet(pt(r, np.pi / 2, p))
            right += 2 * (g @ down) * (np.trace(H) - down @ H @ down) * np.sin(r) * w * wp
        for t, v in zip(th, wt):
            nu = pt(R + np.pi / 2, t, p)
            g, H = jet(pt(R, t, p))
            un = g @ nu
            right += (2 * un * (np.trace(H) - nu @ H @ nu - 2 * k * un) + 2 * k * un ** 2
                      + k * (g @ g - un ** 2)) * np.sin(R) ** 2 * np.sin(t) * v * wp
        g, _ = jet(pt(R, np.pi / 2, p))
        right -= 2 * (g @ down) * (g @ pt(R + np.pi / 2, np.pi / 2, p)) * np.sin(R) * wp
    return left, right


KNOWN = {1: 10.4748, 2: 12.0120}                      # sigma_1 L of Kao, Osting and Oudet


def compute():
    from multiprocessing import Pool
    print("Reilly's formula with an edge, two sides: %.10f %.10f" % reilly_check())
    radii = np.r_[np.linspace(1, 0.05, 20), 0.01]
    ms = (1, 2, 3, 4)
    with Pool(3) as pool:
        res = pool.map(path, [(m, n, radii) for n in (24, 12) for m in ms], chunksize=1)
    out = dict(radii=radii, m=ms, runs=[])
    for i, m in enumerate(ms):
        fine, coarse = res[i], res[i + len(ms)]
        assert all(r["res"] < 1e-9 and r["chi"] == 1 - m for r in fine + coarse)
        ex = {k: np.array([(4 * f[k] - c[k]) / 3 for f, c in zip(fine, coarse)])
              for k in ("tau", "length", "area", "rib")}
        out["runs"].append(ex)
        print(f"m={m}: max |tau_1..3 - 1| = {np.abs(ex['tau'][:, 1:4] - 1).max():.1e}, "
              f"min tau_4 = {ex['tau'][:, 4].min():.3f}, flat boundary length "
              f"{ex['length'][-1]:.4f}" + (f" (published {KNOWN[m]})" if m in KNOWN else ""))
    return out


def draw(out):
    fig = figure("7 · Growing a ball: from the Fraser–Li conjecture to Yau's",
                 "Cut a Lawson surface along a mirror sphere and shrink that hemisphere to a small "
                 "ball, letting the surface follow. The end point is a free boundary surface in "
                 "the flat ball.\nOne statement, τ₁ = 1, is Yau's conjecture at the start and the "
                 "Fraser–Li conjecture at the end. τ₁ > ½ is proved for every embedded surface and "
                 "every radius.", (16, 10.2))
    view = (24, 78)
    p = Piece(2, 16).newton()
    stops = {1.0: "R = 90°: half of Lawson's genus-2 surface", 0.7: "R = 63°", 0.4: "R = 36°",
             0.02: "Limit R = 0: free boundary surface in the flat ball"}
    col = 0
    for R in np.round(np.r_[np.linspace(1, 0.1, 10), 0.02], 3):
        p.shrink(R * np.pi / 2).relax(8).newton()
        if R not in stops:
            continue
        ax = fig.add_axes([0.015 + 0.245 * col, 0.465, 0.235, 0.37])
        tau, u, X, T, E, _ = spectrum(p)
        Y = X[:, [2, 3, 0]] / (1 + X @ C)[:, None] / np.tan(p.R / 2)
        f = X[:, 2] / np.abs(X[:, 2]).max()
        t = np.linspace(0, 2 * np.pi, 200)
        ax.fill(np.cos(t), np.sin(t), color=GRID, alpha=0.45, lw=0, zorder=-5)
        ax.plot(np.cos(t), np.sin(t), color=INK2, lw=1, zorder=-4)
        render_mesh(ax, Y, T, f, DIV, -1, 1, view, ambient=0.5)
        ax.set(xlim=(-1.03, 1.03), ylim=(-1.03, 1.03))
        fig.text(0.1325 + 0.245 * col, 0.435, stops[R], ha="center", fontsize=11, color=INK)
        col += 1

    x = 90 * np.array(out["radii"])
    colors = (AQUA, BLUE, ORANGE, RED)
    ax = fig.add_axes([0.05, 0.075, 0.27, 0.285])
    for m, r, c in zip(out["m"], out["runs"], colors):
        tau = np.array(r["tau"])
        ax.plot(x, tau[:, 4], color=c, label=f"{m + 1} boundary curves")
        ax.plot(x, tau[:, 1:4].mean(1), color=c, lw=2)
    ax.axhspan(0, 0.5, color=GRID, alpha=0.8, lw=0)
    ax.text(45, 0.25, "impossible for embedded surfaces (Theorem A)", ha="center", va="center",
            fontsize=10, color=INK2)
    ax.text(88, 1.07, "τ₁ = τ₂ = τ₃ = 1", ha="right", fontsize=10.5, color=INK)
    ax.text(20, 2.08, "τ₄", fontsize=10.5, color=INK)
    ax.set(xlim=(0, 90), ylim=(0, 3.8), xlabel="radius R of the ball (degrees)", ylabel="τ",
           xticks=range(0, 91, 15), title="Nothing crosses 1 on the way")
    ax.legend(loc="upper left", fontsize=9.5, ncol=2)

    ax = fig.add_axes([0.385, 0.075, 0.27, 0.285])
    for m, r, c in zip(out["m"], out["runs"], colors):
        ax.plot(x, r["length"], color=c)
        ax.annotate(f"{m + 1} curves", (12, np.interp(12, x[::-1], r["length"][::-1])),
                    xytext=(0, 5 if m == 4 else -14), textcoords="offset points", fontsize=10,
                    color=INK)
        if m in KNOWN:
            ax.plot(0, KNOWN[m], "o", ms=9, color=c, mec="white", mew=1.4, clip_on=False, zorder=5)
    ax.plot([], [], "o", ms=8, color=INK2, label="published values, flat ball")
    ax.set(xlim=(0, 90), ylim=(8.6, 13.1), xlabel="radius R of the ball (degrees)",
           ylabel="boundary length / sin R",
           xticks=range(0, 91, 15), title="Check against published surfaces")
    ax.legend(loc="lower left", fontsize=9.5)

    ax = fig.add_axes([0.72, 0.075, 0.265, 0.285])
    for m, r, c in zip(out["m"], out["runs"], colors):
        ax.semilogy(x, r["rib"], color=c)
        ax.annotate(f"{m + 1} curves", (x[-3], r["rib"][-3]), xytext=(0, 5),
                    textcoords="offset points", fontsize=10, color=INK)
    ax.set(xlim=(0, 90), xlabel="radius R of the ball (degrees)", ylabel="half-width (degrees)",
           xticks=range(0, 91, 15), title="Ribs between neighbouring holes")
    ax.minorticks_off()
    ax.set_yticks([3, 5, 10, 20, 40], ["3", "5", "10", "20", "40"])
    save(fig, "m07_growing_balls")


if __name__ == "__main__":
    run("m07_growing_balls", compute, draw)
