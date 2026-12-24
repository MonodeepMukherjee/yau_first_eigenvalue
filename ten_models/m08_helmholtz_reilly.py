"""Model 8.  Reilly's argument with a Helmholtz equation: an exact identity and a sharper bound.

S^n in S^{n+1} closed embedded minimal, f an eigenfunction, -Lap f = lambda f.  For 0 <= mu < n + 1
let U solve Lap U = -mu U on both sides of S with U = f on S, and put
        D(mu) = int |grad U|^2 - mu U^2,      M(mu) = int U^2 = -D'(mu).
Reilly's formula on the two sides (the curvature terms cancel) gives the identity
        (2 lambda - n) D = n mu (1 - mu/(n+1)) M + int |traceless Hessian of U|^2.
Since D is concave, D(mu) <= D(0) - mu M(0), and optimising over mu gives

Theorem.  lambda >= n / (1 + sqrt(1 - x)),   x = (n+1) int U^2 / int |grad U|^2  for harmonic U.

Choi-Wang's bound n/2 is the case x = 0; Yau's bound n is the case x = 1.
Corollary.  lambda_1 >= n/2 + n / (256 (n+1) (1 + L^2)),  L the largest principal curvature.
"""
import numpy as np
from common import (AQUA, BLUE, DIV, GRID, INK, INK2, ORANGE, fem, figure, ref_line, run,
                    save)
from m06_cone_spheres import quad
from scipy.linalg import solve
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import eigsh
from scipy.spatial import cKDTree
from scipy.special import hyp2f1


# ------------------------------------------------------------- exact solutions on S^p x S^q, S^n
def radial(p, q, l, m, mu, r, side):
    """Radial part of the solution, regular at r = 0 (side 0) or r = pi/2 (side 1), and derivative.
    Coordinates (cos r x, sin r y) with x in S^p, y in S^q; harmonics of degrees l and m."""
    n = p + q
    w = np.sqrt(n * n / 4 + mu)
    A, B = (l + m + n / 2 + w) / 2, (l + m + n / 2 - w) / 2
    c, s = np.cos(r), np.sin(r)
    g = c ** l * s ** m
    dg = -l * c ** (l - 1.0) * s ** (m + 1.0) + m * c ** (l + 1.0) * s ** (m - 1.0)
    C, z, dz = (m + (q + 1) / 2, s * s, 2 * s * c) if side == 0 else \
        (l + (p + 1) / 2, c * c, -2 * s * c)
    h, dh = hyp2f1(A, B, C, z), A * B / C * hyp2f1(A + 1, B + 1, C + 1, z)
    return g * h, dg * h + g * dh * dz


def clifford(p, q, l, m, mu):
    """lambda, D(mu), M(mu) for f = Y_l Z_m on the minimal S^p x S^q, normalised by |f| = 1."""
    n = p + q
    r0 = np.arctan(np.sqrt(q / p))
    lam = n * (l * (l + p - 1) / p + m * (m + q - 1) / q)
    gx, gw = np.polynomial.legendre.leggauss(60)
    D = M = 0
    for side, (a, b) in enumerate(((0, r0), (r0, np.pi / 2))):
        F0, dF0 = radial(p, q, l, m, mu, r0, side)
        r = (b - a) / 2 * gx + (a + b) / 2
        F = radial(p, q, l, m, mu, r, side)[0] / F0
        D += (1 if side == 0 else -1) * dF0 / F0
        M += (F ** 2 * (np.cos(r) / np.cos(r0)) ** p * (np.sin(r) / np.sin(r0)) ** q * gw).sum() \
            * (b - a) / 2
    return lam, D, M


def closed(N1, N2, n):
    """Closed Lawson surface as a welded mesh."""
    q = quad(1.0, 1.0, N1, N2, n)
    z, w = q.X[:, 0] + 1j * q.X[:, 1], q.X[:, 2] + 1j * q.X[:, 3]
    V, T = [], []
    for i in range(N1):
        for j in range(N2):
            if (i + j) % 2 == 0:
                a, b = z * np.exp(2j * np.pi * i / N1), w * np.exp(2j * np.pi * j / N2)
                T.append(q.T + len(V) * len(z))
                V.append(np.stack([a.real, a.imag, b.real, b.imag], 1))
    V, T = np.vstack(V), np.vstack(T)
    rep = np.arange(len(V))
    for i, j in sorted(cKDTree(V).query_pairs(1e-6)):
        rep[j] = min(rep[j], i)
    used, lab = np.unique(rep, return_inverse=True)
    return V[used], lab[T]


def triangle_potential(P, x):
    """Integral of 1/|x - y| over flat triangles P (m, 3, dim), points x (m, k, dim)."""
    out = 0
    e1 = P[:, 1] - P[:, 0]
    e1 /= np.linalg.norm(e1, axis=1, keepdims=True)
    e2 = P[:, 2] - P[:, 0]
    e2 -= (e2 * e1).sum(1, keepdims=True) * e1
    e2 /= np.linalg.norm(e2, axis=1, keepdims=True)
    y = x - P[:, None, 0]
    a, b = np.einsum("mkd,md->mk", y, e1), np.einsum("mkd,md->mk", y, e2)
    h = np.sqrt(np.maximum((y * y).sum(2) - a * a - b * b, 0))
    F = np.stack([np.einsum("mid,md->mi", P - P[:, :1], e) for e in (e1, e2)], 2)
    for i in range(3):
        p, q = F[:, i], F[:, (i + 1) % 3]
        t = (q - p) / np.linalg.norm(q - p, axis=1, keepdims=True)
        lm = (p[:, None, 0] - a) * t[:, None, 0] + (p[:, None, 1] - b) * t[:, None, 1]
        lp = (q[:, None, 0] - a) * t[:, None, 0] + (q[:, None, 1] - b) * t[:, None, 1]
        d = (p[:, None, 0] - a) * t[:, None, 1] - (p[:, None, 1] - b) * t[:, None, 0]
        r2 = d * d + h * h + 1e-30
        rm, rp = np.sqrt(r2 + lm * lm), np.sqrt(r2 + lp * lp)
        log = np.where(lm + lp > 0, np.log((rp + lp) / np.maximum(rm + lm, 1e-300)),
                       np.log((rm - lm) / np.maximum(rp - lp, 1e-300)))
        out = out + d * log - h * (np.arctan(d * lp / (r2 + h * rp))
                                   - np.arctan(d * lm / (r2 + h * rm)))
    return out


class Layer:
    """Single layer potentials of Delta + mu on a closed triangulated surface in S^3."""
    def __init__(self, V, T):
        self.V, self.T = V, T
        self.K, self.M, self.A = fem(V, T)
        c = V[T].mean(1)
        self.c = c / np.linalg.norm(c, axis=1, keepdims=True)
        nt = len(T)
        self.B = coo_matrix((np.full(3 * nt, 1 / 3), (np.repeat(np.arange(nt), 3), T.ravel())),
                            (nt, len(V))).tocsr()
        self.d = self.dist(self.c, self.c)
        with np.errstate(divide="ignore"):
            self.sing = self.A[:, None] * self.A / (4 * np.pi * self.d)
        # near pairs: exact inner integral, 16 points in the outer triangle
        P = V[T]
        size = max(np.linalg.norm(P[:, i] - P[:, (i + 1) % 3], axis=1).max() for i in range(3))
        sub = P[:, None]
        for _ in range(2):
            a, b, e = sub[:, :, 0], sub[:, :, 1], sub[:, :, 2]
            ab, be, ea = (a + b) / 2, (b + e) / 2, (e + a) / 2
            sub = np.stack([np.stack(t, 2) for t in ((a, ab, ea), (ab, b, be), (ea, be, e),
                                                     (ab, be, ea))], 2)
            sub = sub.reshape(nt, -1, 3, V.shape[1])
        sub = sub.mean(2)
        I, J = np.nonzero(self.d < 2.5 * size)
        v = np.concatenate([triangle_potential(P[J[k:k + 20000]], sub[I[k:k + 20000]]).mean(1)
                            for k in range(0, len(I), 20000)])
        near = coo_matrix((self.A[I] * v / (4 * np.pi), (I, J)), (nt, nt)).toarray()
        self.sing[I, J] = ((near + near.T) / 2)[I, J]
        self.P, self.reach = P, 2.5 * size

    def potential(self, J, mu, X):
        """U at points X of the sphere for one density J."""
        w, out = np.sqrt(1 + mu), []
        for k in range(0, len(X), 3000):
            x = X[k:k + 3000]
            d = np.maximum(self.dist(x, self.c), 1e-9)
            e = np.maximum(np.pi - d, 1e-6)
            G = np.sin(w * e) / (np.sin(w * np.pi) * np.sin(e)) * self.A
            i, j = np.nonzero(d < self.reach)
            G[i, j] += triangle_potential(self.P[j], x[i, None])[:, 0] - self.A[j] / d[i, j]
            out.append(G @ J / (4 * np.pi))
        return np.concatenate(out)

    @staticmethod
    def dist(x, y):
        q = np.maximum((x * x).sum(1)[:, None] + (y * y).sum(1) - 2 * x @ y.T, 0)
        return 2 * np.arcsin(np.minimum(np.sqrt(q) / 2, 1))

    def solve(self, f, mu):
        """D(mu) and M(mu) for the columns of f, and the density J (jump of the derivative)."""
        w, e = np.sqrt(1 + mu), np.pi - self.d        # G = sin(w e) / (4 pi sin(w pi) sin e)
        cp, sp = np.cos(w * np.pi), np.sin(w * np.pi)
        far = e < 1e-4
        e = np.where(far, 1.0, e)
        se, sw = np.sin(e), np.sin(w * e)
        with np.errstate(divide="ignore", invalid="ignore"):
            reg = np.where(far, w / sp, sw / (sp * se)) - 1 / self.d
            der = np.where(far, sp - np.pi * w * cp,
                           (e * np.cos(w * e) * sp - np.pi * cp * sw) / se)
        diag = np.diag_indices(len(e))
        reg[diag] = -w * cp / sp
        der[diag] = np.pi * w - cp * sp
        reg /= 4 * np.pi
        der /= 8 * np.pi * w * sp ** 2
        area = self.A[:, None] * self.A
        g = self.A[:, None] * (self.B @ f)            # piecewise constant density J
        J = solve(self.sing + area * reg, g, assume_a="sym", overwrite_a=True)
        return (g * J).sum(0), (J * ((area * der) @ J)).sum(0), J


def sphere(n, k, mu):
    """lambda, D, M for a spherical harmonic of degree k on the great sphere S^n."""
    w, a = np.sqrt(n * n / 4 + mu), k + n / 2
    gx, gw = np.polynomial.legendre.leggauss(60)

    def F(r):
        return np.sin(r) ** k * hyp2f1(a + w, a - w, a + 0.5, np.sin(r / 2) ** 2)
    r, h = np.pi / 4 * (gx + 1), 1e-5
    f0 = F(np.pi / 2)
    D = 2 * (F(np.pi / 2 + h) - F(np.pi / 2 - h)) / (2 * h) / f0
    return k * (k + n - 1), D, 2 * ((F(r) / f0) ** 2 * np.sin(r) ** n * gw).sum() * np.pi / 4


def identity_check(mu):
    """Both sides of the identity for f = cos(theta) on the Clifford torus."""
    lam, D, M = clifford(1, 1, 1, 0, mu)
    gx, gw = np.polynomial.legendre.leggauss(60)
    H = 0
    for side, a in enumerate((0, np.pi / 4)):
        r = np.pi / 8 * (gx + 1) + a
        F, dF = np.array(radial(1, 1, 1, 0, mu, r, side))
        F0 = radial(1, 1, 1, 0, mu, np.pi / 4, side)[0]
        F, dF = F / F0, dF / F0
        t, c2 = np.tan(r), np.cos(r) ** 2
        ddF = -(1 / t - t) * dF - (mu - 1 / c2) * F
        h = ddF ** 2 + 2 * (dF + t * F) ** 2 / c2 + (F / c2 + t * dF) ** 2 + (dF / t) ** 2
        H += (h * 2 * np.sin(r) * np.cos(r) * gw).sum() * np.pi / 8
    return (2 * lam - 2) * D, 2 * mu * (1 - mu / 3) * M + H - mu ** 2 * M / 3


def closed_form(x, n=1):
    return n / (1 + np.sqrt(np.maximum(1 - np.asarray(x), 0)))


MUS = np.r_[0.001, np.arange(0.4, 2.7, 0.4), 2.7, 2.97]


def surface(arg):
    """D and M on a Lawson surface, for x1, x3 and the next four eigenspaces."""
    N1, N2, n = arg
    V, T = closed(N1, N2, n)
    S = Layer(V, T)
    v, u = eigsh(S.K.tocsc(), k=22, M=S.M.tocsc(), sigma=-0.1)
    o = np.argsort(v)
    v, u = v[o], u[:, o]
    cut = np.flatnonzero(np.diff(v) > 0.015 * v[1:] + 1e-6) + 1
    groups = [g for g in np.split(np.arange(len(v)), cut) if g[0] > 4][:4]
    f = np.hstack([V[:, [0, 2]], u[:, 5:groups[-1][-1] + 1]])
    f /= np.sqrt((f * (S.M @ f)).sum(0))
    cols = [[0], [1]] + [list(g - 3) for g in groups]
    res = [S.solve(f, mu)[:2] for mu in MUS]
    return dict(N1=N1, N2=N2, lam=[2, 2] + [v[g].mean() for g in groups],
                D=np.array([[d[c].mean() for c in cols] for d, _ in res]).T,
                M=np.array([[e[c].mean() for c in cols] for _, e in res]).T)


def bound(mu, D, M, n=2):
    return n / 2 + n * mu * (1 - mu / (n + 1)) * np.asarray(M) / (2 * np.asarray(D))


def compute():
    from multiprocessing import Pool
    for mu in (0.3, 1.7, 2.9):
        print("identity on the Clifford torus, two sides: %.12f %.12f" % identity_check(mu))
    with Pool(2) as pool:
        lawson = pool.map(surface, [(6, 4, 8), (4, 4, 8), (6, 6, 6), (8, 4, 6)], chunksize=1)
    exact = np.array([clifford(1, 1, 1, 0, mu)[1:] for mu in MUS]).T
    ref = lawson[1]
    print("boundary elements against exact values on the Clifford torus: "
          f"{np.abs(ref['D'][0] / exact[0] - 1).max():.1e} for D, "
          f"{np.abs(ref['M'][0] / exact[1] - 1).max():.1e} for M")
    dots, tube = dict(sphere=[], torus=[], lawson=[]), []
    for n in range(2, 11):
        for k in (1, 2, 3):
            lam, D, M = sphere(n, k, 0.0)
            dots["sphere"].append((lam / n, (n + 1) * M / D))
    for p in range(1, 7):
        for q in range(1, 7):
            for l, m in ((1, 0), (0, 1), (1, 1), (2, 0), (2, 1), (3, 0), (2, 2)):
                lam, D, M = clifford(p, q, l, m, 0.0)
                n, L = p + q, np.sqrt(1 + max(p / q, q / p))
                dots["torus"].append((lam / n, (n + 1) * M / D))
                tube.append((D / (2 * (L + lam / L)), 1 / (8 * (L + lam / L)) / M))
    slack, drop = [], []
    for r in lawson:
        dots["lawson"] += [(a / 2, 3 * m / d)
                           for a, m, d in zip(r["lam"], r["M"][:, 0], r["D"][:, 0])]
        for a, D, M in zip(r["lam"], r["D"], r["M"]):
            slack.append((a - bound(MUS, D, M)).min())
            phi = np.log(D) + (a - 1) * np.log(MUS / (3 - MUS))
            drop.append(np.diff(phi).min())
    pts = np.array(sum(dots.values(), []))
    print(f"{len(pts)} eigenfunctions; min of lambda/n - bound: "
          f"{(pts[:, 0] - closed_form(pts[:, 1])).min():.4f}; min of lambda - bound(mu): "
          f"{min(slack):.4f}; smallest step of log Phi: {min(drop):.4f}")
    print("tube estimates of the corollary, largest ratio to the allowed value: "
          "%.3f for D(0), %.3f for 1/M(0)" % tuple(np.max(tube, 0)))
    best = max(dots["sphere"] + dots["torus"], key=lambda d: d[1])
    print(f"largest x among first eigenfunctions of spheres and products: {best[1]:.4f}, "
          f"bound {closed_form(best[1]):.4f} n")
    return dict(mu=MUS, lawson=lawson, dots=dots)


def draw(out):
    fig = figure("8 · Reilly's argument with a Helmholtz equation",
                 "Extend an eigenfunction f of the surface to both sides by ΔU = −μU. Reilly's "
                 "formula then gives a lower bound for λ at every μ. At μ = 0 it is Choi–Wang's "
                 "n/2.\nFor coordinate functions the kink at the surface fades as μ grows, and the "
                 "bound rises to n.", (16, 10.8))
    V, T = closed(6, 4, 8)
    S = Layer(V, T)
    f = V[:, :1]
    g = np.linspace(-1.9, 1.9, 120)
    a, b = np.meshgrid(g, g)
    q = 1 + a * a + b * b
    X = np.stack([2 * a / q, 2 * b / q, (2 - q) / q, 0 * a], 2).reshape(-1, 4)
    # the curve in which the surface meets the slice x4 = 0
    h = V[:, 3][T] - 1e-4
    seg = []
    for i in range(3):
        j = (i + 1) % 3
        on = h[:, i] * h[:, j] < 0
        t = np.where(on, h[:, i] / np.where(on, h[:, i] - h[:, j], 1), np.nan)[:, None]
        seg.append(V[T[:, i]] * (1 - t) + V[T[:, j]] * t)
    seg = np.stack(seg, 1)
    good = (~np.isnan(seg[:, :, 0])).sum(1) == 2
    seg = np.array([s[~np.isnan(s[:, 0])] for s in seg[good]])
    seg = seg[:, :, :2] / (1 + seg[:, :, 2:3])
    for col, mu in enumerate((0.001, 1.5, 2.97)):
        D, M, J = S.solve(f, mu)
        U = S.potential(J[:, 0], mu, X).reshape(a.shape)
        ax = fig.add_axes([0.035 + 0.325 * col, 0.44, 0.29, 0.39])
        lev = np.arange(-0.95, 0.96, 0.1)
        ax.contourf(a, b, U, levels=np.linspace(-1.05, 1.05, 43), cmap=DIV, extend="both")
        ax.contour(a, b, U, levels=lev, colors="white", linewidths=0.9, linestyles="solid")
        ax.plot(*np.stack([seg[:, 0], seg[:, 1], np.full((len(seg), 2), np.nan)], 1)
                .reshape(-1, 2).T, color=INK, lw=2.2)
        ax.set(xlim=(-1.9, 1.9), ylim=(-1.9, 1.9), aspect="equal", xticks=[], yticks=[])
        for side in ax.spines.values():
            side.set_visible(False)
        ax.set_title(f"μ = {0 if mu < 0.01 else mu:g}:  this proves λ ≥ "
                     f"{bound(mu, D[0], M[0]):.2f}", loc="center", fontsize=12)

    mus = np.array(out["mu"])
    ax = fig.add_axes([0.05, 0.075, 0.37, 0.28])
    for r, name, c in ((out["lawson"][1], "Clifford torus", AQUA),
                       (out["lawson"][0], "Lawson surface, genus 2", BLUE)):
        ax.plot(mus, bound(mus, r["D"][0], r["M"][0]), color=c, label=name)
        ax.plot(mus, bound(mus, r["D"][2], r["M"][2]), color=c, lw=1.4, ls=(0, (2, 2)))
    ref_line(ax, 2, "n = 2", side="left", dy=-13)
    ax.annotate("coordinate functions", (1.62, 1.55), xytext=(-8, 8), ha="right",
                textcoords="offset points", fontsize=10, color=INK2)
    ax.annotate("next eigenfunctions (λ = 4 and 3.0)", (2.05, 1.09), xytext=(0, 9),
                ha="center", textcoords="offset points", fontsize=10, color=INK2)
    ax.set(xlim=(0, 3), ylim=(0.9, 2.12), xlabel="μ", ylabel="lower bound for λ",
           title="Lower bound at each μ, on Lawson surfaces")
    ax.legend(loc="center right", bbox_to_anchor=(1, 0.45), fontsize=9.5)

    ax = fig.add_axes([0.50, 0.075, 0.47, 0.28])
    x = np.linspace(0, 1, 400)
    ax.fill_between(x, 0.4, closed_form(x), color=GRID, lw=0)
    ax.plot(x, closed_form(x), color=INK, lw=2)
    for key, c, name in (("torus", BLUE, "products of spheres, n ≤ 12"),
                         ("sphere", AQUA, "great spheres, n ≤ 10"),
                         ("lawson", ORANGE, "Lawson surfaces, genus 1 to 4")):
        d = np.array(out["dots"][key])
        ax.plot(d[:, 1], d[:, 0], "o", ms=7, color=c, mec="white", mew=0.9, label=name)
    ref_line(ax, 1, "Yau: λ₁ = n", side="left", dy=5)
    ax.text(0.66, 0.495, "impossible: λ < n / (1 + √(1 − x))", ha="center", fontsize=10.5,
            color=INK)
    ax.text(0.33, 0.8, "not excluded, and empty in all examples", ha="center", fontsize=10,
            color=INK2)
    ax.set(xlim=(0, 1), ylim=(0.45, 8), yscale="log",
           xlabel="x = (n+1) ∫U² / ∫|∇U|² for the harmonic extension", ylabel="λ / n",
           title="Every eigenfunction lies above the curve")
    ax.minorticks_off()
    ax.set_yticks([0.5, 1, 2, 4, 8], ["0.5", "1", "2", "4", "8"])
    ax.legend(loc="upper right", fontsize=9.5)
    save(fig, "m08_helmholtz_reilly")


if __name__ == "__main__":
    run("m08_helmholtz_reilly", compute, draw)
