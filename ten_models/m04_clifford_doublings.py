"""Model 4.  Doublings of the Clifford torus, built numerically.

Two parallel copies of the Clifford torus joined by k x m catenoidal necks: closed embedded minimal
surfaces of genus km + 1 in S^3 (existence: Kapouleas-Yang, Wiygul for many necks).  By reflections
in the mirror planes theta in (pi/k)Z, phi in (pi/m)Z everything is determined by one cell
[0, pi/k] x [0, pi/m] with a quarter neck at the corner (0, 0).

1. Start from the linearised doubling solution (Green's function + catenoid).
2. Newton iteration (exact Hessian of the triangulated area), free boundary on the mirror planes.
3. Laplace spectrum of the whole surface from Bloch waves e^{2 pi i (p a/k + q b/m)}.
4. For k = m the number of necks per side can be varied continuously; the family has a fold.
"""
import numpy as np
from common import (AQUA, BLUE, DIV, INK, INK2, ORANGE, fem, figure, ref_line, render_mesh, run,
                    save, stereo)
from scipy.interpolate import CubicSpline
from scipy.sparse import coo_matrix, diags, identity, kron
from scipy.sparse.linalg import eigsh, splu, spsolve
from scipy.spatial import cKDTree


def lattice_green(x, y, a, b, lam=4.0, N=400):
    """Sum over the lattice aZ x bZ of the Green's function of -Lap - lam on the plane quotient."""
    y, w = np.abs(y), np.sqrt(lam)
    n = np.arange(1, N)[:, None]
    k = 2 * np.pi * n / a
    kap = np.sqrt(k * k - lam + 0j)
    first = -np.cos(w * (b / 2 - y)) / (2 * a * w * np.sin(w * b / 2))
    z = np.exp(-2 * np.pi * y / a)
    closed = -np.log(1 - 2 * z * np.cos(2 * np.pi * x / a) + z * z) / (4 * np.pi)
    term = (np.exp(-kap * y) + np.exp(-kap * (b - y))) / (kap * (1 - np.exp(-kap * b)))
    return first + closed + (np.cos(k * x) * (term.real - np.exp(-k * y) / k)).sum(0) / a


def neck_radius(k, m):
    """Waist from the linearised doubling equation 2 G_reg + log(2/tau)/pi = 0."""
    a, b, e = np.sqrt(2) * np.pi / k, np.sqrt(2) * np.pi / m, 1e-4
    reg = lattice_green(np.array([e]), np.array([0.0]), a, b)[0] + np.log(e) / (2 * np.pi)
    return 2 * np.exp(2 * np.pi * reg)


def embed(theta, phi, r):
    return np.stack([np.sin(r) * np.cos(theta), np.sin(r) * np.sin(theta),
                     np.cos(r) * np.cos(phi), np.cos(r) * np.sin(phi)], -1)


class Cell:
    """One mirror cell of the doubling: grid (s, alpha), s < 0 lower sheet, s = 0 waist."""
    def __init__(self, k, m, na=24, tau=None):
        self.k, self.m, self.na = k, m, na
        a, b = np.pi / np.sqrt(2) / k, np.pi / np.sqrt(2) / m
        tau = neck_radius(k, m) if tau is None else tau
        self.tau_ld = tau
        ac = np.arctan2(b, a)
        al = np.r_[np.linspace(0, ac, na // 2 + 1), np.linspace(ac, np.pi / 2, na // 2 + 1)[1:]]
        R = np.minimum(a / np.maximum(np.cos(al), 1e-12), b / np.maximum(np.sin(al), 1e-12))
        ns = max(na // 2, int(np.ceil(np.arccosh(R.mean() / tau) / (np.pi / 2 / na))))
        s = np.linspace(-1, 1, 2 * ns + 1)
        S, AL = np.meshgrid(s, al, indexing="ij")
        rho = tau * np.cosh(S * np.arccosh(np.maximum(R / tau, 1.0001)))
        x, y = rho * np.cos(AL), rho * np.sin(AL)
        x[:, -1], y[:, 0] = 0, 0
        h = -2 * np.pi * tau * lattice_green(x.ravel(), y.ravel(), 2 * a, 2 * b).reshape(x.shape)
        h += tau * (np.arccosh(np.maximum(rho / tau, 1)) - np.log(2 * rho / tau))
        X = embed(np.sqrt(2) * x, np.sqrt(2) * y, np.pi / 4 + np.sign(S) * h)
        self.X = X.reshape(-1, 4)
        self.connect(ns)

    def connect(self, ns):
        """Triangles, boundary flags and mirror planes of the (2 ns + 1) x (na + 1) grid."""
        k, m, na = self.k, self.m, self.na
        self.shape = (2 * ns + 1, na + 1)
        i, j = (w.ravel() for w in np.meshgrid(np.arange(2 * ns), np.arange(na), indexing="ij"))
        p, q = i * (na + 1) + j, (i + 1) * (na + 1) + j
        flip = (i < ns) ^ (j < na // 2)
        self.T = np.vstack([np.c_[p, q, q + 1][flip], np.c_[p, q + 1, p + 1][flip],
                            np.c_[p, q, p + 1][~flip], np.c_[q, q + 1, p + 1][~flip]])
        self.planes = np.array([[0, 1, 0, 0], [np.sin(np.pi / k), -np.cos(np.pi / k), 0, 0],
                                [0, 0, 0, 1], [0, 0, np.sin(np.pi / m), -np.cos(np.pi / m)]])
        i, j = (w.ravel() for w in np.meshgrid(np.arange(2 * ns + 1), np.arange(na + 1),
                                               indexing="ij"))
        outer = (i == 0) | (i == 2 * ns)              # theta = 0, pi/k and phi = 0, pi/m
        self.on = [j == na, outer & (j <= na // 2), j == 0, outer & (j >= na // 2)]

    def project(self, W):
        """Component tangent to the sphere and to the mirror planes a vertex lies on."""
        W = W - (W * self.X).sum(1, keepdims=True) * self.X
        for on, n in zip(self.on, self.planes):
            W[on] -= np.outer(W[on] @ n, n)
        return W

    def normals(self):
        from lawson_spectrum import vertex_normals
        N = self.project(vertex_normals(self.X, self.T))
        return N / np.linalg.norm(N, axis=1, keepdims=True)

    def waist(self):
        """Distance from the vertices of the narrowest ring to the axis of the neck."""
        d = np.arcsin(np.hypot(self.X[:, 1], self.X[:, 3])).reshape(self.shape)
        return d.min(0)

    def remesh(self, na=None, sweeps=3):
        """Slide vertices along the surface: catenoidal spacing along the lines of constant alpha,
        even spacing along each half of the rings, and as many rings as well-shaped cells need."""
        c = np.array([1, 0, 1, 0]) / np.sqrt(2)
        X, na = self.X.reshape(*self.shape, 4), na or self.na

        def slide(L, n, catenoidal=False):
            d = np.arccos(np.clip((L[1:] + L[:-1]) @ c / 2, -1, 1)) if catenoidal else 1
            t = np.r_[0, np.cumsum(np.linalg.norm(np.diff(L, axis=0), axis=1) / d)]
            return CubicSpline(t, L)(np.linspace(0, t[-1], n)), t[-1]
        ns = None
        for _ in range(sweeps):
            h = (X.shape[1] - 1) // 2
            X = np.array([np.vstack([slide(r[:h + 1], na // 2 + 1)[0],
                                     slide(r[h:], na // 2 + 1)[0][1:]]) for r in X])
            if ns is None:
                size = np.mean([slide(X[:, j], 5, True)[1] for j in range(na + 1)])
                ns = max(4, int(np.ceil(size / np.pi * na)))
            X = np.stack([slide(X[:, j], 2 * ns + 1, True)[0] for j in range(na + 1)], 1)
            X /= np.linalg.norm(X, axis=2, keepdims=True)
        self.X, self.na = X.reshape(-1, 4), na
        self.connect(ns)
        for on, n in zip(self.on, self.planes):
            self.X[on] -= np.outer(self.X[on] @ n, n)
        self.X /= np.linalg.norm(self.X, axis=1, keepdims=True)
        return self

    def relax(self, sweeps=80, omega=0.8):
        """Tangential harmonic smoothing: every vertex moves towards the mean of its four grid
        neighbours; neighbours outside the cell are mirror images."""
        h, na = self.na // 2, self.na

        def mirror(Y, n):
            return Y - 2 * np.outer(Y @ n, n)
        for _ in range(sweeps):
            X = self.X.reshape(*self.shape, 4)
            G = np.zeros((X.shape[0] + 2, X.shape[1] + 2, 4))
            G[1:-1, 1:-1] = X
            G[1:-1, 0] = mirror(X[:, 1], self.planes[2])
            G[1:-1, -1] = mirror(X[:, -2], self.planes[0])
            for g, src in ((0, X[1]), (-1, X[-2])):
                G[g, 1:h + 2] = mirror(src[:h + 1], self.planes[1])
                G[g, h + 1:-1] = mirror(src[h:], self.planes[3])
            L = (G[:-2, 1:-1] + G[2:, 1:-1] + G[1:-1, :-2] + G[1:-1, 2:]) / 4 - X
            L[0, h] = L[-1, h] = 0
            N = self.normals()
            L = self.project(L.reshape(-1, 4))
            L -= (L * N).sum(1, keepdims=True) * N
            self.X = self.X + omega * L
            self.X /= np.linalg.norm(self.X, axis=1, keepdims=True)
        return self

    def lump_area(self, A):
        return np.bincount(self.T.ravel(), np.repeat(A / 3, 3), len(self.X))

    def aspect(self):
        """Mean ratio of the grid spacings along s and along alpha."""
        X = self.X.reshape(*self.shape, 4)
        a = np.linalg.norm(np.diff(X, axis=0), axis=2)[:, 1:-1]
        b = np.linalg.norm(np.diff(X, axis=1), axis=2)[1:-1]
        return np.exp(np.log(a).mean() - np.log(b).mean())

    def min_angle(self):
        x = self.X[self.T]
        a = []
        for i in range(3):
            p, q = x[:, (i + 1) % 3] - x[:, i], x[:, (i + 2) % 3] - x[:, i]
            a.append((p * q).sum(1) / np.linalg.norm(p, axis=1) / np.linalg.norm(q, axis=1))
        return np.degrees(np.arccos(np.max(a)))

    def neck(self):
        """Mean distance of the middle ring to the neck axis."""
        i = np.arange(self.na + 1) + (self.na + 1) * (self.shape[0] // 2)
        return np.arcsin(np.linalg.norm(self.X[i] * [0, 1, 0, 1], axis=1)).mean()

    def height(self):
        """Distance of the upper sheet from the Clifford torus at the far corner (pi/k, pi/m)."""
        X = self.X[self.shape[1] * (self.shape[0] - 1) + self.na // 2]
        return np.arctan2(np.hypot(X[0], X[1]), np.hypot(X[2], X[3])) - np.pi / 4

    def newton_at_height(self, h, tol=1e-9, itmax=25):
        """Solve for the surface together with the lattice (k = m, a real number) at given height.
        Unlike the lattice, the height keeps increasing along the whole family."""
        c, hist = self, []
        v = self.shape[1] * (self.shape[0] - 1) + self.na // 2
        for _ in range(itmax):
            N = c.normals()
            g, H = area_derivatives(c.X, c.T, N)
            hist.append(np.abs(g).max())
            h0 = c.height()
            if (hist[-1] < tol * 1e-2 and abs(h0 - h) < tol) or not np.isfinite(hist[-1]):
                break
            e = 1e-5
            d = c.moved_to(c.k + e, c.m + e)
            gm = (area_derivatives(d.X, d.T, d.normals())[0] - g) / e
            lu = splu(H.tocsc())
            a, b = lu.solve(-g), lu.solve(-gm)
            sgn = np.sign(N[v] @ (c.X[v] * [1, 1, -1, -1]))   # N = +- d/dr at the corner
            step = ((h - h0) * sgn - a[v]) / b[v]
            u = a + step * b
            f = min(1, 0.3 * c.neck() / np.abs(u).max(), 0.2 / abs(step))
            X = c.X + f * u[:, None] * N
            c.X = X / np.linalg.norm(X, axis=1, keepdims=True)
            c = c.moved_to(c.k + f * step, c.m + f * step)
        c.hist = hist
        c.area = 4 * c.k * c.m * fem(c.X, c.T)[2].sum()
        return c

    def moved_to(self, k, m):
        """Same surface with the angles rescaled to the cell of (k, m): a starting guess."""
        c = object.__new__(Cell)
        X = self.X
        r = np.arctan2(np.hypot(X[:, 0], X[:, 1]), np.hypot(X[:, 2], X[:, 3]))
        th, ph = np.arctan2(X[:, 1], X[:, 0]), np.arctan2(X[:, 3], X[:, 2])
        c.k, c.m, c.na = k, m, self.na
        c.X = embed(th * self.k / k, ph * self.m / m, r)
        c.connect(self.shape[0] // 2)
        return c

    def newton(self, tol=1e-10, itmax=40):
        """Zero of the normal area gradient, using the exact Hessian of the discrete area."""
        self.hist = []
        for _ in range(itmax):
            N = self.normals()
            g, H = area_derivatives(self.X, self.T, N)
            _, _, A = fem(self.X, self.T)
            self.lump = np.bincount(self.T.ravel(), np.repeat(A / 3, 3), len(self.X))
            self.hist.append(np.abs(g / self.lump).max())
            if self.hist[-1] < tol or (len(self.hist) > 4 and self.hist[-1] < 1e-7 and
                                         self.hist[-1] > 0.5 * self.hist[-2]):
                break
            u = spsolve(H.tocsc(), -g)
            u *= min(1, 0.3 * self.waist().min() / np.abs(u).max())
            X = self.X + u[:, None] * N
            self.X = X / np.linalg.norm(X, axis=1, keepdims=True)
        self.area = 4 * self.k * self.m * A.sum()
        return self


def area_derivatives(X, T, N):
    """Gradient and Hessian of the total area under X_i -> (X_i + u_i N_i)/|X_i + u_i N_i|."""
    x, nn = X[T], N[T]
    e = [x[:, 1] - x[:, 0], x[:, 2] - x[:, 0]]
    Z = np.zeros_like(x[:, 0])
    d = [[-nn[:, 0], nn[:, 1], Z], [-nn[:, 0], Z, nn[:, 2]]]          # first derivatives of e
    dd = [[x[:, 0], -x[:, 1], Z], [x[:, 0], Z, -x[:, 2]]]             # second (diagonal) ones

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


def bloch(c, p, q, nev=6):
    """Lowest Laplace eigenvalues on functions with f(theta + 2 pi/k) = e^{2 pi i p/k} f, etc."""
    n = len(c.X)
    K, M, _ = fem(c.X, c.T)
    v = np.arange(n)
    rows, cols, vals = [], [], []
    for copy, (st, sp) in enumerate(((1, 1), (-1, 1), (1, -1), (-1, -1))):
        ph = np.ones(n, complex)
        a, b = np.full(n, st), np.full(n, sp)
        if st < 0:
            ph[c.on[1]] *= np.exp(-2j * np.pi * p / c.k)
            a[c.on[0] | c.on[1]] = 1
        if sp < 0:
            ph[c.on[3]] *= np.exp(-2j * np.pi * q / c.m)
            b[c.on[2] | c.on[3]] = 1
        rows.append(copy * n + v)
        cols.append(((a < 0) + 2 * (b < 0)) * n + v)
        vals.append(ph)
    used, cols = np.unique(np.concatenate(cols), return_inverse=True)
    P = coo_matrix((np.concatenate(vals), (np.concatenate(rows), cols)),
                   (4 * n, len(used))).tocsr()
    if np.abs(P.data.imag).max() < 1e-12:
        P = P.real
    KK = (P.conj().T @ kron(identity(4), K) @ P).tocsc()
    MM = (P.conj().T @ kron(identity(4), M) @ P).tocsc()
    return np.sort(eigsh(KK, k=nev, M=MM, sigma=-0.3, which="LM")[0].real)


def spectrum(c, nev=6):
    """Sorted eigenvalues of the closed surface, as (value, p, q)."""
    out = []
    for p in range(int(c.k)):
        for q in range(int(c.m)):
            pp, qq = min(p, c.k - p), min(q, c.m - q)
            if (c.k == c.m and pp < qq):
                pp, qq = qq, pp
            out.append((pp, qq))
    cache = {pq: bloch(c, *pq, nev) for pq in set(out)}
    return sorted((lam, int(pq[0]), int(pq[1])) for pq in out for lam in cache[pq])


def follow(c, k, m, step=0.25):
    """Continue a surface in a straight line to the lattice (k, m); None if the family folds."""
    k0, m0 = c.k, c.m
    t, dt = 0.0, step / max(abs(k - k0), abs(m - m0), step)
    while t < 1:
        u = min(1.0, t + dt)
        d = c.moved_to(k0 + u * (k - k0), m0 + u * (m - m0))
        if not 0.8 < d.aspect() < 1.25:
            d.remesh()
        d.relax(40).newton()
        if d.hist[-1] < 1e-8 and d.min_angle() > 1:
            c, t = d, u
        elif dt < 0.01:
            return None, (round(c.k, 2), round(c.m, 2))
        else:
            dt /= 2
    c.k, c.m = k, m
    return c, None


def mode(c):
    """Lowest non-constant fully symmetric eigenfunction (the sheet-exchange mode) on the cell."""
    K, M, _ = fem(c.X, c.T)
    v, u = eigsh(K.tocsc(), k=2, M=M.tocsc(), sigma=-0.3, which="LM")
    f = u[:, np.argmax(v)]
    return f * np.sign(f[-1])


def closest_approach(c):
    """min over vertex pairs that are far apart on the grid of (distance / local mesh size):
    well above 1 means that the triangulated surface does not come near to touching itself."""
    tree = cKDTree(c.X)
    i, j = np.divmod(np.arange(len(c.X)), c.shape[1])
    edge = np.sqrt(4 / 3 ** 0.5 * fem(c.X, c.T)[2])
    size = np.bincount(c.T.ravel(), np.repeat(edge, 3)) / np.bincount(c.T.ravel())
    d, nb = tree.query(c.X, k=60)
    far = np.maximum(np.abs(i[:, None] - i[nb]), np.abs(j[:, None] - j[nb])) > 6
    inside = all((c.X @ n >= -1e-9).all() for n in np.array([[0, 1, 0, 0], [0, 0, 0, 1]])) and all(
        (c.X @ c.planes[t] * s >= -1e-9).all() for t, s in ((1, 1), (3, 1)))
    ratio = np.where(far, d / size[:, None], np.inf).min()
    return float(min(ratio, 1e3)), bool(inside)


# ------------------------------------------------------------------------------------ experiments
def raise_height(c, heights, fresh=False):
    """Follow the k = m family by the height at the far corner, through the fold."""
    out = []
    for h in heights:
        if fresh or not 0.8 < c.aspect() < 1.25:
            c = c.moved_to(c.k, c.m).remesh()
        d = c.relax(60 if fresh else 40).newton_at_height(h)
        if not d.hist[-1] < 1e-8:
            break
        c = d
        out.append(c)
    return out


def describe(c):
    K, M, A = fem(c.X, c.T)
    H = area_derivatives(c.X, c.T, c.normals())[1]
    jac = eigsh(H.tocsc(), k=4, M=diags(c.lump_area(A)).tocsc(), sigma=0.0, which="LM")[0]
    return dict(k=c.k, m=c.m, neck=c.neck(), height=c.height(), area=c.area / (4 * np.pi ** 2),
                exchange=bloch(c, 0, 0, 2)[1], jacobi=np.sort(jac), min_angle=c.min_angle())


def surface(arg):
    """One closed surface at two resolutions, with Richardson extrapolated eigenvalues."""
    k, m, fat = arg
    c = Cell(5.5, 5.5, 20).newton()
    if fat:
        c, _ = follow(c, 4.4, 4.4)
        c = raise_height(c, np.arange(0.31, 0.61, 0.055))[-1]
    c, stop = follow(c, k, m)
    if c is None:
        return dict(k=k, m=m, fat=fat, stop=stop)
    runs = []
    for na in (20, 32):
        d = c.moved_to(k, m).remesh(na).relax(60).newton()
        sp = spectrum(d, 5)
        runs.append(dict(na=na, lam=[x[0] for x in sp[:14]], sector=[x[1:] for x in sp[:14]],
                         residual=d.hist[-1], **describe(d)))
    ex = richardson(*(np.array(r["lam"]) for r in runs), 20, 32)
    e = [r["exchange"] for r in runs]
    out = dict(k=k, m=m, fat=fat, genus=k * m + 1, lam=ex, runs=runs, closest=closest_approach(d),
               exchange=(e[1] * 32 ** 2 - e[0] * 20 ** 2) / (32 ** 2 - 20 ** 2),
               neck=(runs[1]["neck"] * 32 ** 2 - runs[0]["neck"] * 20 ** 2) / (32 ** 2 - 20 ** 2))
    if (k, m) == (4, 4):
        c = c.moved_to(4, 4).remesh(24).relax(60).newton()
        out["mesh"] = dict(X=np.round(c.X, 5), T=c.T, mode=np.round(mode(c), 5))
    return out


HEIGHTS, FOLD = np.arange(0.17, 0.62, 0.03), np.array([0.42, 0.45, 0.48])


def family(na):
    """(m, neck radius, exchange eigenvalue) along the family at fixed heights."""
    c, _ = follow(Cell(5.5, 5.5, 20).newton(), 5.1, 5.1)
    r = raise_height(c.remesh(na).relax().newton(), HEIGHTS, True)
    return np.array([(x.m, x.neck(), bloch(x, 0, 0, 2)[1]) for x in r])


def fold(na):
    c, _ = follow(Cell(5.5, 5.5, 20).newton(), 4.05, 4.05)
    r = raise_height(c.remesh(na).relax().newton(), FOLD, True)
    return np.array([x.m for x in r])


def richardson(lo, hi, nlo, nhi):
    n = min(len(lo), len(hi))
    return (hi[:n] * nhi ** 2 - lo[:n] * nlo ** 2) / (nhi ** 2 - nlo ** 2)


def job(arg):
    return {"family": family, "fold": fold}[arg[0]](arg[1]) if isinstance(arg[0], str) else surface(
        arg)


def compute():
    from multiprocessing import Pool
    jobs = [("family", 32), ("fold", 56), (4, 4, 1), ("fold", 40), ("family", 20), (4, 7, 0),
            (4, 6, 0), (4, 5, 0), (4, 4, 0), (5, 5, 0), (5, 6, 0), (6, 6, 0), (3, 3, 0)]
    with Pool(3) as pool:
        res = dict(zip(jobs, pool.map(job, jobs, chunksize=1)))
    m = richardson(res["fold", 40], res["fold", 56], 40, 56)
    q = np.polyfit(FOLD, m, 2)
    closed = [r for j, r in res.items() if not isinstance(j[0], str)]
    out = dict(fold=np.polyval(q, -q[1] / 2 / q[0]),
               fold_raw=[np.polyval(q, -q[1] / 2 / q[0]) for q in
                         (np.polyfit(FOLD, res["fold", na], 2) for na in (40, 56))],
               family=richardson(res["family", 20], res["family", 32], 20, 32),
               surfaces=[r for r in closed if "lam" in r],
               failures=[r for r in closed if "stop" in r])
    print("fold at m =", out["fold"], out["fold_raw"], "failures:", out["failures"])
    for r in out["surfaces"]:
        print(f"{r['k']}x{r['m']}{' fat' if r['fat'] else ''}: genus {r['genus']}, area/4pi^2 = "
              f"{r['runs'][1]['area']:.4f}, lambda = {np.round(r['lam'][:7], 4)}, exchange "
              f"{r['exchange']:.3f}, neck {r['neck']:.4f}, min angle "
              f"{r['runs'][1]['min_angle']:.1f}, closest approach {r['closest']}")
    return out


# --------------------------------------------------------------------------------------- figure
def assemble(mesh, quarter_cut=True, periods=None):
    """All mirror images of the cell of a 4 x 4 surface: in S^3, or unrolled as (x, y, height)."""
    X, T, f = np.array(mesh["X"]), np.array(mesh["T"]), np.array(mesh["mode"])
    th, ph = np.arctan2(X[:, 1], X[:, 0]), np.arctan2(X[:, 3], X[:, 2])
    r = np.arctan2(np.hypot(X[:, 0], X[:, 1]), np.hypot(X[:, 2], X[:, 3]))
    V, F, G, q = [], [], [], np.pi / 2
    for a in range(periods or 4):
        for b in range(periods or 4):
            for s in (1, -1):
                for t in (1, -1):
                    if periods is None and 0 < (s * q / 4 + a * q) % (2 * np.pi) < q:
                        continue                      # leave one quarter open
                    F.append(T + len(V) * len(X))
                    G.append(f)
                    tt, pp = s * th + a * q, t * ph + b * q
                    V.append(embed(tt, pp, r) if periods is None else
                             np.stack([tt / 2 ** 0.5, pp / 2 ** 0.5, r - np.pi / 4], 1))
    return np.vstack(V), np.vstack(F), np.concatenate(G)


def draw(out):
    fig = figure("4 · Doublings of the Clifford torus, built numerically",
                 "Two sheets around the Clifford torus joined by k × m necks. The family turns "
                 f"back near m = {out['fold']:.2f} necks per side, so 4 × 4 has two different "
                 "surfaces of genus 17.\nOn every surface found, λ₁ = 2 with multiplicity 4, and "
                 "the sheet-exchange mode stays above 4.", (16, 10.6))
    by = {(r["k"], r["m"], r["fat"]): r for r in out["surfaces"]}
    for col, fat in enumerate((0, 1)):
        r = by[4, 4, fat]
        x0 = 0.01 + 0.275 * col
        ax = fig.add_axes([x0, 0.385, 0.27, 0.42])
        V, T, f = assemble(r["mesh"])
        a = np.abs(f).max()
        render_mesh(ax, stereo(V), T, f, DIV, -a, a, (45, 32), ambient=0.5)
        ax.set(xlim=(-3.8, 3.8), ylim=(-3.6, 4.2))
        fig.text(x0 + 0.03, 0.822, ("Fat" if fat else "Thin") + " necks: 4 × 4, genus 17",
                 fontsize=12, fontweight="bold", color=INK)
        ax = fig.add_axes([x0, 0.10, 0.27, 0.27])
        V, T, f = assemble(r["mesh"], periods=2)
        render_mesh(ax, V, T, f, DIV, -a, a, (-60, 26), ambient=0.5)
        ax.text(0.5, -0.02, f"neck radius {r['neck']:.2f}, area {r['runs'][1]['area']:.3f} × 4π²",
                transform=ax.transAxes, ha="center", va="top", color=INK2, fontsize=10)
    fig.text(0.285, 0.035, "Top: stereographic view with a quarter removed. Bottom: a patch "
             "unrolled along the Clifford torus.\nColour: the lowest sheet-exchange eigenfunction.",
             ha="center", color=INK2, fontsize=10)

    ax = fig.add_axes([0.63, 0.51, 0.35, 0.31])
    m, w = np.array(out["family"])[:, :2].T
    ld = np.linspace(3.6, 6, 60)
    ax.plot(ld, [neck_radius(x, x) for x in ld], color=INK2, lw=1.3, ls=(0, (6, 4)),
            label="linearised doubling")
    fine = np.linspace(0, len(m) - 1, 200)
    ax.plot(*CubicSpline(np.arange(len(m)), np.c_[m, w])(fine).T, color=BLUE,
            label="computed family (m real)")
    for r in out["surfaces"]:
        if r["k"] == r["m"]:
            ax.plot(r["m"], r["neck"], "o", ms=9, color=ORANGE, mec="white", mew=1.3, zorder=4)
    ax.plot([], [], "o", ms=8, color=ORANGE, label="closed surfaces in S³")
    ax.annotate(f"fold at m ≈ {out['fold']:.2f}", (out["fold"], 0.252), xytext=(4.45, 0.235),
                color=INK, fontsize=10, arrowprops=dict(arrowstyle="-", color=INK2, lw=0.9))
    ax.set(xlim=(3.6, 6.1), ylim=(0, 0.34), xlabel="necks per side, m (k = m)",
           ylabel="neck radius", title="None with 3 × 3 necks in this family, two with 4 × 4")
    ax.legend(loc="upper right", fontsize=9.5)

    ax = fig.add_axes([0.63, 0.09, 0.35, 0.31])
    rows = sorted(out["surfaces"], key=lambda r: (r["genus"], r["fat"]))
    for i, r in enumerate(rows):
        lam = np.array(r["lam"][1:12])
        ax.plot([i] * 4, lam[:4], "o", ms=9, color=AQUA, mec="white", mew=1.2, zorder=4)
        ax.annotate("×4", (i, 2), xytext=(7, 5), textcoords="offset points", fontsize=9, color=INK2)
        ax.plot([i] * len(lam[4:]), lam[4:], "_", ms=16, mew=2, color="#9dc8f7", zorder=2)
        ax.plot(i, r["exchange"], "o", ms=8, color=ORANGE, mec="white", mew=1.2, zorder=3)
    for c, mk, lab in ((AQUA, "o", "λ₁ = 2 (coordinate functions)"),
                       (ORANGE, "o", "sheet-exchange mode"), ("#9dc8f7", "_", "other eigenvalues")):
        ax.plot([], [], mk, ms=9, mew=2 if mk == "_" else 0, color=c, label=lab)
    ref_line(ax, 2, "n = 2", side="left", dy=-3)
    ax.set_xticks(range(len(rows)), [f"{r['k']}×{r['m']}" + ("\nfat" if r["fat"] else "")
                                     for r in rows])
    ax.set(ylim=(1.4, 8.4), ylabel="Laplace eigenvalues",
           title="Lowest eigenvalues, by neck pattern")
    ax.grid(axis="x", visible=False)
    ax.legend(loc="upper right", fontsize=9.5)
    save(fig, "m04_clifford_doublings")


if __name__ == "__main__":
    run("m04_clifford_doublings", compute, draw)
