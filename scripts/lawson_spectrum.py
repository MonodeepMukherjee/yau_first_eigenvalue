"""Lawson minimal surfaces xi_{m,k} in S^3: Plateau solve, Schwarz reflection, symmetric spectra.

Construction (Lawson 1970).  C1 = S^3 n (x1,x2)-plane, C2 = S^3 n (x3,x4)-plane.  With
a = pi/(2(k+1)), b = pi/(2(m+1)) set P1,P2 = (cos a, -/+ sin a, 0, 0), Q1,Q2 = (0, 0, cos b, -/+ sin b).
The geodesic quadrilateral P1 Q1 P2 Q2 has four sides of length pi/2, angle pi/(m+1) at P_i and
pi/(k+1) at Q_j.  Its Plateau disk, rotated by pi about its edges (Schwarz reflection), generates
xi_{m,k}: 2(m+1)(k+1) congruent quadrilaterals, genus m*k.  xi_{m,k} = xi_{k,m} up to isometry.

Discretisation.  The quadrilateral is the image of the unit square (s,t) (it is conformally a
square: two mirror symmetries swap its pairs of opposite sides).  The square carries a cross-split
n x n grid.  Stage 1 minimises the Dirichlet energy (Douglas-Rado, boundary vertices slide along
their geodesic edges), stage 2 polishes to a critical point of the discrete area with vertices
on S^3 (discrete minimal surface).  Spectra use P1 finite elements on the chordal triangulation;
the Jacobi operator uses |A|^2 = 2(1 - K) (Gauss equation, H = 0) with angle-defect K.
"""
import time
import warnings

import numpy as np
from scipy.interpolate import RegularGridInterpolator
from scipy.optimize import NoConvergence, minimize, newton_krylov
from scipy.sparse import coo_matrix, csr_matrix, diags
from scipy.sparse.csgraph import connected_components
from scipy.sparse.linalg import eigsh, splu
from scipy.spatial import cKDTree

GEN_NAMES = ("R", "S1", "S2", "J")  # R: pi-rotation about edge P1Q1; S1,S2 mirrors; J: m=k swap


# ------------------------------------------------------------------ geometry of the quadrilateral
def frame(m, k):
    a, b = np.pi / (2 * (k + 1)), np.pi / (2 * (m + 1))
    P1 = np.array([np.cos(a), -np.sin(a), 0.0, 0.0])
    P2 = np.array([np.cos(a), np.sin(a), 0.0, 0.0])
    Q1 = np.array([0.0, 0.0, np.cos(b), -np.sin(b)])
    Q2 = np.array([0.0, 0.0, np.cos(b), np.sin(b)])
    return P1, P2, Q1, Q2


def generators(m, k):
    """Generators of the symmetry group: list of (name, 4x4 matrix, uv-map or None)."""
    P1, _, Q1, _ = frame(m, k)
    R = 2 * (np.outer(P1, P1) + np.outer(Q1, Q1)) - np.eye(4)
    gens = [("R", R, None),
            ("S1", np.diag([1.0, -1, 1, 1]), lambda u: np.c_[1 - u[:, 1], 1 - u[:, 0]]),
            ("S2", np.diag([1.0, 1, 1, -1]), lambda u: np.c_[u[:, 1], u[:, 0]])]
    if m == k:
        J = np.zeros((4, 4))
        J[0, 2] = J[1, 3] = J[2, 0] = J[3, 1] = 1.0
        gens.append(("J", J, lambda u: np.c_[1 - u[:, 0], u[:, 1]]))
    return gens


def quad_mesh(n):
    """Cross-split n x n grid of the unit square: (n+1)^2 nodes then n^2 cell centres."""
    i, j = np.meshgrid(np.arange(n + 1), np.arange(n + 1), indexing="ij")
    ci, cj = (a.ravel() for a in np.meshgrid(np.arange(n), np.arange(n), indexing="ij"))
    UV = np.vstack([np.c_[i.ravel(), j.ravel()] / n, (np.c_[ci, cj] + 0.5) / n])

    def nd(a, b):
        return a * (n + 1) + b
    a, b, c, d = nd(ci, cj), nd(ci + 1, cj), nd(ci + 1, cj + 1), nd(ci, cj + 1)
    e = (n + 1) ** 2 + ci * n + cj
    T = np.vstack([np.c_[a, b, e], np.c_[b, c, e], np.c_[c, d, e], np.c_[d, a, e]])
    return UV, T


def uv_perm(UV, n, f):
    """Vertex permutation induced by a symmetry f of the square."""
    w = 2 * n + 1
    key = np.rint(UV * 2 * n).astype(np.int64)
    lut = -np.ones(w * w, np.int64)
    lut[key[:, 0] * w + key[:, 1]] = np.arange(len(UV))
    k2 = np.rint(f(UV) * 2 * n).astype(np.int64)
    p = lut[k2[:, 0] * w + k2[:, 1]]
    assert (p >= 0).all()
    return p


def _geo(A, B, u):
    return np.cos(u * np.pi / 2)[:, None] * A + np.sin(u * np.pi / 2)[:, None] * B


def coons(m, k, UV):
    P1, P2, Q1, Q2 = frame(m, k)
    s, t = UV[:, 0], UV[:, 1]
    X = ((1 - t)[:, None] * _geo(P1, Q1, s) + t[:, None] * _geo(Q2, P2, s)
         + (1 - s)[:, None] * _geo(P1, Q2, t) + s[:, None] * _geo(Q1, P2, t)
         - np.outer((1 - s) * (1 - t), P1) - np.outer(s * (1 - t), Q1)
         - np.outer(s * t, P2) - np.outer((1 - s) * t, Q2))
    return X / np.linalg.norm(X, axis=1, keepdims=True)


# ------------------------------------------------------------------ discrete energies
def scatter_matrix(T, nv):
    nf = len(T)
    return csr_matrix((np.ones(3 * nf), (T.T.ravel(), np.arange(3 * nf))), shape=(nv, 3 * nf))


def area_grad(X, T, S):
    a = X[T[:, 0]]
    e1, e2 = X[T[:, 1]] - a, X[T[:, 2]] - a
    g11, g22, g12 = (e1 * e1).sum(1), (e2 * e2).sum(1), (e1 * e2).sum(1)
    A = 0.5 * np.sqrt(np.maximum(g11 * g22 - g12 ** 2, 1e-300))
    d1 = (g22[:, None] * e1 - g12[:, None] * e2) / (4 * A[:, None])
    d2 = (g11[:, None] * e2 - g12[:, None] * e1) / (4 * A[:, None])
    return A.sum(), S @ np.vstack([-(d1 + d2), d1, d2])


def rhombus(UV, m, k):
    """Flat parameter domain: a rhombus whose angles have the ratio of the quad's corner angles
    (theta_Q : theta_P = (m+1) : (k+1)).  Like the quad it has conformal modulus 1, so the
    conformal (Douglas) solution exists, and the corner singularities z^alpha get the same
    exponent alpha = pi(1/(m+1) + 1/(k+1)) / pi at all four corners."""
    lam = np.tan(np.pi * (m + 1) / (m + k + 2) / 2)
    u, v = UV[:, 0] + UV[:, 1] - 1, UV[:, 0] - UV[:, 1]
    return np.c_[lam * u, v]


def dirichlet_laplacian(UV, T, m, k):
    """Cotan Laplacian of the flat rhombus mesh (Dirichlet energy of the parametrisation)."""
    Z = rhombus(UV, m, k)
    return fem(np.c_[Z, np.zeros((len(Z), 2))], T)["K"]


# ------------------------------------------------------------------ Plateau solver
class Plateau:
    """Discrete Plateau problem for Lawson's quadrilateral on the cross-split n-grid."""

    def __init__(self, m, k, n):
        assert n % 2 == 0
        self.m, self.k, self.n = m, k, n
        self.UV, self.T = quad_mesh(n)
        P1, P2, Q1, Q2 = frame(m, k)
        s, t = self.UV[:, 0], self.UV[:, 1]
        tol = 1e-12
        on = {"b": t < tol, "r": s > 1 - tol, "t": t > 1 - tol, "l": s < tol}
        corner = (on["b"] | on["t"]) & (on["l"] | on["r"])
        edges = [("b", P1, Q1, s), ("r", Q1, P2, t), ("t", Q2, P2, s), ("l", P1, Q2, t)]
        bidx, BA, BB, th0 = [], [], [], []
        for key, A, B, u in edges:
            ids = np.where(on[key] & ~corner)[0]
            bidx.append(ids)
            BA.append(np.tile(A, (len(ids), 1)))
            BB.append(np.tile(B, (len(ids), 1)))
            th0.append(u[ids] * np.pi / 2)
        self.bidx = np.concatenate(bidx)
        self.BA, self.BB = np.vstack(BA), np.vstack(BB)
        self.th0 = np.concatenate(th0)
        self.iidx = np.where(~(on["b"] | on["r"] | on["t"] | on["l"]))[0]
        self.corner = np.where(corner)[0]
        self.S = scatter_matrix(self.T, len(self.UV))
        self.L = dirichlet_laplacian(self.UV, self.T, m, k)
        self.X = coons(m, k, self.UV)
        self.stab = self._stabiliser()
        self.frozen, self.th_fixed = False, None

    def _stabiliser(self):
        gens = [(M, uv_perm(self.UV, self.n, f)) for _, M, f in generators(self.m, self.k) if f]
        els = [(np.eye(4), np.arange(len(self.UV)))]
        grown = True
        while grown:
            grown = False
            for M, p in gens:
                for E, q in list(els):
                    G2, r = M @ E, p[q]
                    if not any(np.allclose(G2, F) for F, _ in els):
                        els.append((G2, r))
                        grown = True
        return els

    def symmetrise(self, X):
        Y = sum(X[p] @ M for M, p in self.stab) / len(self.stab)  # X[v] ~ M^T X[p(v)]
        return Y / np.linalg.norm(Y, axis=1, keepdims=True)

    def pack(self, X):
        A, B = self.BA, self.BB
        xb = X[self.bidx]
        th = np.arctan2((xb * B).sum(1), (xb * A).sum(1))
        return np.r_[X[self.iidx].ravel(), th]

    def unpack(self, z):
        ni = len(self.iidx)
        Y = z[:4 * ni].reshape(ni, 4)
        r = np.linalg.norm(Y, axis=1)
        th = z[4 * ni:] if len(z) > 4 * ni else self.th_fixed
        X = self.X.copy()
        X[self.iidx] = Y / r[:, None]
        X[self.bidx] = np.cos(th)[:, None] * self.BA + np.sin(th)[:, None] * self.BB
        return X, r, th

    def _chain(self, gX, X, r, th):
        xi = X[self.iidx]
        gi = gX[self.iidx]
        gY = (gi - (gi * xi).sum(1)[:, None] * xi) / r[:, None]
        tang = -np.sin(th)[:, None] * self.BA + np.cos(th)[:, None] * self.BB
        if self.frozen:
            return gY.ravel()
        return np.r_[gY.ravel(), (gX[self.bidx] * tang).sum(1)]

    def f_dirichlet(self, z):
        X, r, th = self.unpack(z)
        LX = self.L @ X
        return (X * LX).sum(), self._chain(2 * LX, X, r, th)

    def f_area(self, z):
        X, r, th = self.unpack(z)
        A, g = area_grad(X, self.T, self.S)
        return A, self._chain(g, X, r, th)

    def solve(self, maxiter=40000, polish=True):
        t0 = time.time()
        opts = dict(maxiter=maxiter, maxcor=30, gtol=1e-14, ftol=1e-16, maxls=40)
        res = minimize(self.f_dirichlet, self.pack(self.X), jac=True, method="L-BFGS-B",
                       options=opts)
        self.X = self.symmetrise(self.unpack(res.x)[0])
        it = res.nit
        if polish:  # normal-only area polish, boundary frozen at the conformal distribution
            for rnd in range(2):
                res = self.polish_normal(opts, newton=rnd == 1)
                it += res.nit
            self.X = self.symmetrise(self.X)
        self.info = dict(iters=int(it), plateau_seconds=time.time() - t0)
        return self

    def polish_normal(self, opts, newton=False):
        ii = self.iidx
        X0, nu = self.X.copy(), vertex_normals(self.X, self.T)[ii]

        def f(phi):
            Y = X0[ii] + phi[:, None] * nu
            r = np.linalg.norm(Y, axis=1)
            X = X0.copy()
            X[ii] = Y / r[:, None]
            A, g = area_grad(X, self.T, self.S)
            gi, xi = g[ii], X[ii]
            return A, ((gi * nu).sum(1) - (gi * xi).sum(1) * (xi * nu).sum(1)) / r

        res = minimize(f, np.zeros(len(ii)), jac=True, method="L-BFGS-B", options=opts)
        phi = res.x
        if newton:  # Newton-Krylov on the normalised residual H_i = dA/dphi_i / (2 A_i)
            Al = np.bincount(self.T.ravel(), np.repeat(fem_area(X0, self.T) / 3, 3))[ii]
            try:
                with warnings.catch_warnings():
                    warnings.simplefilter("ignore", RuntimeWarning)
                    phi = newton_krylov(lambda p: f(p)[1] / (2 * Al), phi, f_tol=1e-11,
                                        method="lgmres", maxiter=60)
            except NoConvergence as exc:
                phi = exc.args[0]
            except ValueError:  # residual already at round-off: FD Jacobian degenerates
                pass
        Y = X0[ii] + phi[:, None] * nu
        self.X = X0
        self.X[ii] = Y / np.linalg.norm(Y, axis=1, keepdims=True)
        return res

    def prolong_from(self, other):
        """Initial guess by interpolating a coarser solution (same m, k)."""
        n0 = other.n
        g = np.linspace(0, 1, n0 + 1)
        Xn = other.X[: (n0 + 1) ** 2].reshape(n0 + 1, n0 + 1, 4)
        X = RegularGridInterpolator((g, g), Xn, method="cubic" if n0 >= 4 else "linear")(self.UV)
        X /= np.linalg.norm(X, axis=1, keepdims=True)
        X[self.corner] = self.X[self.corner]
        self.X = X
        return self


def solve_quad(m, k, n, polish=True):
    """Coarse-to-fine Plateau solve."""
    levels = [n]
    while levels[-1] > 16 and (levels[-1] // 2) % 2 == 0:
        levels.append(levels[-1] // 2)
    q = None
    t0 = time.time()
    for nn in reversed(levels):
        q2 = Plateau(m, k, nn)
        if q is not None:
            q2.prolong_from(q)
        q2.prev = q
        q = q2.solve(polish=polish)
    q.info["plateau_seconds"] = time.time() - t0
    return q


# ------------------------------------------------------------------ group and full surface
def closure(gens, cap=50000, tol=1e-7):
    """BFS closure of a matrix group, layer by layer; records the BFS tree and the generator
    parities of relations (to decide which sign characters descend to the finite group)."""
    ng = len(gens)
    els, parent, gen = [np.eye(4)], [-1], [-1]
    par = [np.zeros(ng, np.uint8)]
    rel = set()
    front = [0]
    while front:
        cand = [(S @ els[i], i, s) for i in front for s, S in enumerate(gens)]
        C = np.array([c[0].ravel() for c in cand])
        d, j = cKDTree(np.array([e.ravel() for e in els])).query(C)
        newmap = {}
        ctree = cKDTree(C)
        front = []
        for ci, (g, i, s) in enumerate(cand):
            p = par[i].copy()
            p[s] ^= 1
            if d[ci] < tol:
                tgt = j[ci]
            else:
                rep = min(ctree.query_ball_point(C[ci], tol))
                if rep not in newmap:
                    newmap[rep] = len(els)
                    els.append(g)
                    parent.append(i)
                    gen.append(s)
                    par.append(p)
                    front.append(newmap[rep])
                tgt = newmap[rep]
            r = p ^ par[tgt]
            if r.any():
                rel.add(tuple(int(x) for x in r))
        if len(els) > cap:
            raise RuntimeError("group too large")
    return np.array(els), np.array(parent), np.array(gen), np.array(par), rel


def descended_characters(rel, ng):
    """Sign vectors eps in {0,1}^ng (1 = odd) that define characters of the finite group."""
    out = []
    for b in range(2 ** ng):
        e = np.array([(b >> i) & 1 for i in range(ng)])
        if all((e @ np.array(r)) % 2 == 0 for r in rel):
            out.append(e)
    return out


def assemble(q):
    """Full closed surface from the Plateau quadrilateral by the symmetry group."""
    gens = generators(q.m, q.k)
    G, parent, gen, par, rel = closure([g[1] for g in gens])
    centre = np.argmin(np.abs(q.UV - 0.5).sum(1))
    imgs = G @ q.X[centre]
    _, first = np.unique(np.round(imgs, 7) + 0.0, axis=0, return_index=True)
    reps = np.sort(first)
    nq = len(q.X)
    Xall = np.vstack([q.X @ G[r].T for r in reps])
    orient = par[reps].sum(1) % 2  # every generator reverses the orientation of the surface
    Tall = np.vstack([(q.T[:, ::-1] if o else q.T) + i * nq for i, o in enumerate(orient)])
    pairs = cKDTree(Xall).query_pairs(1e-8, output_type="ndarray")
    A = coo_matrix((np.ones(len(pairs)), (pairs[:, 0], pairs[:, 1])), shape=(len(Xall),) * 2)
    _, lab = connected_components(A, directed=False)
    _, uniq = np.unique(lab, return_index=True)
    X = Xall[uniq]
    T = lab[Tall]
    X /= np.linalg.norm(X, axis=1, keepdims=True)
    surf = dict(X=X, T=T, base_idx=lab[:nq], G=G, parent=parent, gen=gen, par=par, rel=rel,
                gen_names=[g[0] for g in gens], n_quads=len(reps))
    surf.update(topology(T, len(X)))
    tree = cKDTree(X)
    perms = []
    for _, M, _ in gens:
        dist, p = tree.query(X @ M.T)
        assert dist.max() < 1e-6, "mesh not invariant"
        perms.append(p)
    surf["gen_perms"] = perms
    return surf


def topology(T, nv):
    e = np.sort(np.vstack([T[:, [0, 1]], T[:, [1, 2]], T[:, [2, 0]]]), axis=1)
    ue, cnt = np.unique(e, axis=0, return_counts=True)
    d = np.vstack([T[:, [0, 1]], T[:, [1, 2]], T[:, [2, 0]]])
    oriented = len(np.unique(d, axis=0)) == len(d)
    chi = nv - len(ue) + len(T)
    return dict(V=nv, E=len(ue), F=len(T), chi=int(chi), genus=(2 - chi) / 2,
                manifold=bool((cnt == 2).all()), oriented=bool(oriented))


# ------------------------------------------------------------------ finite elements
def fem(X, T):
    nv = len(X)
    i0, i1, i2 = T.T
    e0, e1, e2 = X[i2] - X[i1], X[i0] - X[i2], X[i1] - X[i0]
    d0, d1, d2 = -(e1 * e2).sum(1), -(e2 * e0).sum(1), -(e0 * e1).sum(1)
    l1, l2 = (e1 * e1).sum(1), (e2 * e2).sum(1)
    A = 0.5 * np.sqrt(np.maximum(l1 * l2 - d0 ** 2, 1e-300))
    w0, w1, w2 = d0 / (4 * A), d1 / (4 * A), d2 / (4 * A)
    W = coo_matrix((np.r_[w0, w1, w2], (np.r_[i1, i2, i0], np.r_[i2, i0, i1])), (nv, nv)).tocsr()
    W = W + W.T
    K = (diags(np.asarray(W.sum(1)).ravel()) - W).tocsr()
    r = np.r_[i0, i1, i2, i1, i2, i0, i2, i0, i1]
    c = np.r_[i0, i1, i2, i2, i0, i1, i1, i2, i0]
    v = np.r_[np.tile(A / 6, 3), np.tile(A / 12, 6)]
    M = coo_matrix((v, (r, c)), (nv, nv)).tocsr()
    M = (M + M.T) / 2
    ang = np.arctan2(2 * A[:, None], np.c_[d0, d1, d2])
    defect = 2 * np.pi - np.bincount(T.ravel(), ang.ravel(), nv)
    Alump = np.bincount(T.ravel(), np.repeat(A / 3, 3), nv)
    return dict(K=K, M=M, A=A, Alump=Alump, Kgauss=defect / Alump, area=A.sum(),
                min_angle=float(np.degrees(ang.min())), defect=defect)


def lowest(K, M, nev, sigma=-1e-2):
    vals, vecs = eigsh(K, k=nev, M=M, sigma=sigma, which="LM")
    o = np.argsort(vals)
    return vals[o], vecs[:, o]


def n_negative(A):
    """Inertia (number of negative eigenvalues) by symmetric sparse LDL^T, no pivoting."""
    lu = splu(A.tocsc(), permc_spec="MMD_AT_PLUS_A", diag_pivot_thresh=0.0,
              options=dict(SymmetricMode=True))
    assert (lu.perm_r == lu.perm_c).all(), "pivoting broke symmetry"
    return int((lu.U.diagonal() < 0).sum())


def killing_functions(X, T):
    """Normal parts <B x, nu> of the six Killing fields of S^3 (exact Jacobi fields)."""
    nu = vertex_normals(X, T)
    out = []
    for a in range(4):
        for b in range(a + 1, 4):
            B = np.zeros((4, 4))
            B[a, b], B[b, a] = 1.0, -1.0
            out.append(((X @ B.T) * nu).sum(1))
    return np.array(out).T


def jacobi(F, X, T, nz=16):
    """Morse index and nullity of L = -Delta - |A|^2 - 2 with |A|^2 = 2(1-K) (angle defect).

    The Killing modes (continuum zero modes) are identified by overlap with the Killing
    functions <Bx, nu>: by symmetry other irreducible types have exactly zero overlap.  The
    index counts negative eigenvalues (inertia of the sparse LDL^T factor) minus negative
    Killing modes; |mu| of the Killing modes measures how well the operator is resolved."""
    q = 2 * (1 - F["Kgauss"]) + 2
    M = F["M"]
    Jm = (F["K"] - diags(q * F["Alump"])).tocsr()
    mu, V = eigsh(Jm, k=nz, M=M, sigma=1e-5, which="LM")
    o = np.argsort(mu)
    mu, V = mu[o], V[:, o]
    Kf = killing_functions(X, T)
    MK = M @ Kf
    w, R = np.linalg.eigh(Kf.T @ MK)
    keep = w > 1e-6 * w.max()
    Wb = R[:, keep] / np.sqrt(w[keep])  # M-orthonormal basis coefficients of the Killing span
    dK = int(keep.sum())
    ov = ((V.T @ MK @ Wb) ** 2).sum(1)
    cl = clusters(mu, 1e-5)
    score = sorted(cl, key=lambda c: -ov[c].mean())
    kill, tot = [], 0
    for c in score:
        if tot + len(c) <= dK:
            kill += c
            tot += len(c)
        if tot == dK:
            break
    kill = np.array(sorted(kill))
    nonk = np.setdiff1d(np.arange(nz), kill)
    nneg = n_negative(Jm)
    extra = int((np.abs(mu[nonk]) < 0.02).sum())
    return dict(index=nneg - int((mu[kill] < 0).sum()), index_raw=nneg, killing_dim=dK,
                nullity=dK + extra, killing_mu=mu[kill].tolist(),
                killing_overlap=ov[kill].tolist(),
                jacobi_resolution=float(np.abs(mu[kill]).max()),
                jacobi_near_zero=mu.tolist(),
                first_nonkilling_mu=float(mu[nonk][np.argmin(np.abs(mu[nonk]))]),
                A2_total=float((F["Alump"] * (q - 2)).sum()))


def cross4(u, v, w):
    """Generalised cross product in R^4 (row-wise), orthogonal to u, v, w."""
    M = np.stack([u, v, w], axis=1)  # (n, 3, 4)
    cols = [[1, 2, 3], [0, 2, 3], [0, 1, 3], [0, 1, 2]]
    return np.stack([(-1) ** i * np.linalg.det(M[:, :, c]) for i, c in enumerate(cols)], axis=1)


def vertex_normals(X, T):
    """Unit normals of the surface inside S^3 (tangent to S^3), area weighted, oriented."""
    a, b, c = X[T[:, 0]], X[T[:, 1]], X[T[:, 2]]
    n = cross4(a + b + c, b - a, c - a)
    N = np.zeros_like(X)
    for j in range(3):
        np.add.at(N, T[:, j], n)
    N -= (N * X).sum(1)[:, None] * X
    return N / np.linalg.norm(N, axis=1, keepdims=True)


def mean_curvature(X, T):
    """Discrete mean curvature |H_i| = |<grad_i Area, nu_i>| / (2 A_i) (normal part)."""
    S = scatter_matrix(T, len(X))
    _, g = area_grad(X, T, S)
    H = np.abs((g * vertex_normals(X, T)).sum(1))
    Al = np.bincount(T.ravel(), np.repeat(fem_area(X, T) / 3, 3), len(X))
    H = H / (2 * Al)
    return float(H.max()), float(np.sqrt((H ** 2 * Al).sum() / Al.sum()))


def fem_area(X, T):
    a = X[T[:, 0]]
    e1, e2 = X[T[:, 1]] - a, X[T[:, 2]] - a
    return 0.5 * np.sqrt(np.maximum((e1 * e1).sum(1) * (e2 * e2).sum(1)
                                    - (e1 * e2).sum(1) ** 2, 0))


# ------------------------------------------------------------------ symmetry analysis
def clusters(vals, rtol=1e-6):
    out, cur = [], [0]
    for i in range(1, len(vals)):
        if abs(vals[i] - vals[cur[-1]]) <= rtol * max(1.0, abs(vals[i])):
            cur.append(i)
        else:
            out.append(cur)
            cur = [i]
    out.append(cur)
    return out


def coord_overlap(X, M, U):
    MC = M @ X
    Gm = X.T @ MC
    c = MC.T @ U
    return np.einsum("ij,ij->j", c, np.linalg.solve(Gm, c))


def characters(surf, M, U, cl):
    """Character of every group element on every eigen-cluster (trace of u -> u o g)."""
    G, parent, gen = surf["G"], surf["parent"], surf["gen"]
    MU = (M @ U).astype(np.float32)
    U32 = U.astype(np.float32)
    last = np.full(len(G), -1)
    for j in range(1, len(G)):
        last[parent[j]] = j
    perms = {0: np.arange(len(U))}
    chi = np.zeros((len(G), U.shape[1]))
    chi[0] = 1.0
    for j in range(1, len(G)):
        p = surf["gen_perms"][gen[j]][perms[parent[j]]]
        chi[j] = np.einsum("vc,vc->c", MU, U32[p], dtype=np.float64)
        if last[j] >= 0:
            perms[j] = p
        if last[parent[j]] == j:
            del perms[parent[j]]
    out = np.array([chi[:, c].sum(1) for c in cl]).T  # |G| x n_clusters
    return out


def nd_spectra(q, chars, gen_names, nev=25):
    """Mixed Neumann/Dirichlet spectra on the fundamental chamber: one per 1-dim character."""
    s, t = q.UV[:, 0], q.UV[:, 1]
    eps = 1e-9
    sides = {"R": np.abs(t) < eps, "S2": np.abs(s - t) < eps, "S1": np.abs(s + t - 1) < eps,
             "J": np.abs(s - 0.5) < eps}
    if "J" in gen_names:
        inside = (t <= s + eps) & (s <= 0.5 + eps)
    else:
        inside = (t <= s + eps) & (s + t <= 1 + eps)
    T = q.T[inside[q.T].all(1)]
    used = np.unique(T)
    remap = -np.ones(len(q.X), int)
    remap[used] = np.arange(len(used))
    F = fem(q.X[used], remap[T])
    out = []
    for e in chars:
        dir_mask = np.zeros(len(used), bool)
        for g, odd in zip(gen_names, e):
            if odd and g in sides:
                dir_mask |= sides[g][used]
        keep = np.where(~dir_mask)[0]
        K = F["K"][keep][:, keep]
        M = F["M"][keep][:, keep]
        kk = min(nev, len(keep) - 2)
        vals = np.sort(eigsh(K, k=kk, M=M, sigma=-1e-2, which="LM",
                             return_eigenvectors=False))
        lab = "".join("D" if o else "N" for o in e)
        out.append(dict(signs=[int(x) for x in e], bc="/".join(
            f"{g}:{'D' if o else 'N'}" for g, o in zip(gen_names, e)), label=lab,
            eigenvalues=vals.tolist(), chamber_vertices=int(len(keep))))
    return out


# ------------------------------------------------------------------ one surface, end to end
def analyse(m, k, n, nev=26, n_red=None, with_chars=True, with_jacobi=True, keep=False):
    t0 = time.time()
    q = solve_quad(m, k, n)
    surf = assemble(q)
    F = fem(surf["X"], surf["T"])
    vals, U = lowest(F["K"], F["M"], nev)
    ov = coord_overlap(surf["X"], F["M"], U)
    ncoord = 3 if m == 0 else 4
    coord = np.argsort(-ov[1:])[:ncoord] + 1
    noncoord = np.setdiff1d(np.arange(1, nev), coord)
    lam_c = vals[coord]
    Hinf, Hrms = mean_curvature(surf["X"], surf["T"])
    order_expected = 8 * (m + 1) * (k + 1) * (2 if m == k else 1)
    rec = dict(m=m, k=k, genus=m * k, n=n, V=surf["V"], F=surf["F"], chi=surf["chi"],
               genus_mesh=surf["genus"], manifold=surf["manifold"], oriented=surf["oriented"],
               group_order=len(surf["G"]), group_order_expected=order_expected,
               n_quads=surf["n_quads"], area=F["area"], willmore=F["area"],
               eigenvalues=vals.tolist(), lambda1=float(vals[1]),
               coord_eigs=np.sort(lam_c).tolist(), coord_overlap=ov.tolist(),
               lambda1_dev=float(np.abs(lam_c - 2).max()),
               min_non_coordinate=float(vals[noncoord].min()),
               H_inf=Hinf, H_rms=Hrms, min_angle_deg=F["min_angle"],
               gauss_bonnet_err=float(abs(F["defect"].sum() - 2 * np.pi * surf["chi"])),
               plateau_iters=q.info["iters"], plateau_seconds=q.info["plateau_seconds"])
    spread = lam_c.max() - lam_c.min()
    rec["mult_lambda1"] = int(((vals[1:] <= lam_c.max() + max(spread, 1e-4))).sum())
    rec["lambda2_next"] = float(vals[noncoord].min())
    rec["gap_above_2"] = float(vals[noncoord].min() - 2)
    if with_jacobi:
        rec.update(jacobi(F, surf["X"], surf["T"]))
    if with_chars:
        cl = clusters(vals)
        chi = characters(surf, F["M"], U, cl)
        gidx = [np.where((surf["parent"] == 0) & (surf["gen"] == s))[0][0]
                for s in range(len(surf["gen_names"]))]
        irr = []
        for c, idx in enumerate(cl):
            irr.append(dict(eig=float(vals[idx].mean()), dim=len(idx),
                            chi_norm=float(np.mean(chi[:, c] ** 2)),
                            gen_chars=[float(round(chi[g, c], 6)) for g in gidx],
                            coord_overlap=float(ov[idx].mean()),
                            chi_key=hash_char(chi[:, c])))
        rec["clusters"] = irr
        chars = descended_characters(surf["rel"], len(surf["gen_names"]))
        qr = q if n_red is None or n_red == n else solve_quad(m, k, n_red)
        rec["sectors"] = nd_spectra(qr, chars, surf["gen_names"])
        rec["n_red"] = qr.n
        if qr.prev is not None:  # Richardson extrapolation (P1 FEM: O(h^2))
            coarse = nd_spectra(qr.prev, chars, surf["gen_names"])
            for sf, sc in zip(rec["sectors"], coarse):
                a, b = np.array(sf["eigenvalues"]), np.array(sc["eigenvalues"])
                r = qr.n / qr.prev.n
                nn = min(len(a), len(b))
                sf["eigenvalues_coarse"] = b.tolist()
                sf["eigenvalues_extrap"] = ((r * r * a[:nn] - b[:nn]) / (r * r - 1)).tolist()
        for sec in rec["sectors"]:
            j0 = 1 if not any(sec["signs"]) else 0  # skip the constant in the trivial sector
            sec["lowest"] = sec["eigenvalues"][j0]
            sec["lowest_extrap"] = sec.get("eigenvalues_extrap", sec["eigenvalues"])[j0]
        lab = {c["eig"]: c for c in irr}
        nxt = min(lab, key=lambda e: abs(e - rec["lambda2_next"]))
        c = lab[nxt]
        rec["next_irrep_dim"] = c["dim"]
        if c["dim"] == 1 and abs(c["chi_norm"] - 1) < 1e-3:
            sl = "".join("N" if x > 0 else "D" for x in c["gen_chars"])
            sec = [x for x in rec["sectors"] if x["label"] == sl][0]
            rec["next_sector"] = sl
            rec["lambda2_next_extrap"] = sec["lowest_extrap"]
    rec["seconds"] = time.time() - t0
    if keep:
        return rec, dict(q=q, surf=surf, F=F, vals=vals, U=U, ov=ov)
    return rec


def hash_char(c):
    return int(abs(hash(tuple(np.round(c, 3) + 0.0))) % (10 ** 12))
