"""Singular-limit model of minimal doublings of S^2 (and of the Clifford torus) in S^3.
All Green's functions are scaled so that 2*pi*G ~ log r at the pole; (Delta+mu) G_mu = delta."""
import numpy as np
from scipy.special import lpmv, digamma
from scipy.optimize import least_squares, brentq
from scipy.spatial import ConvexHull
import scipy.sparse as sp
from scipy.sparse.linalg import eigsh

EG = np.euler_gamma
R2 = 7/6 - np.log(2)                       # regular part of the generalised G_2


def g2(z):                                 # 2 pi G_2, G_2 orthogonal to l=1
    return 0.5*(z*np.log((1-z)/2) + 1 + 4*z/3)


def nu_of(mu): return -0.5 + np.sqrt(0.25 + mu)


def gmu(z, mu):                            # 2 pi G_mu for mu>0, not an eigenvalue l(l+1)
    n = nu_of(mu)
    return np.pi/(2*np.sin(np.pi*n))*lpmv(0, n, -z)


def Rmu(mu):
    n = nu_of(mu)
    return digamma(n+1) + 0.5*np.pi/np.tan(np.pi*n) + EG - np.log(2)


def gseries(z, mu, L=4000):                # independent check: 2 pi G_mu from the l-series
    p0, p1, s = np.ones_like(z), z.copy(), np.zeros_like(z)
    ref = 0.5*np.log((1-z)/2) + 0.5        # 2 pi G_0 (zero mean)
    s += 0.5/mu
    for l in range(1, L):
        lam = l*(l+1)
        s += (2*l+1)/2*p1*(1/(mu-lam) + 1/lam)
        p0, p1 = p1, ((2*l+1)*z*p1 - l*p0)/(l+1)
    return ref + s


def gram(P): return np.clip(P@P.T, -1, 1)


def M(P, tau, mu):
    Z = gram(P)
    np.fill_diagonal(Z, 0)
    A = gmu(Z, mu)
    np.fill_diagonal(A, Rmu(mu) - np.log(2/tau))
    return A


def M2V(P, tau):                           # M(2) restricted to V = {sum c_i p_i = 0}
    Z = gram(P)
    np.fill_diagonal(Z, 0)
    A = g2(Z)
    np.fill_diagonal(A, R2 - np.log(2/tau))
    U, s, _ = np.linalg.svd(P)
    V = U[:, np.sum(s > 1e-9):]
    return V.T@A@V


def match(P, tau0=None):
    """Solve matching + balance for (tau, linear part ell)."""
    m = len(P)
    Z = gram(P)
    np.fill_diagonal(Z, 0)
    A = g2(Z)
    np.fill_diagonal(A, R2)

    def F(x):
        t = np.exp(x[:m])
        return np.r_[A@t + P@x[m:] - t*np.log(2/t), P.T@t]/np.exp(np.mean(x[:m]))
    lam = A.sum()/m
    x0 = np.r_[np.full(m, np.log(2) - lam), 0, 0, 0] if tau0 is None else np.r_[np.log(tau0), 0, 0, 0]
    r = least_squares(F, x0, xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=400)
    return np.exp(r.x[:m]), r.x[m:], np.abs(r.fun).max()


def phi(X, P, tau, ell):
    return g2(np.clip(X@P.T, -1, 1-1e-15))@tau + X@ell


def force(P, tau, ell):                    # |tangential gradient| of regular part at each neck
    out = []
    for i in range(len(P)):
        g = ell.copy()
        for j in range(len(P)):
            if j != i:
                z = P[i]@P[j]
                g = g + tau[j]*0.5*(np.log((1-z)/2) - z/(1-z) + 4/3)*P[j]
        g = g - (g@P[i])*P[i]
        out.append(np.linalg.norm(g))
    return max(out)


def phi2(P, tau, ell):                     # int phi^2 through -tau^T M'(2) tau, exact l-series
    Z = gram(P)
    s = 0
    p0, p1 = np.ones_like(Z), Z.copy()
    for l in range(0, 3000):
        if l != 1:
            s += (2*l+1)/(4*np.pi)*(tau@p0@tau)/(2-l*(l+1))**2
        p0, p1 = p1, ((2*l+3)*Z*p1 - (l+1)*p0)/(l+2)
    return 4*np.pi**2*s + 4*np.pi/3*ell@ell


def npos(P, tau, mu): return int((np.linalg.eigvalsh(M(P, tau, mu)) > 0).sum())


def mu_orbit(P, orb, tau, lo=1e-6, hi=5.999):
    """Eigenvalue of the fully symmetric antisymmetric mode (orbit-reduced matrix, no pole at 2)."""
    B = np.array([(orb == k)/np.sqrt((orb == k).sum()) for k in range(orb.max()+1)]).T.astype(float)

    def f(mu):
        if abs(mu-2) < 1e-9:
            mu = 2 + 1e-9
        return np.linalg.eigvalsh(B.T@M(P, tau, mu)@B)[-1]
    return brentq(f, lo, hi, xtol=1e-12) if f(hi) < 0 else np.nan


# ---------- configurations -------------------------------------------------
def nrm(X): return X/np.linalg.norm(X, axis=1)[:, None]


def ring(k, z, a0=0.):
    a = a0 + 2*np.pi*np.arange(k)/k
    r = np.sqrt(1-z*z)
    return np.c_[r*np.cos(a), r*np.sin(a), np.full(k, z)]


def platonic(n):
    g = (1+5**.5)/2
    s = [-1, 1]
    cube = [[a, b, c] for a in s for b in s for c in s]
    if n == 4: X = [[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]]
    if n == 6: X = np.r_[np.eye(3), -np.eye(3)]
    if n == 8: X = cube
    if n == 12: X = [v for a in s for b in s for v in ([0, a, b*g], [a, b*g, 0], [b*g, 0, a])]
    if n == 20: X = cube + [v for a in s for b in s for v in ([0, a/g, b*g], [a/g, b*g, 0], [b*g, 0, a/g])]
    return nrm(np.array(X, float))


# ---------- P1 finite elements on the sphere minus discs --------------------
def fib(n):
    i = np.arange(n) + .5
    z = 1 - 2*i/n
    a = np.pi*(1+5**.5)*i
    return np.c_[np.sqrt(1-z*z)*np.cos(a), np.sqrt(1-z*z)*np.sin(a), z]


def frame(p):
    a = np.eye(3)[np.argmin(abs(p))]
    e = np.cross(p, a); e /= np.linalg.norm(e)
    return e, np.cross(p, e)


def mesh(P, radii, n=6000, nb=48):
    """radii[i](angles) -> geodesic hole radius. Graded polar rings near each neck."""
    X, bd, outer = [], [], []
    h = np.sqrt(4*np.pi/n)
    dmin = np.arccos(np.sort(gram(P) - 2*np.eye(len(P)), 1)[:, -1].max()) if len(P) > 1 else 3
    q = 1 + 2*np.pi/nb
    for i, p in enumerate(P):
        e, f = frame(p)
        k, s = 0, 1.
        r0max = radii[i](np.zeros(1))[0]
        while True:
            a = 2*np.pi*(np.arange(nb) + .5*(k % 2))/nb
            r = radii[i](a)*s
            if k > 0 and (r.max()*2*np.pi/nb > h or r.max() > .42*dmin):
                break
            X.append(np.cos(r)[:, None]*p + np.sin(r)[:, None]*(np.cos(a)[:, None]*e + np.sin(a)[:, None]*f))
            bd.append(np.full(nb, i if k == 0 else -1))
            last = r.max(); k += 1; s *= q
        outer.append(last)
    F = fib(n)
    ang = np.arccos(np.clip(F@P.T, -1, 1))
    F = F[(ang > np.array(outer) + .6*h).all(1)]
    X = np.vstack(X + [F]); bd = np.r_[np.concatenate(bd), np.full(len(F), -1)]
    T = ConvexHull(X).simplices
    b = bd[T]
    T = T[~((b[:, 0] >= 0) & (b[:, 0] == b[:, 1]) & (b[:, 1] == b[:, 2]))]
    return X, T, bd >= 0


def fem(X, T, bd, k=4, dirichlet=True):
    v = [X[T[:, (i+2) % 3]] - X[T[:, (i+1) % 3]] for i in range(3)]
    A = .5*np.linalg.norm(np.cross(v[0], v[1]), axis=1)
    I, J, S, Q = [], [], [], []
    for i in range(3):
        for j in range(3):
            I.append(T[:, i]); J.append(T[:, j])
            S.append((v[i]*v[j]).sum(1)/(4*A)); Q.append(A/12*(1 + (i == j)))
    n = len(X)
    ij = (np.concatenate(I), np.concatenate(J))
    K = sp.csr_matrix((np.concatenate(S), ij), (n, n))
    B = sp.csr_matrix((np.concatenate(Q), ij), (n, n))
    if dirichlet:
        f = np.where(~bd)[0]
        K, B = K[f][:, f], B[f][:, f]
    return np.sort(eigsh(K.tocsc(), k, B.tocsc(), sigma=-.1, return_eigenvectors=False))


# ---------- square k x k neck lattice on the Clifford torus ------------------
def torus_blocks(k, N=60):
    a = np.sqrt(2)*np.pi/k
    eta = np.exp(-np.pi/12)*np.prod(1-np.exp(-2*np.pi*np.arange(1, 30)))
    R0 = np.log(2*np.pi*eta**2/a)
    n = np.arange(-N, N+1)
    KX, KY = np.meshgrid(2*np.pi/a*n, 2*np.pi/a*n)
    K2 = KX**2 + KY**2
    keep = (K2 > 0) & (K2 <= (2*np.pi/a*N)**2)

    def f(mu, i, j):
        w = np.sqrt(2)
        l = (KX+w*i)**2 + (KY+w*j)**2
        return R0 + 2*np.pi/a**2*(1/(mu-2*(i*i+j*j)) + (1/(mu-l[keep]) + 1/K2[keep]).sum()), l
    return f, a


def torus_antisym(k):
    f, a = torus_blocks(k)
    Lam = f(4., 0, 0)[0]
    lows = []
    h = k//2
    for i in range(0, h+1):
        for j in range(0, i+1):
            pol = np.unique(np.round(f(1., i, j)[1].ravel(), 9))
            pol = np.r_[0, pol[pol > 1e-9]] if (i or j) else pol
            for lo, hi in zip(pol[:-1], pol[1:]):
                F = lambda m: f(m, i, j)[0] - Lam
                e = 1e-7*(hi-lo)
                if F(lo+e) > 0 > F(hi-e):
                    lows.append((brentq(F, lo+e, hi-e), i, j)); break
    lows.sort()
    return 2*np.exp(-Lam), a, lows
