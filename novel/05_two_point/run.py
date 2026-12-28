"""Two-point (chordal) maximum principle for eigenfunctions on minimal surfaces in S^3."""
import json, os, sys
import numpy as np, sympy as sp
from scipy.optimize import linprog, minimize, brentq
from scipy.linalg import eigh
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
rng = np.random.default_rng(5)
R = {}

# ---------- surfaces: F, unit normal, metric W(y)^2 dx^2 + V^2 dy^2, W'(y), H (Lap F=-2F+H nu)
class Flat:
    def __init__(s, r1):
        s.r1, s.r2 = r1, np.sqrt(1 - r1 * r1); s.per = (2*np.pi, 2*np.pi)
        s.H = s.r1/s.r2 - s.r2/s.r1          # sign verified by the identity test
    def F(s, x, y): return np.stack([s.r1*np.cos(x), s.r1*np.sin(x), s.r2*np.cos(y), s.r2*np.sin(y)], -1)
    def nu(s, x, y): return np.stack([s.r2*np.cos(x), s.r2*np.sin(x), -s.r1*np.cos(y), -s.r1*np.sin(y)], -1)
    def W(s, y): return s.r1 + 0*y
    def dW(s, y): return 0*y
    def V(s): return s.r2
class Tau:
    H = 0.
    def __init__(s, m, k): s.m, s.k = m, k; s.per = (2*np.pi, 2*np.pi)
    def F(s, x, y): return np.stack([np.cos(s.m*x)*np.cos(y), np.sin(s.m*x)*np.cos(y),
                                     np.cos(s.k*x)*np.sin(y), np.sin(s.k*x)*np.sin(y)], -1)
    def nu(s, x, y):
        m, k = s.m, s.k
        return np.stack([k*np.sin(y)*np.sin(m*x), -k*np.sin(y)*np.cos(m*x),
                         -m*np.cos(y)*np.sin(k*x), m*np.cos(y)*np.cos(k*x)], -1)/s.W(y)[..., None]
    def W(s, y): return np.sqrt(s.m**2*np.cos(y)**2 + s.k**2*np.sin(y)**2)
    def dW(s, y): return (s.k**2 - s.m**2)*np.sin(y)*np.cos(y)/s.W(y)
    def V(s): return 1.

def frame(S, p):
    """orthonormal tangent vectors in R^4 (rows) at p=(x,y)"""
    x, y = p; h = 1e-5
    ex = (S.F(np.array(x+h), np.array(y)) - S.F(np.array(x-h), np.array(y)))/(2*h)/S.W(np.array(y))
    ey = (S.F(np.array(x), np.array(y+h)) - S.F(np.array(x), np.array(y-h)))/(2*h)/S.V()
    return np.array([ex, ey])

def geometry(S, p, q):
    """config (d, z=sin^2(theta/2), X, Y, P, M) and the coupled frames e_i, f_i"""
    Fp, Fq = S.F(*map(np.array, p)), S.F(*map(np.array, q))
    n1, n2 = S.nu(*map(np.array, p)), S.nu(*map(np.array, q))
    D = Fp - Fq; d = np.linalg.norm(D); w = D/d
    ref = lambda v: v - 2*(v@w)*w
    N = ref(n1); flip = 1.
    z = (1 - N@n2)/2
    if z > .5: n2 = -n2; flip = -1.; z = 1 - z
    # common line l of R T_p and T_q inside q^perp, then complete by rotation about l
    A = np.array([Fq, N, n2]); l = np.linalg.svd(A)[2][3]
    if np.linalg.norm(N - n2) < 1e-7: l = frame(S, q)[0]
    def comp(n):   # unit vector orthogonal to Fq, n, l with fixed orientation
        M = np.array([Fq, n, l]); v = np.array([(-1)**i*np.linalg.det(np.delete(M, i, 1)) for i in range(4)])
        return v/np.linalg.norm(v)
    f = np.array([l, comp(n2)]); e = np.array([ref(l), ref(comp(N))])
    diff = e - f; P = ((diff@w)**2).sum(); M = (diff**2).sum() - P
    b = N + n2; b /= np.linalg.norm(b)
    c = N - n2; c = c/np.linalg.norm(c) if np.linalg.norm(c) > 1e-9 else 0*c
    return dict(d=d, w=w, z=z, X=(w@b)**2, Y=(w@c)**2, P=P, M=M, e=e, f=f, n1=n1, n2=n2, flip=flip)

def coupled_second(S, Z, p, q, e, f, h=2e-3):
    """sum_i d^2/dt^2 Z along geodesics (2nd-order jets) leaving p,q with velocities e_i,f_i"""
    def jet(p, v):
        B = frame(S, p); a, b = v@B[0], v@B[1]; y = np.array(p[1])
        W, dW, V = S.W(y), S.dW(y), S.V(); xd, yd = a/W, b/V
        acc = np.array([-2*dW/W*xd*yd, W*dW*xd**2/V**2])
        return lambda t: np.array(p) + t*np.array([xd, yd]) + t*t/2*acc
    tot = 0
    for i in range(2):
        a, b = jet(p, e[i]), jet(q, f[i]); g = lambda t: Z(a(t), b(t))
        tot += (-g(2*h) + 16*g(h) - 30*g(0) + 16*g(-h) - g(-2*h))/(12*h*h)
    return tot

# ---------- 1. identity check at random (non-critical) pairs
C, FT, T31 = Flat(np.sqrt(.5)), Flat(.6), Tau(3, 1)
co = lambda S, a: (lambda p: S.F(np.array(p[0]), np.array(p[1]))@a)
av = np.array([.5, -.3, .7, .2])
tests = {"clifford_lam2": (C, co(C, av), 2.), "clifford_lam4": (C, lambda p: np.cos(p[0])*np.cos(p[1]), 4.),
         "clifford_lam8": (C, lambda p: np.cos(2*p[0]), 8.),
         "flat_r0.6 (non-minimal)": (FT, lambda p: np.cos(p[1]), 1/.64),
         "tau31_lam2 (non-embedded)": (T31, co(T31, av), 2.)}
psi_t = (lambda d: d - .05*d**3, lambda d: 1 - .15*d*d, lambda d: -.3*d); Ct = .8
R["identity_max_abs_error"] = {}; R["coupling_formula_error"] = 0.
for name, (S, u, lam) in tests.items():
    err = 0
    for _ in range(60):
        p, q = rng.uniform(0, 2*np.pi, (2, 2)); g = geometry(S, p, q); d = g["d"]
        if d < .2: continue
        def Z(a, b): return u(a) - u(b) - Ct*psi_t[0](np.linalg.norm(S.F(*a) - S.F(*b)))
        num = coupled_second(S, Z, p, q, g["e"], g["f"])
        # <w, Lap F(p) - Lap F(q)> = -2d + H<w,nu_p-nu_q>  (undo the orientation flip of nu_q)
        hterm = S.H*(g["w"]@(g["n1"] - g["flip"]*g["n2"]))
        ex = -lam*(u(p)-u(q)) - Ct*(psi_t[2](d)*g["P"] + psi_t[1](d)*(g["M"]/d - 2*d + hterm))
        err = max(err, abs(num - ex))
        z, X, Y = g["z"], g["X"], g["Y"]
        if z > 1e-8:
            R["coupling_formula_error"] = max(R["coupling_formula_error"], abs(g["M"] - 4*z*(1-X)),
                                          abs(g["P"] - 4*(1 - d*d/4 - X - Y*z)))
    R["identity_max_abs_error"][name] = float(err)

# ---------- 2. non-collapsing constant and |R nu_x - nu_y| <= kappa d
def noncollapse(S, n=400000):
    x, y, a, b = rng.uniform(0, 2*np.pi, (4, n))
    # half of the sample close to the diagonal
    k = n//2; r = 10**rng.uniform(-2, 0, k); t = rng.uniform(0, 2*np.pi, k)
    a[:k] = x[:k] + r*np.cos(t); b[:k] = y[:k] + r*np.sin(t)
    P, Q, n1, n2 = S.F(x, y), S.F(a, b), S.nu(x, y), S.nu(a, b)
    d2 = ((P-Q)**2).sum(-1); s = d2 > 1e-5; P, Q, n1, n2, d2 = P[s], Q[s], n1[s], n2[s], d2[s]
    kap = 2*np.abs((Q*n1).sum(-1))/d2
    N = n1 - 2*((P-Q)*n1).sum(-1)[:, None]*(P-Q)/d2[:, None]
    mis = np.sqrt(((N-n2)**2).sum(-1)/d2)
    return kap, mis, np.sqrt(d2)
NC = {n: noncollapse(S) for n, S in (("clifford", C), ("flat_r0.6", FT), ("tau31", T31))}
R["noncollapsing"] = {n: dict(kappa_sampled=float(v[0].max()), max_mismatch_over_d=float(v[1].max())) for n, v in NC.items()}

# ---------- 3. f(kappa) from the comparison ODE (numerical optimum) and exact polynomial certificates
def feasible(lam, k2, n):
    h = 2/n; q = 1.
    def beta(d, q):
        c = []
        for A, B in ((2-k2, 4/d**2-1), (2-2/d**2, 2/d**2-.5)):
            r = lam - A*q; c.append(0. if r <= 0 else r/B if B > 1e-12 else 1e9)
        return min(c)
    for i in range(n):
        d = (i+.5)*h; b = beta(d, q)
        if b > q: return False
        q1 = q + h/2*(q-q*q-b)/d; b = beta(d, q1)
        if b > q1: return False
        q += h*(q1-q1*q1-b)/d
        if q <= 0: return False
    return lam <= max(2-k2, 1.5)*q
def fk(k2, n=1500, it=20):
    a, b = 0., 2.001
    for _ in range(it):
        m = (a+b)/2; a, b = (m, b) if feasible(m, k2, n) else (a, m)
    return a
R["f_convergence_kappa1"] = {n: fk(1., n) for n in (500, 1000, 2000, 4000)}
K2 = np.linspace(0, 3, 31); FK = np.array([fk(k) for k in K2])
R["f_table"] = {f"{k:.2f}": float(v) for k, v in zip(K2, FK)}
kstar2 = brentq(lambda k: fk(k, 1500, 24) - 1, 2, 2.6, xtol=1e-4); R["kappa_star_squared"] = float(kstar2)

POW, POW2 = [3, 4, 5, 6, 7, 8], [2, 3, 4, 5, 6, 7]
def certificate(k2, lam):
    """C^1, piecewise polynomial psi: d-..on [0,delta], Taylor-matched piece on [delta,2].
    LP for the coefficients, then exact rational positivity on closed pieces by Sturm root counts."""
    k, L, best = float(k2), float(lam), None
    n1, n2 = len(POW), len(POW2)
    for dl in np.round(np.linspace(.9, 1.94, 27), 2):
        D = np.linspace(1e-3, dl, 220); T = np.linspace(dl, 2, 160)
        mono = lambda j, x, i: [x**j, j*x**(j-1.), j*(j-1)*x**(j-2.) if j > 1 else 0*x][i]
        A1 = [np.stack([mono(j, D, i) for j in [1]+POW] + [0*D]*n2, 1) for i in range(3)]
        t = T - dl
        def head(j, i): return [dl**j + j*dl**(j-1)*t, j*dl**(j-1) + 0*t, 0*t][i]
        A2 = [np.stack([head(j, i) for j in [1]+POW] + [mono(j, t, i) for j in POW2], 1) for i in range(3)]
        m = lambda c, A: c[:, None]*A
        rows = [m(1/D, m((2-k)*D, A1[1]) - m(4-D**2, A1[2]) - L*A1[0]),
                m(2*T-2/T, A2[1]) - m((4-T**2)/2, A2[2]) - L*A2[0]]
        for x, A in ((D, A1), (T, A2)): rows += [m(1/x, -A[2]), A[1] + m(x, A[2])]
        G = np.concatenate(rows)
        o = linprog([0]*(n1+n2)+[-1], np.hstack([-G[:, 1:], np.ones((len(G), 1))]), G[:, 0],
                    bounds=[(-20, 20)]*(n1+n2)+[(None, 1)])
        if o.status == 0 and (best is None or o.x[-1] > best[0]): best = (o.x[-1], dl, o.x[:-1])
    if best is None or best[0] <= 0: return dict(ok=False, kappa2=str(k2), lam=str(lam), margin=None if best is None else float(best[0]))
    d = sp.symbols("d"); dl = sp.Rational(round(best[1]*100), 100)
    cs = [sp.Rational(round(c*10**6), 10**6) for c in best[2]]
    p1 = d + sum(c*d**j for c, j in zip(cs, POW))
    p2 = p1.subs(d, dl) + sp.diff(p1, d).subs(d, dl)*(d-dl) + sum(c*(d-dl)**j for c, j in zip(cs[n1:], POW2))
    good = True
    for n, (p, lo, hi) in enumerate(((p1, sp.Integer(0), dl), (p2, dl, sp.Integer(2)))):
        a, b = sp.diff(p, d), sp.diff(p, d, 2)
        E = ((2-k2)*d*a - (4-d**2)*b - lam*p)/d if n == 0 else (2*d**2-2)*a - d*(4-d**2)/2*b - lam*d*p
        for e in (E, a + d*b, -b/d if n == 0 else -b, a, p/d if n == 0 else p):
            e = sp.Poly(sp.expand(e), d); good &= e.count_roots(lo, hi) == 0 and e.eval((lo+hi)/2) > 0
    return dict(ok=bool(good), kappa2=str(k2), lam=str(lam), delta=str(dl), psi1=str(p1), psi2=str(sp.expand(p2)), margin=float(best[0]))
def pw(c):
    """psi, psi', psi'' of a certificate as numpy functions"""
    d = sp.symbols("d"); dl = float(sp.Rational(c["delta"]))
    f = [[sp.lambdify(d, sp.diff(sp.sympify(c[k], {"d": d}), d, i), "numpy") for k in ("psi1", "psi2")] for i in range(3)]
    return [lambda x, g=g: np.where(np.asarray(x) < dl, g[0](x), g[1](x)) for g in f]
r = sp.Rational
R["certificates"] = [certificate(a, b) for a, b in ((r(1), r(6, 5)), (r(8, 5), r(27, 25)), (r(2), r(51, 50)), (r(11, 5), r(1001, 1000)))]

# ---------- 4. genus floor: which kappa can occur (tube volume + Gauss-Bonnet)
def genus_floor(g):
    def gap(k):
        rho = np.arctan(1/k); s2 = np.sin(2*rho); G = 4*np.pi*(g-1)
        area = (2*np.pi**2 + G*(rho - s2/2))/s2
        return (k*k-1)*area - G
    return brentq(gap, 1, 200)**2
R["genus_floor_kappa2"] = {g: float(genus_floor(g)) for g in range(2, 9)}

# ---------- 5. maxima of the two-point quotient
cert = next((c for c in R["certificates"] if c["ok"]), None)
ps, ps1, ps2 = pw(cert)
LIN = (lambda d: d, lambda d: 1+0*d, lambda d: 0*d)
def sup_ratio(S, u, psi, n=30, starts=12):
    def neg(v):
        D = np.linalg.norm(S.F(v[0], v[1]) - S.F(v[2], v[3])); return -(u(v[:2])-u(v[2:]))/psi(D) if D > 1e-6 else 0.
    V = rng.uniform(0, 2*np.pi, (n**4//2, 4)); D = np.sqrt(((S.F(V[:, 0], V[:, 1])-S.F(V[:, 2], V[:, 3]))**2).sum(-1))
    val = (u(V[:, :2].T) - u(V[:, 2:].T))/psi(D); best = None
    for i in np.argsort(-val)[:starts]:
        o = minimize(neg, V[i], method="Nelder-Mead", options=dict(xatol=1e-9, fatol=1e-13, maxiter=4000))
        if best is None or -o.fun > best[0]: best = (-o.fun, o.x)
    return best
U = {"lam2: x1": (lambda p: np.cos(p[0]), 2.), "lam2: x1+x3": (lambda p: np.cos(p[0])+np.cos(p[1]), 2.),
     "lam4: cos s cos t": (lambda p: np.cos(p[0])*np.cos(p[1]), 4.), "lam8: cos 2s": (lambda p: np.cos(2*p[0]), 8.)}
R["clifford_maxima"] = {}; MAXP = {}
for nm, (u, lam) in U.items():
    for lab, (a, b, c) in (("psi=d", LIN), ("psi=certificate", (ps, ps1, ps2))):
        s, v = sup_ratio(C, u, a); g = geometry(C, v[:2], v[2:]) if np.linalg.norm(C.F(*v[:2])-C.F(*v[2:])) > 1e-3 else None
        out = dict(sup=float(s), chord=0. if g is None else float(g["d"]))
        if g: out["bound_at_max"] = float(((2*g["d"]-g["M"]/g["d"])*b(g["d"]) - g["P"]*c(g["d"]))/a(g["d"]))
        out["lambda"] = lam; out["consistent"] = bool(g is None or out["bound_at_max"] <= lam + 1e-4)
        R["clifford_maxima"][nm+" | "+lab] = out; MAXP[nm+lab] = (s, v)

# ---------- 6. tau_{3,1}: lambda_1 by separation, and blow-up of the quotient at double points
def tau_modes(m, k, N):
    """Fourier-Galerkin; parity phi(y+pi)=(-1)^j phi(y) (quotient by (x+pi,y+pi), m,k odd)"""
    y = np.arange(16*N)*2*np.pi/(16*N); W = Tau(m, k).W(y); out = []
    for j in range(0, 5):
        fr = [n for n in range(0, N) if (n-j) % 2 == 0]
        B = [np.cos(n*y) for n in fr] + [np.sin(n*y) for n in fr if n]; dB = [-n*np.sin(n*y) for n in fr] + [n*np.cos(n*y) for n in fr if n]
        B, dB = np.array(B), np.array(dB)
        w, v = eigh((dB*W)@dB.T + j*j*(B/W)@B.T, (B*W)@B.T)
        out += [(w[i], j, v[:, i], fr) for i in range(4)]
    return sorted(out, key=lambda t: t[0])
R["tau31_lambda1"] = {N: float(tau_modes(3, 1, N)[1][0]) for N in (12, 24, 48)}
R["tau31_low_modes"] = [[float(t[0]), t[1]] for t in tau_modes(3, 1, 48)[:7]]
l1, j1, v1, fr1 = tau_modes(3, 1, 48)[1]
def utau(p):
    y = p[1]; B = [np.cos(n*y) for n in fr1] + [np.sin(n*y) for n in fr1 if n]
    return sum(c*b for c, b in zip(v1, B))*np.cos(j1*p[0])
s0 = np.abs(utau(np.array([np.zeros(400), np.linspace(0, 2*np.pi, 400)]))).max()
# double point search: F(p)=F(q), p!=q (mod the deck map), maximising |u(p)-u(q)|
best = (0, None)
for _ in range(150):
    v = rng.uniform(0, 2*np.pi, 4)
    o = minimize(lambda v: ((T31.F(v[0], v[1])-T31.F(v[2], v[3]))**2).sum(), v, method="BFGS", options=dict(gtol=1e-11))
    du = abs(utau(o.x[:2])-utau(o.x[2:]))/s0
    if o.fun < 1e-16 and du > best[0]: best = (du, o.x)
R["tau31_double_point"] = dict(jump_of_u1_over_max=float(best[0]), pair=None if best[1] is None else [float(t) for t in best[1]])
R["flat_r0.6_lambda1"] = 1/.64
json.dump(R, open(os.path.join(HERE, "results.json"), "w"), indent=1)
if __name__ == "__main__":
    print(json.dumps(R, indent=1))
    if "--nofig" not in sys.argv:
        import fig; fig.draw(globals())
