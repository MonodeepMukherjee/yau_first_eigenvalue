"""Route 03: where Choi-Wang loses a factor 2, and what a weighted Reilly argument can certify.
Clifford hypersurface S^k x S^l (k+l=n) in S^{n+1}: point (cos t x, sin t y), minimal at tan^2 t0=l/k.
The side 0<=t<=t0 is a tube around S^k. k=0 stands for the hemisphere (t0=pi/2). m=n+1."""
import json, os
import numpy as np, sympy as sp
from numpy.polynomial.legendre import leggauss
from scipy.integrate import solve_ivp
from scipy.optimize import linprog

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = {}

# ---------------------------------------------------------------- 1. weighted Reilly, no symmetry
def check_reilly(N):
    """Full Qiu-Xia identity (K=1) on the solid Clifford torus in S^3, for generic f, V."""
    X = sp.symbols("x0:4")
    f = X[0]*X[2] + sp.Rational(1, 2)*X[1]**3 + X[3]*X[0]**2 - X[2] + X[1]*X[3]
    V = 1 + X[0]/3 + X[2]*X[1]/2 + X[3]**2/4
    def lam(e):
        g = [sp.diff(e, a) for a in X]
        H = [[sp.diff(a, b) for b in X] for a in g]
        fn = sp.lambdify(X, [e, g, H], "numpy")
        def ev(P):
            e0, g0, H0 = fn(*P)
            one = np.ones(P.shape[1])
            return (e0*one, np.array([a*one for a in g0]),
                    np.array([[a*one for a in r] for r in H0]))
        return ev
    F, W = lam(f), lam(V)
    def geom(fn, P, E):                       # E: orthonormal tangent frame (3,4,pts)
        e, g, H = fn(P)
        gr = np.einsum("iap,ap->ip", E, g)
        rad = np.einsum("ap,ap->p", P, g)     # Hess on the sphere = D^2 - (radial deriv) g
        He = np.einsum("iap,abp,jbp->ijp", E, H, E) - rad*np.eye(3)[:, :, None]
        return e, gr, He
    th = 2*np.pi*np.arange(N)/N
    def pts(t):
        T, A, B = [a.ravel() for a in np.meshgrid(t, th, th, indexing="ij")]
        c, s, z = np.cos(T), np.sin(T), 0*T
        P = np.array([c*np.cos(A), c*np.sin(A), s*np.cos(B), s*np.sin(B)])
        E = np.array([[-s*np.cos(A), -s*np.sin(A), c*np.cos(B), c*np.sin(B)],
                      [-np.sin(A), np.cos(A), z, z], [z, z, -np.sin(B), np.cos(B)]])
        return T, P, E
    x, w = leggauss(N); t0 = np.pi/4
    T, P, E = pts((x+1)*t0/2)
    wt = np.repeat(w*t0/2, N*N)*np.cos(T)*np.sin(T)*(2*np.pi/N)**2
    e, g, H = geom(F, P, E); v, gv, Hv = geom(W, P, E)
    I = np.eye(3)[:, :, None]; tr = lambda M: np.einsum("iip->p", M)
    lhs = (wt*v*((tr(H)+3*e)**2 - ((H+e*I)**2).sum((0, 1)))).sum()
    Q = Hv - (tr(Hv) + 2*v)*I
    bulk = (wt*(np.einsum("ijp,ip,jp->p", Q, g, g) + 2*(tr(Hv)+3*v)*e**2)).sum()
    T, P, E = pts(np.array([t0])); ws = .5*(2*np.pi/N)**2
    e, g, H = geom(F, P, E); v, gv, Hv = geom(W, P, E)
    lapS = H[1, 1] + H[2, 2]                                  # Delta_Sigma u, since H_Sigma=0
    hh = -np.tan(t0)*g[1]**2 + g[2]**2/np.tan(t0)
    bd = ws*(v*(2*g[0]*lapS + hh + 4*e*g[0]) + gv[0]*(g[1]**2+g[2]**2 - 2*e**2)).sum()
    return lhs, bulk + bd

r = [check_reilly(N) for N in (8, 12, 20)]
OUT["reilly_generic_check"] = [dict(lhs=a, rhs=b, rel=abs(a-b)/abs(a)) for a, b in r]
print("weighted Reilly, generic f,V:", OUT["reilly_generic_check"])

# ---------------------------------------------------------------- 2. separated modes
def mode(k, l, a, b, c=0., side=0, N=60, rtol=1e-12):
    """Extension Delta f=-c f of Y_a(x)Y_b(y) into one side; all integrals per unit ||u||^2_L2(S^k x S^l)."""
    if side: k, l, a, b = l, k, b, a
    n, m = k+l, k+l+1
    al, be = a*(a+k-1), b*(b+l-1)
    t0 = np.arctan(np.sqrt(l/k)); e = 1e-4
    L = lambda t: l/np.tan(t) - k*np.tan(t)
    pot = lambda t: al/np.cos(t)**2 + be/np.sin(t)**2 - c
    rhs = lambda t, y: [y[1], -L(t)*y[1] + pot(t)*y[0]]
    # Frobenius start F=t^b(1+g t^2): matches the t^b term of the ODE
    g = (al - c + be/3 + b*(k + l/3))/((b+2)*(b+1) + l*(b+2) - be)
    y0 = [e**b*(1+g*e*e), (b*e**(b-1) if b else 0) + (b+2)*g*e**(b+1)]
    x, w = leggauss(N); t = e + (x+1)*(t0-e)/2; w = w*(t0-e)/2
    s = solve_ivp(rhs, (e, t0), y0, method="DOP853", rtol=rtol, atol=1e-30, t_eval=np.append(t, t0))
    F0 = s.y[0, -1]; F, Fp = s.y[0, :-1]/F0, s.y[1, :-1]/F0; Fn = s.y[1, -1]/F0
    Fpp = -L(t)*Fp + pot(t)*F
    C, S = np.cos(t), np.sin(t); J = w*C**k*S**l; J0 = np.cos(t0)**k*np.sin(t0)**l
    T = np.tan(t)
    hess = (Fpp**2 + 2*al*((F/C)*T + Fp/C)**2 + 2*be*(Fp/S - F/(S*T))**2
            + F**2*(al**2-(k-1)*al)/C**4 + 2*T*Fp*F*al/C**2 + k*T**2*Fp**2
            + F**2*(be**2-(l-1)*be)/S**4 - 2*Fp*F*be/(T*S**2) + l*Fp**2/T**2
            + 2*al*be*F**2/(C*S)**2)
    lam = al/np.cos(t0)**2 + be/np.sin(t0)**2
    D = (J*(Fp**2 + (pot(t)+c)*F**2)).sum(); P = (J*F**2).sum()
    h = J0*(-np.tan(t0)*al/np.cos(t0)**2 + be/np.sin(t0)**2/np.tan(t0))
    return dict(n=n, lam=lam, D=D, P=P, G=c*c*P, H=(J*hess).sum(), h=h, flux=J0*Fn,
                t=t, F=F, Fp=Fp, t0=t0, J=J, J0=J0, hess=hess, al=al, be=be,
                sol=(s.t, s.y/F0))

def resid(q):   # Reilly: G - H - nD = -2 lam flux + h
    return (q["G"]-q["H"]-q["n"]*q["D"] + 2*q["lam"]*q["flux"] - q["h"])/(2*q["lam"]*abs(q["flux"]))

MODES = [(1, 1, 1, 0), (1, 1, 1, 1), (1, 1, 2, 0), (1, 1, 2, 1), (1, 1, 3, 3), (1, 2, 1, 0),
         (1, 2, 0, 1), (1, 2, 1, 1), (2, 2, 1, 0), (2, 2, 1, 1), (1, 4, 1, 0), (1, 4, 0, 1)]
OUT["budget"] = []
for M in MODES:
    A, B = mode(*M), mode(*M, side=1); n = A["n"]; D = A["D"]+B["D"]
    OUT["budget"].append(dict(k=M[0], l=M[1], a=M[2], b=M[3], n=n, lam=A["lam"],
        ricci=n*D/D, hess_two_sided=(A["H"]+B["H"])/D, two_lam=2*A["lam"],
        lam_from_budget=(n + (A["H"]+B["H"])/D)/2,
        one_side=[dict(hess=q["H"]/q["D"], h_term=q["h"]/q["D"], reilly_resid=resid(q)) for q in (A, B)]))
for b in OUT["budget"]:
    print(b["k"], b["l"], b["a"], b["b"], "lam=%.4f n=%d Hess/D=%.5f -> %.6f" % (
        b["lam"], b["n"], b["hess_two_sided"], b["lam_from_budget"]),
        ["H %.4f h %+.4f res %.1e" % (s["hess"], s["h_term"], s["reilly_resid"]) for s in b["one_side"]])
OUT["ode_convergence"] = [mode(1, 1, 2, 1, N=N)["H"] for N in (15, 30, 60)]

# ---------------------------------------------------------------- 3. (c, rho) family
def cert(n, c, rho): return n/2*(1-c*c*rho/(n+1))/(1-c*rho)
def best(n, rho):
    m = n+1; return n*(1-np.sqrt(1-m*rho))/(m*rho)
OUT["c_family"] = {}
CS = np.linspace(0, .999, 41)
for M in [(1, 1, 1, 0), (1, 1, 1, 1), (1, 2, 1, 0), (1, 2, 0, 1), (2, 2, 1, 0), (1, 4, 1, 0)]:
    n = M[0]+M[1]; row = []
    for z in CS:
        q = [mode(*M, c=z*(n+1), side=s) for s in (0, 1)]
        D, P = q[0]["D"]+q[1]["D"], q[0]["P"]+q[1]["P"]
        T = sum(v["H"] for v in q) - (z*(n+1))**2*P/(n+1)
        row.append([z, (n+1)*P/D, cert(n, z*(n+1), P/D)/n, (q[0]["lam"] - T/2/(D-z*(n+1)*P))/n])
    OUT["c_family"]["S%dxS%d (%d,%d)" % M] = row
    print(M, "bound/n at c/m=0,.5,.999:", [round(row[i][2], 5) for i in (0, 20, 40)],
          "max |two routes|", max(abs(a[2]-a[3]) for a in row))

def key_identity(k, l, a, b, c, lam):
    """Barrier identity for ANY trace u (not only eigenfunctions), V=W=0 on Sigma, any lam:
    bulk form = int V|T0|^2 + int V_nu(|grad u|^2-lam u^2) - int W_nu u^2/2."""
    q = mode(k, l, a, b, c); n, m, t, J, F, Fp = q["n"], q["n"]+1, q["t"], q["J"], q["F"], q["Fp"]
    t0 = q["t0"]; z = np.cos(2*t)-np.cos(2*t0)
    V, V1, V2 = z*(1+z), -2*np.sin(2*t)*(1+2*z), -4*np.cos(2*t)*(1+2*z)+8*np.sin(2*t)**2
    W, W1, W2 = .7*z, -1.4*np.sin(2*t), -2.8*np.cos(2*t)
    L, T = l/np.tan(t)-k*np.tan(t), np.tan(t); LV, LW = V2+L*V1, W2+L*W1
    base = (2*lam-n)*V + W + LV
    bulk = (J*((base-V2)*Fp**2 + (base+T*V1)*q["al"]*F**2/np.cos(t)**2 + (base-V1/T)*q["be"]*F**2/np.sin(t)**2
               + ((n*c*c/m-2*lam*c)*V - c*W - lam*LV - LW/2)*F**2)).sum()
    T0 = (J*V*(q["hess"]-c*c*F**2/m)).sum()
    Vn, Wn = -2*np.sin(2*t0), -1.4*np.sin(2*t0)
    return float(bulk), float(T0 + q["J0"]*(Vn*(q["lam"]-lam) - Wn/2))
OUT["barrier_identity"] = [key_identity(*a) for a in
    [(1, 1, 0, 0, 1.3, 1.4), (1, 1, 2, 1, 2., 1.7), (1, 2, 1, 1, 3., 2.), (2, 2, 0, 0, 4., 3.), (1, 4, 0, 1, 2., 3.)]]
print("barrier identity (bulk, boundary side):", OUT["barrier_identity"])

# ---------------------------------------------------------------- 4. falsification test: spectral LP
def lp(k, l, lam, cm=1., d=6, N=50, nph=31):
    """min s, V,W,psi exact smooth functions (Legendre series, degree d, in y=cos(jt)); int V=1.
    Form [[S,X],[X,Q]] <= s, S=((2lam-n)V+W+Lap V)g-Hess V, Q as in NOTES. V>=0 at nodes; V free on Sigma,
    W=psi=0 on Sigma, W_nu<=0. A strictly negative s for lam>n/2 on a Clifford side would refute the theorem.
    Returns s and the max of the same form re-evaluated on a 7x finer grid, and min V there."""
    from numpy.polynomial import Legendre as Lg
    n, m = k+l, k+l+1; j = 2 if k else 1; t0 = np.arctan(np.sqrt(l/k)) if k else np.pi/2
    mu, c0, y0 = 2*lam-n, cm*m, np.cos(j*t0); K = d+1
    def blocks(t):
        y, sj, cj = np.cos(j*t), np.sin(j*t), np.cos(j*t)
        B = [Lg.basis(i, [y0, 1]) for i in range(K)]
        f0 = np.array([b(y) for b in B]).T; dy = np.array([b.deriv()(y) for b in B]).T
        dd = np.array([b.deriv(2)(y) for b in B]).T
        c = lambda a: a[:, None]
        V, V1 = f0, -j*c(sj)*dy; V2 = -j*j*c(cj)*dy + j*j*c(sj)**2*dd
        g, g1 = y-y0, -j*sj
        W, W1 = c(g)*V, c(g1)*V+c(g)*V1; W2 = c(-j*j*cj)*V + 2*c(g1)*V1 + c(g)*V2
        P, P1 = c(sj*g)*V, c(j*cj*g+sj*g1)*V + c(sj*g)*V1
        ct, tn = c(1/np.tan(t)), c(np.tan(t)) if k else 0.
        L = l*ct - k*tn
        LV, LW = V2+L*V1, W2+L*W1
        base = mu*V + LV; Z = 0*V
        f = lambda a, b, e: np.hstack([a, b, e])
        tang = [f(base-ct*V1, W, Z)] + ([f(base+tn*V1, W, Z)] if k else [])
        return (tang, f(base-V2, W, Z), f(Z, Z, P),
                f((n*c0*c0/m-2*lam*c0)*V-lam*LV, -c0*W-LW/2, P1+L*P), f(V, Z, Z), W1)
    x = (1-np.cos(np.pi*np.arange(N+1)/N))/2; t = 1e-4+(t0-1e-4)*x
    tang, R, X, Q, V, W1 = blocks(t); one = lambda a: np.hstack([a, -np.ones((len(a), 1))])
    A = [one(a) for a in tang]
    for ph in np.linspace(-np.pi/2, np.pi/2, nph)[1:]:
        c, s_ = np.cos(ph), np.sin(ph); A.append(one(c*c*R + 2*c*s_*X + s_*s_*Q))
    zc = np.zeros((N+1, 1)); A.append(np.hstack([-V, zc]))
    A.append(np.hstack([np.zeros((1, K)), W1[-1:], np.zeros((1, K+1))]))
    xg, wg = leggauss(40); tg = 1e-4+(t0-1e-4)*(xg+1)/2; wg = wg/2*(t0-1e-4)*np.cos(tg)**k*np.sin(tg)**l
    A = np.vstack(A); eq = np.hstack([(wg[:, None]*blocks(tg)[4]).sum(0), 0])[None]
    r = linprog(np.eye(3*K+1)[-1], A_ub=A, b_ub=np.zeros(len(A)), A_eq=eq, b_eq=[wg.sum()],
                bounds=[(-1e4, 1e4)]*(3*K)+[(None, None)], method="highs")
    if r.status: return [None]*3
    z = r.x[:-1]; tt = np.linspace(1e-4, t0, 7*N); tang, R, X, Q, V, _ = blocks(tt)
    a, b, q = R@z, X@z, Q@z
    top = max(((a+q)/2+np.hypot((a-q)/2, b)).max(), max((u@z).max() for u in tang))
    return [float(r.fun), float(top), float((V@z).min())]

LG = np.array([.3, .4, .45, .5, .55, .6, .75, .9]); CG = [.25, .5, .75, 1.]
def lpc(k, l, lam, d):      # best over c/m in CG; positive control: s<0 for lam<n/2 (V=1, c<2 lam)
    return min(([*lp(k, l, lam, c, d), c] for c in CG), key=lambda v: 9e9 if v[0] is None else v[0])
OUT["lp"] = {"lam_over_n": LG.tolist(), "c_over_m": CG, "columns": "[s, sup on fine grid, min V, c/m]"}
for k, l in [(0, 2), (1, 1), (1, 2), (2, 1)]:
    nm = "hemisphere n=%d" % l if k == 0 else "S%dxS%d tube of S%d" % (k, l, k)
    OUT["lp"][nm] = {str(d): [lpc(k, l, z*(k+l), d) for z in LG] for d in (4, 8)}
    for d in (4, 8): print(nm, "deg", d, [None if v[0] is None else (round(v[0], 4), round(v[1], 4), v[3])
                                          for v in OUT["lp"][nm][str(d)]], flush=True)
OUT["lp_degree_S1xS1_lam0.55n_c=m"] = {d: lp(1, 1, 1.1, d=d) for d in (4, 6, 8, 10)}
print(OUT["lp_degree_S1xS1_lam0.55n_c=m"])
json.dump(OUT, open(os.path.join(HERE, "results.json"), "w"), indent=1)
if __name__ == "__main__" and os.path.exists(os.path.join(HERE, "plot.py")):
    import runpy; runpy.run_path(os.path.join(HERE, "plot.py"), init_globals=dict(mode=mode, best=best, cert=cert, OUT=OUT))
