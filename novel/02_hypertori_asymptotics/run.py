"""Carlotto-Schulz hypertori: large-n limit, and numerical checks of the all-n barrier proof.
See NOTES.md. Scaled variables r=pi/2+x/sqrt n, theta=pi/4+p/sqrt n, t=s/sqrt n."""
import json, os, sys
import numpy as np, sympy as sp
from scipy.integrate import solve_ivp
from scipy.linalg import eigh_tridiagonal, eigvalsh
from scipy.optimize import brentq
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.dirname(HERE))
INF = np.inf; TOL = dict(rtol=1e-11, atol=1e-12, method="DOP853")


def rhs(n, full=False):
    q = np.sqrt(n)
    def f(s, y):
        x, p, a = y[:3]; c, sn = np.cos(a), np.sin(a)
        if n == INF:
            d = [c, sn, -4*p*c + 2*x*sn]; b = -2*x*c - 4*p*sn; k = 2.
        else:
            R, cot, c2 = np.cos(x/q), -np.tan(x/q), -np.tan(2*p/q)
            d = [c, sn/R, ((2*n-2)*c/R*c2 - (2*n-1)*cot*sn)/q]
            b = 2*(n-1)/q*(c*cot + sn*c2/R); k = (2*n-1)/n
        return d + [y[4], -b*y[4] - k*y[3]] if full else d
    return f


def quarter(n, x0, dense=False):
    ev = lambda s, y: y[2]
    ev.terminal, ev.direction = True, 1
    return solve_ivp(rhs(n), (0, 20), [-x0, 0, -np.pi/2], events=ev, dense_output=dense, **TOL)


def shoot(n, grid):
    g = lambda x: quarter(n, x).y[0, -1]
    v = [g(x) for x in grid]
    return [brentq(g, a, b, xtol=1e-12) for a, b, u, w in zip(grid, grid[1:], v, v[1:]) if u*w < 0]


def solve(n):
    x0 = shoot(n, [.46, .53])[0]; q = quarter(n, x0, True); Q = q.t[-1]
    z = solve_ivp(rhs(n, True), (0, 4*Q), [*q.y[:, -1], 1, 0], dense_output=True, **TOL)
    A = z.sol(Q)[3]; c0 = x0 if n == INF else np.sqrt(n)*np.sin(x0/np.sqrt(n))
    return dict(n=n, x0=x0, Q=Q, q=q.sol, z=z.sol, zp=z.y[4, -1], A=A, identity=4*A/c0,
                closure=float(np.abs(z.y[:2, -1] - q.y[:2, -1]).max()))


def logw(n, x, p):  # log orbit volume (up to a constant)
    if n == INF: return -(x**2 + 2*p**2)
    q = np.sqrt(n); return (n-1)*np.log(np.cos(x/q)**2*np.cos(2*p/q))


def parity(lw, L, N, left, right, k=2):
    """Lowest eigenvalues of -(w u')'/w on [0,L], cell-centred; BC 'D' or 'N' at each end."""
    h = L/N; e = np.exp(lw(np.arange(N+1)*h)); m = np.exp(lw((np.arange(N)+.5)*h))
    fl = e.copy(); fl[0] *= 2*(left == "D"); fl[-1] *= 2*(right == "D")
    d = (fl[:-1] + fl[1:])/m/h**2; o = -e[1:-1]/np.sqrt(m[:-1]*m[1:])/h**2
    return eigh_tridiagonal(d, o, select="i", select_range=(0, k-1))[0]


def rich(*a, N=600, **k):
    return (4*parity(*a[:2], 2*N, *a[2:], **k) - parity(*a[:2], N, *a[2:], **k))/3


def block(S, i, j, N=320):
    """Lowest eigenvalue of the (i,j) spherical-harmonic block on the FULL closed profile."""
    n, T = S["n"], 4*S["Q"]; h = T/N; sn = np.sqrt(n)
    Y = S["z"]((np.arange(N)+.5)*h); E = S["z"](np.arange(N)*h)
    m, e = np.exp(logw(n, Y[0], Y[1])), np.exp(logw(n, E[0], E[1])); I = np.arange(N); J = I-1
    M = np.zeros((N, N)); M[I, I] += e/m/h**2; M[J, J] += e/m[J]/h**2
    M[I, J] -= e/np.sqrt(m*m[J])/h**2; M[J, I] -= e/np.sqrt(m*m[J])/h**2
    r, th = np.pi/2 + Y[0]/sn, np.pi/4 + Y[1]/sn
    M[I, I] += (i*(i+n-2)/np.cos(th)**2 + j*(j+n-2)/np.sin(th)**2)/np.sin(r)**2/n
    return eigvalsh(M, subset_by_index=[0, 2])


def symbolic():
    r, t, a, n = sp.symbols("r theta alpha n")
    rp, tp = sp.cos(a), sp.sin(a)/sp.sin(r)
    ap = (2*n-2)*sp.cos(a)*sp.cot(2*t)/sp.sin(r) - (2*n-1)*sp.cot(r)*sp.sin(a)
    D = lambda f: sp.diff(f, r)*rp + sp.diff(f, t)*tp + sp.diff(f, a)*ap
    L = lambda f: D(D(f)) + (n-1)*(2*sp.cot(r)*rp + 2*sp.cot(2*t)*tp)*D(f)
    e1 = L(sp.cos(r)) + (2*n-1)*sp.cos(r)
    e2 = L(t) - ((2*n-2)*sp.cot(2*t) - sp.sin(2*a)*sp.cos(r))/sp.sin(r)**2
    pts = [dict(zip((r, t, a, n), v)) for v in [(1.1, .6, -.7, 2), (.8, .3, -1.2, 7), (1.4, .5, .4, 31)]]
    return [max(abs(float(e.evalf(30, subs=p))) for p in pts) for e in (e1, e2)]


def main():
    ns = [2, 3, 4, 5, 7, 10, 11, 20, 50, 100, 200, 243, 1000, INF]
    S = {n: solve(n) for n in ns}; out = {"runs": {}, "checks": {}}
    for n, s in S.items():
        lw = lambda u, s=s, n=n: (lambda y: logw(n, y[0], y[1]) - logw(n, *s["q"](0)[:2]))(s["q"](u))
        DN, ND = rich(lw, s["Q"], "D", "N")[0], rich(lw, s["Q"], "N", "D")[0]
        NN, DD = rich(lw, s["Q"], "N", "N")[1], rich(lw, s["Q"], "D", "D")[0]
        u = np.linspace(1e-4, 1, 400)*s["Q"]; x, p, a = s["q"](u)
        if n == INF: rat = np.full_like(u, 2.)
        else:
            q = np.sqrt(n); psi = -p/q; r = np.pi/2 + x/q
            rat = ((2*n-2)*np.tan(2*psi) - np.sin(2*a)*np.cos(r))/np.sin(r)**2/psi/(2*n-1)
        s.update(DN=DN, u=u/s["Q"], rat=rat)
        out["runs"][str(n)] = dict(
            rho0=s["x0"], r0=None if n == INF else np.pi/2 - s["x0"]/np.sqrt(n), quarter_scaled=s["Q"],
            phi_max=float(-s["q"](s["Q"])[1]), dz_scaled=s["zp"], dz=None if n == INF else s["zp"]*np.sqrt(n),
            identity_4A_over_c0=s["identity"], closure=s["closure"], target=2 if n == INF else 2-1/n,
            eig_over_n=dict(theta_odd=DN, r_odd=ND, even_even=NN, odd_odd=DD),
            barrier_bound=4 if n == INF else 4-4/n, barrier_min=float(rat.min()))
    big = [20, 50, 100, 200, 243, 1000]; h = 1/np.array(big)
    c = np.polyfit(h, [S[n]["zp"] for n in big], 3)[::-1]
    out["fit"] = dict(const=c[0], one_over_n=c[1], one_over_n2=c[2], direct_limit=S[INF]["zp"])
    k = out["checks"]
    k["symbolic_residuals(cos r, theta)"] = symbolic()
    n = 5; eq = lambda t: (n-1)*np.log(np.maximum(np.sin(2*t), 1e-300))
    k["equator n=5, expect 20"] = float(rich(eq, np.pi/4, "N", "D")[0])
    k["blocks/(2n-1), expect (1,0)=(0,1)=1, others>1"] = {
        str(n): {f"{i}{j}": float((block(S[n], i, j)*n/(2*n-1))[1 if i+j == 0 else 0])
                 for i, j in [(0, 0), (1, 0), (0, 1), (1, 1), (2, 0)]} for n in (2, 3, 10, 100)}
    k["theta_odd n=2 at N=150,300,600"] = [float(parity(lambda u: logw(2, *S[2]["q"](u)[:2]), S[2]["Q"],
                                                        N, "D", "N")[0]) for N in (150, 300, 600)]
    k["roots of shooting on scan rho0 in [.05,2]"] = {str(n): shoot(n, np.linspace(.05, 2, 25))
                                                     for n in (2, 10, INF)}
    json.dump(out, open(os.path.join(HERE, "results.json"), "w"), indent=1, default=float)
    print(json.dumps(out, default=float)); draw(S, c)


def full(s, N=100):
    x, p, _ = s["q"](np.linspace(0, s["Q"], N))
    X = np.r_[x, -x[::-1], -x, x[::-1]]; Y = np.r_[p, p[::-1], -p, -p[::-1]]
    return X, Y


def draw(S, c):
    from style4k import figure, save, CAT, AURORA, POLAR, INK, MUTED, BG
    import matplotlib.pyplot as plt
    fig = figure("Carlotto–Schulz hypertori: the large-n limit, and why λ₁ = 2n−1 for every n",
                 "Rescaled by √n the profiles converge to a closed geodesic of the Gaussian weight "
                 "exp(−ρ²−2φ²). The barrier π/4−θ settles the sign of z′(T) at every n ≥ 2.")
    fin = [n for n in S if n != INF]; L = S[INF]
    col = {n: AURORA(.3 + .62*i/(len(fin)-1)) for i, n in enumerate(fin)}
    # A: surface z(t;n)
    ax = fig.add_axes([0.0, .40, .43, .50], projection="3d"); ax.set_facecolor(BG)
    tau = np.linspace(0, 1, 240); order = fin + [INF]
    lev = np.array([1/n for n in fin] + [0.])
    from scipy.interpolate import PchipInterpolator
    Z = np.array([S[n]["z"](tau*4*S[n]["Q"])[3] for n in order])
    y = np.linspace(0, .5, 90); ZZ = PchipInterpolator(lev[::-1], Z[::-1])(y)
    Tm, Ym = np.meshgrid(tau, y)
    ax.plot_surface(Tm, Ym, ZZ, facecolors=POLAR((ZZ/np.abs(ZZ).max()+1)/2), rcount=90, ccount=160,
                    linewidth=0, antialiased=False, alpha=.96)
    for n, l, zz in zip(order, lev, Z):
        ax.plot(tau, 0*tau + l, zz + .02, color=INK if n == INF else col[n], lw=2.4 if n == INF else .9)
    ax.set(xlabel="fraction of period  t/T", ylabel="1/n", zlabel="z"); ax.view_init(32, -58)
    for a in (ax.xaxis, ax.yaxis, ax.zaxis): a.set_pane_color((.07, .09, .16, 1))
    fig.text(.03, .875, "Yau ODE solution z(t; n), from t₀ = T/4; white edge is n = ∞", fontsize=13)
    # B: collapse
    ax = fig.add_axes([.485, .47, .235, .385]); g = np.linspace(-1.05, 1.05, 300); G = np.meshgrid(g*1.09, g)
    ax.pcolormesh(*G, .38*np.exp(-G[0]**2 - 2*G[1]**2), cmap=AURORA, vmin=0, vmax=1, shading='gouraud')
    ax.set_aspect('equal')
    for n in fin:
        ax.plot(*full(S[n]), color=col[n], lw=1.5, label=f"n = {n}" if n in (2, 3, 5, 10, 100) else None)
    ax.plot(*full(L), color=INK, lw=2.2, ls=(0, (5, 3)), label="n = ∞")
    ax.set(xlabel="ρ = √n (r − π/2)", ylabel="φ = √n (θ − π/4)", title="Profiles collapse onto the limit curve")
    ax.legend(loc="upper right", fontsize=10)
    # C: hill
    ax = fig.add_axes([.735, .43, .235, .43], projection="3d"); ax.set_facecolor(BG)
    g = np.linspace(-1.7, 1.7, 140); G = np.meshgrid(g, g); H = np.exp(-G[0]**2 - 2*G[1]**2)
    ax.plot_surface(*G, H, cmap=AURORA, rcount=140, ccount=140, linewidth=0, alpha=.8, antialiased=False)
    X, Y = full(L); ax.plot(X, Y, np.exp(-X**2-2*Y**2) + .03, color="#5ff0ff", lw=3, zorder=10)
    ax.set(xlabel="ρ", ylabel="φ"); ax.view_init(64, -55); ax.set_zticks([0, .5, 1])
    for a in (ax.xaxis, ax.yaxis, ax.zaxis): a.set_pane_color((.07, .09, .16, 1))
    fig.text(.745, .875, "Limit geodesic on the weight exp(−ρ²−2φ²)", fontsize=13)
    # D: barrier
    ax = fig.add_axes([.05, .075, .27, .27])
    for n in fin: ax.plot(S[n]["u"], S[n]["rat"], color=col[n], lw=1.6, label=f"n = {n}" if n in (2, 3, 5, 10, 100) else None)
    ax.plot(L["u"], L["rat"], color=INK, ls=(0, (5, 3)), label="n = ∞"); ax.axhline(1, color=CAT[1])
    ax.text(.02, 1.06, "needed: ratio ≥ 1", color=MUTED, fontsize=10)
    ax.set(xlabel="position along the quarter arc", ylabel="−Lψ / ((2n−1) ψ)", ylim=(.8, None),
           title="Barrier ψ = π/4 − θ beats 2n−1 everywhere"); ax.legend(ncol=2, fontsize=9.5); ax.grid(alpha=.5)
    # E: spectrum
    ax = fig.add_axes([.385, .075, .27, .27]); N = np.array(fin, float)
    ax.semilogx(N, [S[n]["DN"] for n in fin], "o-", color=CAT[0], label="lowest θ-odd eigenvalue / n")
    nn = np.geomspace(2, 1000, 200); ax.plot(nn, 4-4/nn, "--", color=CAT[2], label="proved lower bound 4 − 4/n")
    ax.plot(nn, 2-1/nn, color=CAT[1], label="Yau value 2 − 1/n"); ax.axhline(4, color=MUTED, lw=.8, ls=":")
    ax.set(xlabel="n", ylabel="eigenvalue / n", title="The competing mode never reaches the Yau value", ylim=(1, 6.2))
    ax.legend(fontsize=10, loc="upper right"); ax.grid(alpha=.5)
    # F: asymptotics
    ax = fig.add_axes([.72, .075, .265, .27]); b = [n for n in fin if n >= 5]
    h = np.linspace(0, .2, 100); ax.plot(h, np.polyval(c[::-1], h), color=CAT[3], label="cubic fit in 1/n, n ≥ 20")
    ax.plot([1/n for n in b], [S[n]["zp"] for n in b], "o", color=CAT[0], label="shooting")
    ax.plot(0, L["zp"], "*", ms=16, color=CAT[4], label=f"limit ODE: {L['zp']:.6f}", clip_on=False, zorder=5)
    ax.set(xticks=[0, .05, .1, .15, .2], xlabel="1/n", ylabel="z′(T) / √n", title="Rescaled Yau criterion"); ax.legend(fontsize=10); ax.grid(alpha=.5)
    save(fig, os.path.join(HERE, "figure.png"))


if __name__ == "__main__":
    main()
