import numpy as np, sympy as sp, os
from matplotlib.colors import Normalize, LogNorm
from style4k import *

def stereo(P): return P[..., :3]/(1 - P[..., 3:])

def draw(G):
    R, C, T31 = G["R"], G["C"], G["T31"]
    fg = figure("Two-point maximum principle on embedded minimal surfaces in S³",
                "If both touching balls have curvature ≤ κ, then λ₁ ≥ f(κ): f(1) ≈ %.3f, and f > 1 while κ² < %.2f; only genus ≤ 3 can live there"
                % (R["f_convergence_kappa1"][4000], R["kappa_star_squared"]))
    # hero
    ax = fg.add_axes([-.01, .09, .46, .75], projection="3d", computed_zorder=False); ax.set_facecolor(BG); ax.set_axis_off()
    u, lam = G["U"]["lam4: cos s cos t"]; key = "lam4: cos s cos tpsi=certificate"; s0, v = G["MAXP"][key]
    a = np.linspace(0, 2*np.pi, 181); X, Y = np.meshgrid(a, a); S = stereo(C.F(X, Y))
    ax.plot_surface(S[..., 0], S[..., 1], S[..., 2], facecolors=POLAR(Normalize(-1, 1)(u((X, Y)))), rstride=2, cstride=2,
                    alpha=.8, linewidth=0, shade=False, zorder=1)
    rng = np.random.default_rng(3); V = rng.uniform(0, 2*np.pi, (30000, 4))
    D = np.linalg.norm(C.F(V[:, 0], V[:, 1]) - C.F(V[:, 2], V[:, 3]), axis=1)
    q = (u(V[:, :2].T) - u(V[:, 2:].T))/G["ps"](D)/s0
    lo = np.where((q > 0) & (q < .85))[0][:110]; hi = np.where(q >= .85)[0][:90]; ids = np.r_[lo, hi]; ids = ids[np.argsort(q[ids])]
    t = np.linspace(0, 1, 24)[:, None]
    for i in ids:   # chord in R^4 pushed to S^3 (great-circle arc), then projected
        P, Q = C.F(V[i, 0], V[i, 1]), C.F(V[i, 2], V[i, 3]); c = P*(1-t) + Q*t; c /= np.linalg.norm(c, axis=1)[:, None]
        c = stereo(c)
        if np.abs(c).max() < 4: ax.plot(*c.T, color=AURORA(.15+.85*q[i]), lw=.5+1.5*q[i]**3, alpha=.35+.6*q[i]**2, zorder=2)
    ax.set_xlim(-2, 2); ax.set_ylim(-2, 2); ax.set_zlim(-1.6, 1.6); ax.set_box_aspect((4, 4, 3.2), zoom=1.12); ax.view_init(38, -58)
    fg.text(.03, .872, "Clifford torus, stereographic, coloured by u = cos s · cos t (λ = 4)", fontsize=13)
    fg.text(.03, .848, "200 sampled chords, coloured by the quotient (u(x) − u(y)) / (Cψ(d))", fontsize=11, color=MUTED)
    for x0, cm, n, lab in ((.04, POLAR, Normalize(-1, 1), "u on the surface"), (.25, AURORA, Normalize(0, 1), "chord quotient / supremum")):
        cx = fg.add_axes([x0, .075, .17, .014]); cb = fg.colorbar(plt.cm.ScalarMappable(n, cm), cax=cx, orientation="horizontal")
        cb.outline.set_visible(False); cb.set_label(lab, color=MUTED)
    # f(kappa)
    ax = fg.add_axes([.5, .56, .215, .285]); K, F = G["K2"], G["FK"]
    ax.fill_between(K, 1, F, where=F > 1, color=CAT[2], alpha=.25, lw=0)
    ax.plot(K, F, color=CAT[2], lw=3, label="f(κ), concave ψ"); ax.plot(K, 2-K, color=CAT[1], label="2 − κ², ψ = d")
    ax.axhline(1, color=MUTED, ls="--", lw=1.3, label="Choi–Wang bound 1")
    for g in (2, 3, 4):
        k = R["genus_floor_kappa2"][g]; ax.axvline(k, color=CAT[6], lw=1, ls=":"); ax.text(k+.03, 1.93, "g=%d" % g, color=INK, fontsize=9)
    c = [c for c in R["certificates"] if c["ok"]]
    ax.scatter([float(sp.Rational(x["kappa2"])) for x in c], [float(sp.Rational(x["lam"])) for x in c], s=60, color=CAT[3], edgecolor=BG, zorder=5, label="exact certificates")
    ax.set(xlim=(0, 3), ylim=(0, 2.05), xlabel="κ²", ylabel="lower bound for λ₁", title="What non-collapsing buys"); ax.legend(fontsize=9, loc="lower left"); ax.grid(alpha=.5)
    # mismatch
    ax = fg.add_axes([.765, .56, .215, .285])
    for n, col, lab in (("tau31", CAT[4], "Lawson τ₃,₁ (not embedded)"), ("clifford", CAT[0], "Clifford (κ = 1)")):
        _, m, d = G["NC"][n]; ax.scatter(d[::16], np.maximum(m[::16], 1e-3), s=1.6, color=col, alpha=.45, lw=0, rasterized=True); ax.scatter([], [], s=30, color=col, label=lab)
    ax.axhline(1, color=CAT[3], lw=2, label="proved bound κ, κ = 1")
    ax.set(yscale="log", xscale="log", ylim=(3e-3, 400), xlim=(1e-2, 2.05), xlabel="chord length d", ylabel="|Rν(x) − ν(y)| / d", title="Wrong-sign term: plane mismatch"); ax.legend(fontsize=9, loc="upper left"); ax.grid(alpha=.5)
    # Z landscape Clifford
    ax = fg.add_axes([.5, .1, .125, .34]); g = np.linspace(-np.pi, np.pi, 300); A, B = np.meshgrid(g, g)
    P = C.F(np.array(v[0]), np.array(v[1])); d = np.linalg.norm(C.F(v[0]+A, v[1]+B) - P, axis=-1)
    Z = u(v[:2]) - u((v[0]+A, v[1]+B)) - s0*G["ps"](d)
    im = ax.contourf(A, B, Z, 40, cmap=AURORA); ax.contour(A, B, Z, 12, colors=INK, linewidths=.35, alpha=.5)
    ax.set_title("Z ≤ 0 on Clifford", fontsize=12); ax.set(xlabel="s − s(x₀)", ylabel="t − t(x₀)", xticks=[-3, 0, 3], yticks=[-3, 0, 3]); cb = fg.colorbar(im, ax=ax, orientation="horizontal", pad=.17, aspect=18, ticks=[-2, -1, 0]); cb.outline.set_visible(False); cb.set_label("Z(x₀, y)", color=MUTED)
    # quotient landscape tau
    ax = fg.add_axes([.67, .1, .125, .34]); pr = R["tau31_double_point"]["pair"]; ut = G["utau"]
    P = T31.F(np.array(pr[0]), np.array(pr[1])); d = np.linalg.norm(T31.F(pr[2]+A, pr[3]+B) - P, axis=-1)
    r = np.abs(ut(np.array(pr[:2])) - ut((pr[2]+A, pr[3]+B)))/G["s0"]/np.maximum(d, 1e-9)
    im = ax.pcolormesh(A, B, np.clip(r, 1e-2, 1e2), norm=LogNorm(1e-2, 1e2), cmap=AURORA, rasterized=True)
    ax.set_title("Quotient blows up on τ₃,₁", fontsize=12); ax.set(xlabel="x − x(double pt)", ylabel="y − y(double pt)", xticks=[-3, 0, 3], yticks=[-3, 0, 3]); cb = fg.colorbar(im, ax=ax, orientation="horizontal", pad=.17, aspect=18); cb.outline.set_visible(False); cb.set_label("|u₁(x₀) − u₁(y)| / d", color=MUTED)
    # certificate slack
    ax = fg.add_axes([.85, .1, .13, .34]); x = np.linspace(.01, 2, 500)
    for i, k in enumerate(c):
        f = G["pw"](k); k2 = float(sp.Rational(k["kappa2"])); L = float(sp.Rational(k["lam"]))
        E1 = (2-k2)*x*f[1](x) - (4-x*x)*f[2](x); E2 = (2*x-2/x)*f[1](x) - (4-x*x)/2*f[2](x)
        ax.plot(x, np.maximum(E1, E2)/f[0](x) - L, color=CAT[i], label="κ² = %s:  λ₁ ≥ %s" % (k["kappa2"], k["lam"]))
    ax.axhline(0, color=MUTED, lw=1); ax.set(xlabel="chord length d", ylabel="slack in λ", title="Exact certificates"); ax.set_ylim(-.005, .12); ax.legend(fontsize=8.5, loc="upper left"); ax.grid(alpha=.5)
    save(fg, os.path.join(G["HERE"], "figure.png"))
