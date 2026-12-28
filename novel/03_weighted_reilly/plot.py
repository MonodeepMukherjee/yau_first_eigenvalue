"""Figure for route 03; called by run.py with mode, best, cert, OUT."""
import os, sys
import numpy as np
sys.path.insert(0, os.path.dirname(HERE_ := os.path.dirname(os.path.abspath(__file__))))
from style4k import *
from matplotlib.colors import Normalize, PowerNorm
from matplotlib.cm import ScalarMappable

fig = figure("The lost factor 2 in Choi–Wang, and a barrier for weighted Reilly",
             "Solid Clifford torus in S³ (stereographic view), harmonic extension f = F(t) cos 2α cos β, with the exact Reilly budget "
             "and the certified bounds")
q = mode(1, 1, 2, 1); ts, (Fs, Fps) = q["sol"]; t0 = q["t0"]
ts = np.r_[0, ts]; Fs = np.r_[0, Fs]; Fps = np.r_[Fps[0], Fps]

def fields(t, a, b):
    F, Fp = np.interp(t, ts, Fs), np.interp(t, ts, Fps)
    C, S, T = np.cos(t), np.maximum(np.sin(t), 1e-3), np.maximum(np.tan(t), 1e-3)
    A, A1, A2, B, B1, B2 = np.cos(2*a), -2*np.sin(2*a), -4*np.cos(2*a), np.cos(b), -np.sin(b), -np.cos(b)
    Fpp = -(1/T - T)*Fp + (4/C**2 + 1/S**2)*F
    H = ((Fpp*A*B)**2 + 2*((Fp+F*T)/C*A1*B)**2 + 2*((Fp/S - F/(S*T))*A*B1)**2
         + (F*A2*B/C**2 - T*Fp*A*B)**2 + (F*A*B2/S**2 + Fp/T*A*B)**2 + 2*(F*A1*B1/(C*S))**2)
    return F*A*B, H

def xyz(t, a, b):
    d = 1 - np.sin(t)*np.sin(b)
    return np.cos(t)*np.cos(a)/d, np.cos(t)*np.sin(a)/d, np.sin(t)*np.cos(b)/d

g = np.linspace(1e-2, t0, 60); aa = np.linspace(0, np.pi, 200)
hm = max(fields(*np.meshgrid(g, aa), z)[1].max() for z in (0, .5, 1, 1.57))
HN = PowerNorm(.5, 0, hm); FN = Normalize(-1, 1); 
def lit(col, X, Y, Z):
    a = np.stack(np.gradient(np.stack([X, Y, Z], -1), axis=0)); b = np.stack(np.gradient(np.stack([X, Y, Z], -1), axis=1))
    N = np.cross(a, b); N /= np.linalg.norm(N, axis=-1, keepdims=True) + 1e-12
    s = np.abs(N @ (np.array([.3, -.55, .78]))); return np.clip(col[..., :3]*(.5+.55*s[..., None]) + .12*s[..., None]**12, 0, 1)

A0, A1 = np.radians(-10), np.radians(250)

def draw(ax, shell, field, zoom):
    a, b = np.meshgrid(np.linspace(A0, A1, 260), np.linspace(0, 2*np.pi, 150))
    X, Y, Z = xyz(shell, a, b); f, H = fields(shell, a, b)
    col = POLAR(FN(f)) if field == "f" else AURORA(HN(H))
    ax.plot_surface(X, Y, Z, facecolors=lit(col, X, Y, Z),
                    rcount=150, ccount=260, linewidth=0, antialiased=False, shade=False)
    for ae in (A0, A1):
        r, b = np.meshgrid(np.linspace(1e-2, t0, 60), np.linspace(0, 2*np.pi, 150))
        ax.plot_surface(*xyz(r, ae, b), facecolors=AURORA(HN(fields(r, ae, b)[1])), rcount=150, ccount=60,
                        linewidth=0, antialiased=False, shade=False)
        bb = np.linspace(0, 2*np.pi, 200); ax.plot(*xyz(t0, ae, bb), color=INK, lw=.8)
    ax.set_box_aspect((1, 1, .55), zoom=zoom); ax.set_axis_off()
    ax.set_xlim(-2, 2); ax.set_ylim(-2, 2); ax.set_zlim(-1.1, 1.1); ax.view_init(34, -62)

ax = fig.add_axes([-.08, .33, .60, .60], projection="3d"); ax.patch.set_alpha(0); draw(ax, t0, "f", 1.12)
fig.text(.03, .875, "Extension field f on the boundary torus; cut faces show |∇²f|²", fontsize=13)
ax = fig.add_axes([.38, .42, .38, .50], projection="3d"); ax.patch.set_alpha(0); draw(ax, .62*t0, "H", 1.2)
fig.text(.45, .875, "Hessian energy density on an inner shell (t = 0.62 t₀)", fontsize=13)
for x, cm, nm, lab in [(.05, POLAR, FN, "f"), (.26, AURORA, HN, "|∇²f|²  (square-root colour scale)")]:
    c = fig.add_axes([x, .385, .16, .012]); cb = fig.colorbar(ScalarMappable(nm, cm), cax=c, orientation="horizontal")
    cb.set_label(lab, fontsize=10.5); cb.set_ticks([-1, 0, 1] if lab == "f" else [0, 50, 100, 200]); cb.outline.set_visible(False)

# budget
ax = fig.add_axes([.045, .08, .365, .225]); B = OUT["budget"]; x = np.arange(len(B)); w = .38
for s, off in ((0, -.2), (1, .2)):
    n2 = np.array([b["two_lam"] for b in B]); R = np.array([b["n"] for b in B])/n2
    H = np.array([b["one_side"][s]["hess"] for b in B])/n2; h = np.array([b["one_side"][s]["h_term"] for b in B])/n2
    ax.bar(x+off, R, w, color=CAT[0], label="Ricci n (kept)" if s == 0 else None, edgecolor=PANEL)
    ax.bar(x+off, H, w, bottom=R, color=CAT[1], label="Hessian (dropped)" if s == 0 else None, edgecolor=PANEL)
    ax.bar(x+off, np.abs(h), w, bottom=np.where(h > 0, R+H, -np.abs(h)), color=CAT[2],
           label="second fund. form (side choice)" if s == 0 else None, edgecolor=PANEL)
ax.axhline(1, color=INK, lw=1); ax.set_ylim(-1.15, 2.75); ax.set_yticks([-1, 0, 1, 2])
ax.set_xticks(x, ["%d,%d\n(%d,%d)" % (b["k"], b["l"], b["a"], b["b"]) for b in B], fontsize=9.5)
ax.set_xlabel("k,l of Sᵏ×Sˡ and mode (a,b); left bar: tube around Sᵏ, right bar: tube around Sˡ", fontsize=10)
ax.set_ylabel("share of 2λ∫|∇f|²"); ax.set_title("Loss budget per mode, harmonic extension", loc="left")
ax.legend(loc="upper left", ncol=3, fontsize=9.3, columnspacing=1.2)

# landscape
ax = fig.add_axes([.475, .08, .225, .315]); C, Rm = np.meshgrid(np.linspace(0, 1, 400), np.linspace(0, 1, 400))
with np.errstate(all="ignore"): Z = np.where(C*Rm < 1, .5*(1-C*C*Rm)/(1-C*Rm), np.nan)
im = ax.pcolormesh(C, Rm, Z, cmap=AURORA, vmin=.5, vmax=1, shading="auto", rasterized=True)
cs = ax.contour(C, Rm, Z, [.51, .55, .6, .7, .8, .9], colors=INK, linewidths=.7); ax.clabel(cs, cs.levels[:-1], fontsize=9)
r = np.linspace(1e-4, 1-1e-9, 300); ax.plot((1-np.sqrt(1-r))/r, r, color=INK, lw=2.4, ls="--", label="best c for given ρ")
for i, (nm, row) in enumerate(OUT["c_family"].items()):
    if nm in ("S1xS1 (1,0)", "S1xS1 (1,1)", "S1xS4 (1,0)"):
        ax.plot([v[0] for v in row], [v[1] for v in row], color=[CAT[5], CAT[2], CAT[0]][i % 3 if i < 2 else 2], lw=2.4, label=nm.replace("x", "×"))
ax.set_xlabel("c/(n+1) in Δf = −c f"); ax.set_ylabel("(n+1)ρ,  ρ = ∫f² / ∫|∇f|²"); ax.set_ylim(0, 1)
ax.set_title("Certified λ₁/n as a function of (c, ρ)", loc="left"); ax.legend(loc="lower right", fontsize=8.5, labelcolor=INK, frameon=True, facecolor=BG, edgecolor=GRID, framealpha=.85)
cb = fig.colorbar(im, ax=ax, pad=.02); cb.outline.set_visible(False)

# optimum over c, versus rho
ax = fig.add_axes([.775, .53, .205, .31]); ax.plot(r, best(1, r/2), color=CAT[3], lw=3, label="best c")
ax.plot(r, cert(1, 1., r/2), color=CAT[6], label="c = (n+1)/2"); ax.plot(r, .5+0*r, color=CAT[0], label="harmonic, c = 0")
ax.set_ylim(.45, 1.02); ax.set_xlabel("(n+1)ρ (extra geometric input)"); ax.set_ylabel("certified λ₁/n"); ax.grid(alpha=.5)
ax.set_title("A lower bound on ρ buys a gain", loc="left"); ax.legend(loc="upper left", fontsize=10.5)

# LP
ax = fig.add_axes([.775, .08, .205, .345]); L = OUT["lp"]; z = L["lam_over_n"]
for i, nm in enumerate(a for a in L if a[0] in "hS"):
    for d, st in (("4", ":"), ("8", "-")):
        v = [np.nan if a[0] is None else a[0] for a in L[nm][d]]
        ax.plot(z, v, st, color=CAT[i], marker="o", ms=5, label=nm.replace("x", "×") if d == "8" else None)
ax.plot([], [], ":", color=MUTED, label="degree 4 (solid: degree 8)")
ax.axvline(.5, color=MUTED, lw=1); ax.axhline(0, color=INK, lw=1); ax.set_yscale("symlog", linthresh=.01); ax.grid(alpha=.5)
ax.set_xlabel("trial λ/n  (vertical line: Choi–Wang n/2)"); ax.set_ylabel("least violation s  (s ≤ 0 excludes λ)")
ax.set_title("Best V, W, X by degree", loc="left"); ax.legend(loc="lower right", fontsize=9)
save(fig, os.path.join(HERE_, "figure.png"))
