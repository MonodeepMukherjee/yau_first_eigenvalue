"""figure.png from the objects handed over by run.py."""
import os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE); sys.path.insert(0, os.path.dirname(HERE))
from style4k import *
from model import *
from matplotlib.colors import Normalize, SymLogNorm
from matplotlib.cm import ScalarMappable
from mpl_toolkits.mplot3d.art3d import Poly3DCollection

fig = figure("Neck doublings: minimality tunes the antisymmetric mode to exactly 2",
             "Singular-limit model of two sheets over the equator of S\u00b3. The sheet height is itself the eigenfunction; "
             "only necks thinner than minimality allows go below 2.")

# ---- hero: octahedral doubling, cut open through three necks ----
P, o, t, l = SOL["platonic 6"]
X, T, bd = mesh(P, [lambda a, r=r: r+0*a for r in t], 60000, 128)
A = np.arccos(np.clip(X@P.T, -1, 1))
h = phi(X, P, t, l)
i = A.argmin(1)
step = .6*np.minimum(np.sqrt(4*np.pi/60000), 2*np.pi*A.min(1)/128)      # snap to the cut planes
X = np.where(np.abs(X) < step[:, None], 0, X); X /= np.linalg.norm(X, axis=1)[:, None]
A = np.arccos(np.clip(X@P.T, -1, 1)); h = phi(X, P, t, l); r = A[np.arange(len(X)), i]; ti = t[i]
h += ti*(np.arccosh(np.maximum(r/ti, 1)) - np.log(2*r/ti))      # log end -> true catenoid
h[bd] = 0
print("hero min height", h[~bd].min(), "max", h.max())
C = X[T].mean(1)
keep = ~((C[:, 0] > 0) & (C[:, 1] < 0) & (C[:, 2] > 0))
T, C = T[keep], C[keep]
ar = np.linalg.norm(np.cross(X[T[:, 1]]-X[T[:, 0]], X[T[:, 2]]-X[T[:, 0]]), axis=1)
T, C = T[ar > 1e-12], C[ar > 1e-12]                      # triangles collapsed by snapping
EX = .27/h.max()
light = np.array([.75, -.35, .8]); light /= np.linalg.norm(light)
ax = fig.add_axes([-.03, .09, .52, .76], projection="3d", computed_zorder=False); ax.set_facecolor(BG)
pol, col = [], []
for s in (1, -1):
    V = X*(1 + s*EX*h)[:, None]
    q = V[T]
    n = np.cross(q[:, 1]-q[:, 0], q[:, 2]-q[:, 0]); n /= np.linalg.norm(n, axis=1)[:, None]
    n *= np.sign((n*C).sum(1))[:, None]*s
    c = POLAR(.5 + .5*s*h[T].mean(1)/h.max())
    d = n@light
    sh = .55 + .45*np.abs(d) if s < 0 else .5 + .5*np.clip(d, 0, 1) + .12*np.clip(-d, 0, 1)
    c[:, :3] = np.clip(c[:, :3]*sh[:, None] + .35*np.clip(d, 0, 1)[:, None]**30, 0, 1)
    pol.append(q); col.append(c)
pol, col = np.concatenate(pol), np.concatenate(col)
ax.add_collection3d(Poly3DCollection(pol, facecolors=col, edgecolors=col, linewidths=.12))
ax.view_init(27, -40); L = .98
ax.set_xlim(-L, L); ax.set_ylim(-L, L); ax.set_zlim(-L, L); ax.set_box_aspect((1, 1, 1), zoom=1.2); ax.set_axis_off()
fig.text(.03, .872, "Six necks at the octahedron's vertices, one octant removed", fontsize=14)
fig.text(.03, .848, f"Neck radius {t[0]:.3f} from matching; sheet height drawn at {EX:.2f} times its model value", fontsize=11, color=MUTED)
cb = fig.colorbar(ScalarMappable(Normalize(-1, 1), POLAR), cax=fig.add_axes([.03, .075, .2, .014]), orientation="horizontal")
cb.set_label("antisymmetric mode (normalised height)"); cb.outline.set_visible(False)

# ---- mu against detuning ----
ax = fig.add_axes([.50, .53, .275, .32])
names = ["platonic 4", "platonic 6", "platonic 8", "platonic 12", "platonic 20", "poles + 2 rings 6"]
lab = ["tetrahedron, 4 necks", "octahedron, 6", "cube, 8", "icosahedron, 12", "dodecahedron, 20", "poles + 2 rings, 14"]
for k, (n, b) in enumerate(zip(names, lab)):
    y = np.array(CURV[n], float)
    ax.plot(S, y, color=CAT[k], label=b)
for n, k in (("platonic 6", 1), ("platonic 12", 3)):
    f = R["fem_detuned"][n]
    ax.plot([q["s"] for q in f], [q["richardson"] for q in f], "o", ms=8, mfc=BG, mec=CAT[k], mew=2,
            label="finite elements, " + ("octahedron" if k == 1 else "icosahedron"))
ax.axhline(2, color=MUTED, lw=1, ls="--"); ax.axvline(1, color=MUTED, lw=1, ls="--")
ax.plot([1], [2], "*", color=INK, ms=17, zorder=9)
ax.text(1.1, 1.62, "minimal", fontsize=10.5)
ax.set_xscale("log"); ax.set_ylim(0, 8); ax.set_xlim(.01, 4)
ax.set_xticks([.01, .1, 1], ["0.01", "0.1", "1"]); ax.grid(alpha=.6)
ax.set(title="Antisymmetric eigenvalue against neck size", xlabel="neck radius / radius forced by minimality", ylabel="eigenvalue \u03bc")
ax.legend(fontsize=9.5, loc="upper left")

# ---- eigenvalue branches of M(mu) ----
ax = fig.add_axes([.50, .09, .2, .31])
P, o, t, l = SOL["platonic 8"]
mus = np.linspace(.03, 1.985, 90)
E = np.array([np.linalg.eigvalsh(M(P, t, m)) for m in mus])
for j in range(8):
    ax.plot(mus, E[:, j], color=CAT[1] if j == 7 else CAT[0], lw=2.5 if j == 7 else 1.3,
            label={7: "top branch", 0: "other seven"}.get(j))
ax.axhline(0, color=INK, lw=1); ax.plot([2], [0], "*", color=INK, ms=14, clip_on=False, zorder=9)
ax.set_xlim(0, 2); ax.set_ylim(-8, 8); ax.grid(alpha=.6)
ax.set(title="Cube: no branch crosses\nzero before \u03bc = 2", xlabel="trial \u03bc", ylabel="eigenvalues of matching matrix")
ax.legend(fontsize=9.5, loc="upper right")

# ---- random scan ----
ax = fig.add_axes([.775, .09, .2, .31])
b = sc1[:, 2] < 2
ax.plot(sc1[b, 1], sc1[b, 2], "o", ms=4.5, color=CAT[4], label="free sizes, below 2")
ax.plot(sc1[~b, 1], sc1[~b, 2], "o", ms=4.5, color=CAT[2], label="free sizes, above 2")
if len(sc0): ax.plot(sc0[:, 1], sc0[:, 2], "*", ms=13, color=INK, label="matched sizes")
ax.axhline(2, color=MUTED, lw=1, ls="--"); ax.axvline(0, color=MUTED, lw=1, ls="--")
ax.set_ylim(0, 6); ax.grid(alpha=.6)
ax.set(title="Random neck positions:\nmatched ones all sit at 2", xlabel="mismatch: top eigenvalue at \u03bc = 2", ylabel="lowest eigenvalue \u03bc")
ax.legend(fontsize=9, loc="upper left", handletextpad=.1)

# ---- height field, unequal necks ----
ax = fig.add_axes([.80, .56, .185, .25], projection="mollweide")
P, o, t, l = SOL["poles + 2 rings 6"]
lo, la = np.meshgrid(np.linspace(-np.pi, np.pi, 721), np.linspace(-np.pi/2, np.pi/2, 361))
Y = np.stack([np.cos(la)*np.cos(lo), np.cos(la)*np.sin(lo), np.sin(la)], -1)
H = np.maximum(phi(Y.reshape(-1, 3), P, t, l).reshape(lo.shape), 0)/t.max()
im = ax.pcolormesh(lo, la, H, cmap=AURORA, shading="auto", rasterized=True)
ax.contour(lo, la, H, 9, colors=[INK], linewidths=.5, alpha=.6)
ax.set_xticks([]); ax.set_yticks([]); ax.spines["geo"].set_color(GRID)
ax.set_title("Sheet height over the equator,\npoles + 2 rings, 14 necks", pad=10)
cb = fig.colorbar(im, cax=fig.add_axes([.82, .565, .145, .012]), orientation="horizontal")
cb.set_label("height / largest neck radius"); cb.outline.set_visible(False)
save(fig, os.path.join(HERE, "figure.png"))
