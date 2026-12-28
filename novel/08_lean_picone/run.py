"""Numerical tests of YauFirstEigenvalue/Spectral/PiconeOddSector.lean plus the figure."""
import json, pathlib, sys
import numpy as np
from numpy.linalg import eigh
HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
rng = np.random.default_rng(8)
lap = lambda w: np.diag(w.sum(1)) - w
energy = lambda w, f: 0.5 * np.sum(w * (f[:, None] - f[None]) ** 2)


# ---------- 1. Clifford torus grid: x = (cos a, sin a, cos b, sin b)/sqrt2, metric (da^2+db^2)/2
def clifford(N):
    """N x N grid, N % 4 == 0; unit weights are the exact 5-point FD weights, mass h^2/2."""
    h = 2 * np.pi / N
    idx = np.arange(N * N).reshape(N, N)
    w = np.zeros((N * N, N * N))
    for ax in (0, 1):
        j = np.roll(idx, -1, ax)
        w[idx, j] = w[j, idx] = 1.0
    sig = idx[(N // 2 - np.arange(N)) % N].ravel()          # a -> pi - a, i.e. x1 -> -x1
    a = h * np.arange(N)
    return h, w, h * h / 2, sig, np.repeat(np.cos(a), N), np.tile(np.cos(a), N)


def sector(L, sig, sign):
    """Orthonormal basis of the sigma-even (+1) / odd (-1) sector."""
    n = len(sig); cols = []
    for i in range(n):
        j = sig[i]
        if j == i and sign > 0:
            v = np.zeros(n); v[i] = 1; cols.append(v)
        elif i < j:
            v = np.zeros(n); v[i], v[j] = 2 ** -.5, sign * 2 ** -.5; cols.append(v)
    return np.array(cols).T


def check_hyp(w, m, c, sig, phi, tol=1e-9):
    """Every field of IsMirrorGroundState. Zeros and signs of phi are exact, not thresholded:
    a localised ground state is genuinely positive at 1e-11."""
    n = len(sig); s = np.outer(np.sign(phi), np.sign(phi)) > 0
    np.fill_diagonal(s, False)
    return dict(invol=bool((sig[sig] == np.arange(n)).all()),
                w_inv=bool(np.allclose(w[np.ix_(sig, sig)], w)), m_inv=bool(np.allclose(m[sig], m)),
                odd=bool(np.allclose(phi[sig], -phi)),
                zero_fixed=bool((sig[phi == 0] == np.where(phi == 0)[0]).all()),
                dom=bool((w[:, sig][s] <= w[s] + tol).all()),
                super=bool((c * m * phi**2 <= phi * (lap(w) @ phi) + tol).all()))


res = {"clifford": []}
for N in (8, 12, 16, 24, 32):
    h, w, m, sig, phi, _ = clifford(N)
    c = (2 - 2 * np.cos(h)) / m
    L = lap(w) / m
    odd, even = [eigh(B.T @ L @ B)[0] for B in (sector(L, sig, -1), sector(L, sig, 1))]
    hyp = check_hyp(w, np.full(N * N, m), c, sig, np.where(np.abs(phi) < 1e-12, 0, phi))
    res["clifford"].append(dict(N=N, c_h=c, odd_min=odd[0], even_first3=even[:3].tolist(),
                                err_to_2=2 - c, hypotheses=hyp))
    if N == 32:
        spec = (odd[:60], even[:60], c)
errs = [r["err_to_2"] for r in res["clifford"]]
Ns = [r["N"] for r in res["clifford"]]
res["order"] = float(np.log(errs[-2] / errs[-1]) / np.log(Ns[-1] / Ns[-2]))


# ---------- 2. random mirror graphs WITH edges across the mirror
def mirror_graph(k, s, kernel=True):
    """k points on one side of S^3, their mirror images, Gaussian weights (automatically dominated
    since |x - Ry|^2 - |x - y|^2 = 4 x1 y1 > 0), random invariant masses."""
    p = rng.normal(size=(k, 4)); p[:, 0] = np.abs(p[:, 0]); p /= np.linalg.norm(p, axis=1)[:, None]
    q = p * [-1, 1, 1, 1]; X = np.vstack([p, q]); sig = np.r_[k:2 * k, :k]
    w = np.exp(-((X[:, None] - X[None]) ** 2).sum(-1) / s); np.fill_diagonal(w, 0)
    r = rng.uniform(.3, 3, k); return w, np.r_[r, r], sig


scatter, viol, hyp_ok = [], 0, True
for t in range(400):
    k = int(rng.integers(3, 25)); w, m, sig = mirror_graph(k, 10 ** rng.uniform(-1.3, .5))
    pos = rng.uniform(.5, 1.5, k)                  # an arbitrary positive phi, then its Barta constant
    if t % 2:                                      # or the true odd ground state (sharp case)
        R = (lap(w)[:k, :k] - lap(w)[:k, k:]) / np.sqrt(np.outer(m[:k], m[:k]))
        pos = np.abs(eigh(R)[1][:, 0]) / np.sqrt(m[:k])
    phi = np.r_[pos, -pos]; c = float(np.min((lap(w) @ phi)[:k] / (m[:k] * pos)))
    hyp_ok &= all(check_hyp(w, m, c, sig, phi).values())
    R = (lap(w)[:k, :k] - lap(w)[:k, k:]) / np.sqrt(np.outer(m[:k], m[:k]))
    mu = eigh(R)[0][0]
    for _ in range(5):
        g = rng.normal(size=k) if _ else pos * (1 + .2 * rng.normal(size=k))
        f = np.r_[g, -g]; q = energy(w, f) / np.sum(m * f * f)
        viol += q < c - 1e-9 * max(1, abs(c)); scatter.append((c, q, t % 2))
    viol += mu < c - 1e-9 * max(1, abs(c))
res["random_mirror_graphs"] = dict(graphs=400, tests=2400, hypotheses_all_hold=bool(hyp_ok),
                                   violations=int(viol))

# ---------- 3. dropping positivity: phi = SECOND Dirichlet eigenvector (changes sign inside)
r_pos, r_neg = [], []
for t in range(400):
    k = int(rng.integers(5, 25)); w, m, _ = mirror_graph(k, 10 ** rng.uniform(-1, .5))
    D = 1 / np.sqrt(m[:k]); R = lap(w)[:k, :k] * np.outer(D, D)     # Dirichlet on the other half
    mu, U = eigh(R)
    f = np.r_[np.abs(U[:, 0]) * D, np.zeros(k)]                     # admissible test function
    q = energy(w, f) / np.sum(m * f * f)
    r_pos.append(q / mu[0]); r_neg.append(q / mu[1])
res["dirichlet_positive_phi"] = dict(min_ratio=min(r_pos), violations=int(np.sum(np.array(r_pos) < 1 - 1e-9)))
res["dirichlet_signchanging_phi"] = dict(violations=int(np.sum(np.array(r_neg) < 1 - 1e-9)), of=400,
                                         median_ratio=float(np.median(r_neg)))
h, w, m, sig, p1, p2 = clifford(16)
z = p1 * p2; c4 = 2 * (2 - 2 * np.cos(h)) / m
res["clifford_drop_zero_fixed"] = dict(phi="x1*x3", c=c4, energy_of_x1=energy(w, p1) / np.sum(m * p1**2),
    hypotheses=check_hyp(w, np.full(256, m), c4, sig, np.where(np.abs(z) < 1e-12, 0, z)))

# ---------- 4. domination is sharp: 4 points a,b,sa,sb; w(a,b)=1, w(a,sb)=K, phi=(1,1,-1,-1)
Ks = np.linspace(0, 3, 121); four = []
for K in Ks:
    w = np.array([[0, 1, 0, K], [1, 0, K, 0], [0, K, 0, 1], [K, 0, 1, 0.]])
    phi, f = np.array([1, 1, -1, -1.]), np.array([1, -1, -1, 1.])
    four.append(((lap(w) @ phi)[0], energy(w, f) / 4))
four = np.array(four)
res["domination_threshold"] = dict(barta_constant="2K", odd_competitor="2",
    first_violation_K=float(Ks[np.argmax(four[:, 1] < four[:, 0] - 1e-12)]), fit_err=float(
    np.abs(four - np.c_[2 * Ks, 2 + 0 * Ks]).max()))

# ---------- 5. sum of edge deficits = E(f) - c sum m f^2 on the torus graph
N = 48; h = 2 * np.pi / N; m = h * h / 2; A = h * np.arange(N)
a, b = np.meshgrid(A, A, indexing="ij")
P = np.cos(a); P[np.abs(P) < 1e-12] = 0
F = P * (1 + .8 * np.cos(2 * b) * np.sin(a) + .6 * np.sin(3 * b) + .5 * np.cos(2 * a) * np.cos(b))


def deficit(ax):
    f2, p2 = np.roll(F, -1, ax), np.roll(P, -1, ax)
    qt = lambda u, v: np.divide(u * u, v, out=np.zeros_like(u), where=v != 0)
    return (F - f2) ** 2 - (P - p2) * (qt(F, P) - qt(f2, p2))


d0, d1 = deficit(0), deficit(1)
E = np.sum((F - np.roll(F, -1, 0)) ** 2 + (F - np.roll(F, -1, 1)) ** 2)
c = (2 - 2 * np.cos(h)) / m
res["deficit_identity"] = dict(N=N, min_edge=float(min(d0.min(), d1.min())), sum=float(d0.sum() + d1.sum()),
                               energy_minus_c_mass=float(E - c * m * np.sum(F * F)), rayleigh=float(E / (m * np.sum(F * F))), c_h=c)
(HERE / "results.json").write_text(json.dumps(res, indent=1)); print(json.dumps(res, indent=1))

# ================= figure =================
from style4k import *
from matplotlib.colors import Normalize, PowerNorm
from matplotlib.cm import ScalarMappable
from mpl_toolkits.mplot3d.art3d import Poly3DCollection
fig = figure("Picone's inequality on a mirror-split Clifford torus graph",
             "Discrete model, kernel-checked in Lean: a mirror-odd function has energy at least c · mass, "
             "so eigenfunctions below c are mirror-even. The even sector is untouched.")
dn = PowerNorm(.4, 0, max(d0.max(), d1.max())); pn = Normalize(-1, 1)


def surf(a, b, side):
    x = np.stack([np.cos(a), np.sin(a), np.cos(b), np.sin(b)], -1) / 2 ** .5
    y = x[..., [0, 1, 2]] / (1 - x[..., 3:]); y[..., 0] += side * .42
    return y


ax = fig.add_axes([.0, .07, .55, .8], projection="3d", computed_zorder=False); ax.set_facecolor(BG)
u = .17
for side, zo in ((-1, 1), (1, 3)):
    polys, cols = [], []
    for i in range(N):
        if np.sign(np.cos(A[i] + h / 2)) != side: continue
        for j in range(N):
            a0, b0 = A[i], A[j]; a1, b1 = a0 + h, b0 + h; e = u * h
            O = [(a0, b0), (a1, b0), (a1, b1), (a0, b1)]
            I = [(a0 + e, b0 + e), (a1 - e, b0 + e), (a1 - e, b1 - e), (a0 + e, b1 - e)]
            i1, j1 = (i + 1) % N, (j + 1) % N
            polys.append(I); cols.append(POLAR(pn(np.mean(P[[i, i1, i1, i], [j, j, j1, j1]]))))
            for k, d in enumerate((d0[i, j], d1[i1, j], d0[i, j1], d1[i, j])):
                polys.append([O[k], O[(k + 1) % 4], I[(k + 1) % 4], I[k]]); cols.append(AURORA(dn(d)))
    q = np.array(polys); xyz = surf(q[..., 0], q[..., 1], side)
    nrm = np.cross(xyz[:, 1] - xyz[:, 0], xyz[:, 3] - xyz[:, 0]); nrm /= np.linalg.norm(nrm, axis=1)[:, None]
    sh = .62 + .38 * np.abs(nrm @ np.array([.45, -.5, .74])); cols = np.array(cols); cols[:, :3] *= sh[:, None]
    ax.add_collection3d(Poly3DCollection(xyz, facecolors=cols, edgecolors=cols, linewidths=.15, zorder=zo, clip_on=False))
t = np.linspace(0, 2 * np.pi, 120)
ax.add_collection3d(Poly3DCollection([np.c_[0 * t, 2.6 * np.cos(t), 2.05 * np.sin(t)]], facecolors=[(.6, .53, .94, .20)],
                                     edgecolors=[(.8, .76, 1, .9)], linewidths=1.6, zorder=2, clip_on=False))
ax.view_init(24, -38); ax.set_xlim(-2.1, 2.1); ax.set_ylim(-2.1, 2.1); ax.set_zlim(-2.1, 2.1)
ax.set_box_aspect((1, 1, 1), zoom=1.35); ax.set_axis_off()
fig.text(.03, .872, "Stereographic image of the 48 × 48 graph, halves pulled apart along the mirror x₁ = 0",
         fontsize=13, color=INK)
for x0, cm, nn, lab in ((.05, POLAR, pn, "cells: ground state φ = √2 x₁"),
                        (.30, AURORA, dn, "edges: Picone deficit for one odd f")):
    cb = fig.colorbar(ScalarMappable(nn, cm), cax=fig.add_axes([x0, .075, .2, .014]), orientation="horizontal")
    cb.set_label(lab); cb.outline.set_visible(False)
    if cm is AURORA: cb.set_ticks([0, .002, .01, .03, .06, .09]); cb.ax.minorticks_off(); cb.ax.xaxis.set_major_formatter("{x:.3g}")

G = lambda c, r: fig.add_axes([(.605, .82)[c], (.655, .365, .075)[r], .163, .158])
ax = G(0, 0); im = ax.pcolormesh(np.degrees(A), np.degrees(A), (d0 + d1).T, cmap=AURORA, norm=dn, shading="auto", rasterized=True)
for v in (90, 270): ax.axvline(v, color=CAT[6], lw=1.5, ls="--")
ax.set(title="Deficit on the flat torus\n(dashed: mirror)", xlabel="θ (degrees)", ylabel="ψ (degrees)", xticks=[0, 90, 180, 270], yticks=[0, 90, 180, 270])
ax = G(1, 0); o, e, cc = spec
ax.plot(range(1, 61), e, ".", color=CAT[1], ms=5, label="even"); ax.plot(range(1, 61), o, ".", color=CAT[0], ms=5, label="odd")
ax.axhline(cc, color=INK, lw=1, ls="--"); ax.text(60, cc + 1.2, f"c = {cc:.4f}", ha="right", va="bottom", fontsize=10)
ax.set(title="Torus spectrum by sector\n(32 × 32)", xlabel="index in sector", ylabel="eigenvalue"); ax.legend(loc="upper left", handletextpad=.1)
s = np.array(scatter); s = s[s[:, 0] > 0]
ax = G(0, 1)
for k, n in ((0, "any positive φ"), (1, "ground state φ")):
    ax.loglog(*s[s[:, 2] == k][:, :2].T, ".", ms=2.5, color=CAT[2 + k], alpha=.7, label=n)
l = [s[:, 0].min(), s[:, 0].max()]; ax.plot(l, l, color=INK, lw=1, ls="--")
ax.set(title="Random mirror graphs:\nall odd f on or above c", xlabel="constant c from φ", ylabel="energy / mass of f")
ax.legend(loc="lower right", markerscale=4, handletextpad=.1, fontsize=9)
ax = G(1, 1); ax.loglog(Ns, errs, "o-", color=CAT[2], label="2 − c(N)")
ax.loglog(Ns, errs[0] * (Ns[0] / np.array(Ns)) ** 2, "--", color=MUTED, lw=1, label="slope −2")
ax.set(title="Grid constant converges\nto n = 2", xlabel="grid size N", ylabel="error"); ax.set_xticks(Ns, Ns); ax.minorticks_off(); ax.legend()
ax = G(0, 2); ax.plot(Ks, four[:, 0], color=CAT[1], label="c from φ (= 2K)"); ax.plot(Ks, four[:, 1], color=CAT[0], label="odd competitor f")
ax.axvspan(1, 3, color=CAT[4], alpha=.13, lw=0); ax.text(2.95, .3, "domination fails", ha="right", color=INK, fontsize=9.5)
ax.set(title="Domination is sharp\n(4-point graph)", xlabel="cross-mirror weight K", ylabel="energy / mass", xlim=(0, 3), ylim=(0, 6.2)); ax.legend(fontsize=9, loc="upper left")
ax = G(1, 2); bins = np.linspace(0, 1.1, 45)
ax.hist(r_neg, bins, color=CAT[4], label="φ changes sign"); ax.hist(r_pos, bins, color=CAT[5], label="φ > 0")
ax.set_yscale("log"); ax.axvline(1, color=INK, lw=1, ls="--")
ax.set(title="Without positivity\nthe bound fails", xlabel="(energy / mass of f) / c", ylabel="graphs", ylim=(.7, 3000)); ax.legend(fontsize=9, loc="upper left")
save(fig, HERE / "figure.png")
