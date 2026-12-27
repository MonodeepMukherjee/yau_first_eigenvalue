"""8K renders and 3D models of the Jacobian attack.

Usage: render.py hero|modes|flow|ghost|charts|models

Pure numpy z-buffer renderer (no GPU, no extra dependency).  Output: visuals_jacobian/.
"""
import json
import struct
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402
from matplotlib.colors import LinearSegmentedColormap  # noqa: E402
from PIL import Image  # noqa: E402
from scipy.ndimage import gaussian_filter, zoom  # noqa: E402
from scipy.spatial import cKDTree  # noqa: E402

from core import ROOT, Mesh, doubled_sphere, lawson, stereo, subdivide, unit  # noqa: E402

VIS, RES = ROOT / "visuals_jacobian", ROOT / "results_jacobian"
W, H = 7680, 4320
INK, MUTED, BG = "#efefef", "#9c9c9c", "#191919"
SER = ["#338ced", "#e76624", "#00a888", "#d28e05"]
CMAP = LinearSegmentedColormap.from_list("div", ["#00e5ff", "#1f8bff", "#4b3df0", "#d9d6e8",
                                                 "#ff3d8b", "#ff7a1a", "#ffd21f"])
NAMES = {(1, 1): "Clifford torus", (2, 1): "Lawson ξ₂,₁", (3, 1): "Lawson ξ₃,₁",
         (2, 2): "Lawson ξ₂,₂"}


def project(X, tilt=(1.05, 0.0, 0.5)):
    g = unit(np.random.default_rng(0).normal(size=(20000, 4)))
    Y = stereo(X, g[np.argmax(cKDTree(X).query(g)[0])])
    Y -= (Y.max(0) + Y.min(0)) / 2
    Y = Y @ np.linalg.svd(Y - Y.mean(0), full_matrices=False)[2].T
    Y /= np.linalg.norm(Y, axis=1).max()
    a, b, c = tilt

    def rot(t, i, j):
        R = np.eye(3)
        R[i, i] = R[j, j] = np.cos(t)
        R[i, j], R[j, i] = -np.sin(t), np.sin(t)
        return R
    return Y @ (rot(a, 1, 2) @ rot(b, 0, 2) @ rot(c, 0, 1)).T


def vnormals(Y, T):
    f = np.cross(Y[T[:, 1]] - Y[T[:, 0]], Y[T[:, 2]] - Y[T[:, 0]])
    N = np.zeros_like(Y)
    for q in range(3):
        np.add.at(N, T[:, q], f)
    return N / np.maximum(np.linalg.norm(N, axis=1, keepdims=True), 1e-30)


def raster(img, Y, T, s, cx, cy, R, wire=False):
    """Shade mesh Y (unit ball) with scalar s in [-1, 1] into img, centred at (cx, cy)."""
    x0, y0, n = int(cx - 1.6 * R), int(cy - 1.6 * R), int(3.2 * R)
    P = np.c_[(1 / (1 - 0.22 * Y[:, 2]))[:, None] * Y[:, :2] * [1, -1] * R * 0.95 + n / 2, Y[:, 2]]
    N = vnormals(Y, T)
    Z = np.full((n, n), -9.0, np.float32)
    B = np.zeros((n, n, 5), np.float32)
    A = np.c_[N, s].astype(np.float32)
    for t in T:
        p = P[t]
        lo = np.maximum(np.ceil(p[:, :2].min(0)).astype(int), 0)
        hi = np.minimum(np.floor(p[:, :2].max(0)).astype(int), n - 1)
        if (hi < lo).any():
            continue
        (ax, ay), (bx, by), (dx, dy) = p[:, :2]
        den = (by - dy) * (ax - dx) + (dx - bx) * (ay - dy)
        if abs(den) < 1e-9:
            continue
        gx, gy = np.arange(lo[0], hi[0] + 1)[None], np.arange(lo[1], hi[1] + 1)[:, None]
        u = ((by - dy) * (gx - dx) + (dx - bx) * (gy - dy)) / den
        v = ((dy - ay) * (gx - dx) + (ax - dx) * (gy - dy)) / den
        w = 1 - u - v
        z = u * p[0, 2] + v * p[1, 2] + w * p[2, 2]
        sl = np.s_[lo[1]:hi[1] + 1, lo[0]:hi[0] + 1]
        m = (u >= -1e-6) & (v >= -1e-6) & (w >= -1e-6) & (z > Z[sl])
        if m.any():
            Z[sl][m] = z[m]
            a = A[t]
            val = u[m][:, None] * a[0] + v[m][:, None] * a[1] + w[m][:, None] * a[2]
            B[sl][m] = np.c_[val, np.minimum(np.minimum(u, v), w)[m]]
    hit = Z > -5
    nn = B[..., :3] / np.maximum(np.linalg.norm(B[..., :3], axis=2, keepdims=True), 1e-9)
    nn *= np.where(nn[..., 2:3] < 0, -1, 1)
    col = CMAP(np.clip(B[..., 3], -1, 1) * 0.5 + 0.5)[..., :3].astype(np.float32) ** 1.6
    key, fill = unit(np.array([-0.5, 0.7, 0.75])), unit(np.array([0.8, -0.1, 0.45]))
    dif = np.clip(nn @ key, 0, 1)[..., None]
    fl = np.clip(nn @ fill, 0, 1)[..., None]
    spec = np.clip(nn @ unit(key + [0, 0, 1]), 0, 1)[..., None] ** 70
    rim = (1 - nn[..., 2:3]) ** 3
    z0 = np.where(hit, Z, -1.0)[::8, ::8]
    occ = sum(np.clip(gaussian_filter(z0, q) - z0, 0, 0.35) for q in (R / 260, R / 90))
    occ = occ * hit[::8, ::8]  # background samples must not darken the silhouette
    ao = np.exp(-2.6 * zoom(occ, np.array(Z.shape) / occ.shape, order=1))[..., None]
    c = col * ao * (0.24 + 0.85 * dif + 0.30 * fl) + 0.45 * spec * ao
    c += rim * ao * np.array([0.10, 0.22, 0.55]) * 0.9
    if wire:
        c *= np.clip(B[..., 4:5] / 0.035, 0.25, 1)
    glow = gaussian_filter(hit[::16, ::16].astype(np.float32), R / 110)
    glow = zoom(glow, np.array(Z.shape) / glow.shape, order=1)[..., None]
    ys, xs = np.s_[max(y0, 0):min(y0 + n, H)], np.s_[max(x0, 0):min(x0 + n, W)]
    lo = np.s_[ys.start - y0:ys.stop - y0, xs.start - x0:xs.stop - x0]
    back = img[ys, xs] + glow[lo] * np.array([0.020, 0.018, 0.060], np.float32)
    img[ys, xs] = np.where(hit[lo][..., None], c[lo], back)


def canvas():
    y, x = np.mgrid[-1:1:540j, -1.78:1.78:960j]
    d = np.exp(-(x ** 2 + y ** 2) * 0.7)[..., None]
    a = (0.006 + d * np.array([0.012, 0.012, 0.040])).astype(np.float32)
    return np.stack([zoom(a[..., i], 8, order=1) for i in range(3)], 2)


def finish(img, name, title, sub, labels, bar):
    rgb = np.clip(img / (1 + 0.18 * img), 0, 1) ** (1 / 2.0)
    rgb += np.random.default_rng(0).normal(0, 0.0025, rgb.shape[:2])[..., None]
    fig = plt.figure(figsize=(W / 400, H / 400), dpi=400)
    ax = fig.add_axes([0, 0, 1, 1])
    ax.imshow(np.clip(rgb, 0, 1), extent=(0, W, H, 0), interpolation="nearest")
    ax.axis("off")
    ax.text(200, 250, title, color=INK, fontsize=24, weight="bold", va="center")
    ax.text(200, 425, sub, color="#b9b9c6", fontsize=12.5, va="center")
    for x, y, a, b in labels:
        ax.text(x, y, a, color=INK, fontsize=15, ha="center", weight="bold")
        ax.text(x, y + 125, b, color="#b9b9c6", fontsize=11.5, ha="center", va="top",
                linespacing=1.5)
    cax = fig.add_axes([0.78, 0.935, 0.19, 0.012])
    cax.imshow(np.linspace(0, 1, 512)[None], cmap=CMAP, aspect="auto", extent=(-1, 1, 0, 1))
    cax.set_yticks([])
    cax.set_xticks([-1, 0, 1], bar[1:], color="#b9b9c6", fontsize=9)
    cax.set_title(bar[0], color="#b9b9c6", fontsize=10)
    cax.tick_params(length=0)
    for sp in cax.spines.values():
        sp.set_visible(False)
    VIS.mkdir(exist_ok=True)
    fig.canvas.draw()
    im = Image.fromarray(np.asarray(fig.canvas.buffer_rgba())[..., :3])
    assert im.size == (W, H), im.size
    im.save(VIS / f"{name}_8k.jpg", quality=92, subsampling=0)
    im.resize((1920, 1080), Image.LANCZOS).save(VIS / f"{name}_preview.jpg", quality=88)
    print("saved", name)


def sensitivity(me, X):
    """Density of d lambda for the coordinate direction the Jacobian finds cheapest to lower."""
    nu, A = me.normals(X), me.lumped(X)
    G = [me.eig_gradient(X, nu, X[:, a], 2.0) / A for a in range(4)]
    M = [(A * X[:, a] ** 2).sum() for a in range(4)]
    g = G[int(np.argmin(M))]
    return g / np.quantile(abs(g), 0.99)


def soften(me, s, it=4):
    """Display only: average out the valence pattern of the mesh, then a square-root scale."""
    P = me.A1.multiply(1 / np.asarray(me.A1.sum(1)).ravel()[:, None]).tocsr()
    for _ in range(it):
        s = P @ s
    s = s / np.quantile(abs(s), 0.995)
    return np.sign(s) * np.sqrt(abs(s))


def upsample(X, T, s):
    X2, T2 = subdivide(X, T)
    E = cKDTree(X).query(X2, 2)[1]
    return X2, T2, np.where(np.arange(len(X2)) < len(X), s[E[:, 0]], s[E].mean(1))


def curvature(me, X, scale):
    return me.residual(X) / np.sqrt(me.lumped(X)) / scale


def hero():
    img = canvas()
    labels = []
    spots = [(1, 1, 32), (2, 1, 24), (3, 1, 24), (2, 2, 20)]
    for i, (m, k, n) in enumerate(spots):
        X, T = lawson(m, k, n)
        me = Mesh(T, len(X))
        cx, cy = 1060 + 1853 * i, 2150
        raster(img, project(X, (1.0, 0.25, 0.4)), T, soften(me, sensitivity(me, X)), cx, cy, 960)
        labels.append((cx, 3330, NAMES[m, k], f"genus {m * k}\nλ₁ = 2"))
    finish(img, "hero_jacobian_sensitivity", "Where a push on the surface moves λ₁",
           "Embedded minimal surfaces in S³ (stereographic view), coloured by the Jacobian "
           "dλ/dφ of one coordinate mode under a normal push φ",
           labels, ("dλ/dφ, square-root scale per surface", "lowers λ", "0", "raises λ"))


def modes():
    from scipy.sparse import diags
    from scipy.sparse.linalg import eigsh
    X, T = lawson(2, 1, 20)
    me = Mesh(T, len(X))
    A = me.lumped(X)
    S = me.jacobian(X, me.normals(X)).multiply(1 / np.sqrt(A)[None]).tocsc()
    S = (S + S.T) / 2
    S = S if S.diagonal().sum() > 0 else -S
    w, V = eigsh(S, 16, sigma=-8.0, which="LM", v0=np.sin(1.0 + np.arange(len(X))))
    V = diags(1 / np.sqrt(A)) @ V[:, np.argsort(w)]
    w = np.sort(w)
    print("jacobi spectrum", np.round(w, 3))
    img, labels, Y = canvas(), [], project(X, (1.0, 0.25, 0.4))
    for i, j in enumerate([0, 1, 2, 3, 4, 5, 6, 13]):
        cx, cy = 1060 + 1853 * (i % 4), 1330 + 1820 * (i // 4)
        raster(img, Y, T, soften(me, V[:, j], 2), cx, cy, 760)
        labels.append((cx, cy + 800, f"{w[j]:+.2f}", "unstable" if j < 7 else "first stable mode"))
    finish(img, "modes_jacobian_eigenvectors", "Eigenmodes of the Jacobian matrix on Lawson ξ₂,₁",
           "Seven directions decrease area (negative eigenvalue). Six more, not shown, are "
           "rotations of S³ with eigenvalue ≈ 0",
           labels, ("push φ, square-root scale", "inward", "0", "outward"))


def flow():
    X, T = doubled_sphere(4, 0.2, 3)
    me = Mesh(T, len(X))
    img, labels = canvas(), []
    done = 0
    spots = [(0, 1300, 1500, 800), (1, 3840, 1500, 800), (2, 6380, 1500, 800),
             (4, 2500, 3170, 800), (8, 5180, 3170, 800)]
    for it, cx, cy, R in spots:
        if it > done:
            X, _ = me.solve(X, iters=it if it < 8 else 30) if done == 0 else me.solve(
                X, iters=(it - done) if it < 8 else 30)
            done = it
        s = curvature(me, X, 4.0)
        X2, T2, s = upsample(*upsample(X, T, np.sign(s) * np.sqrt(abs(s))))
        r = me.report(X)
        raster(img, project(X2, (0.95, 0.2, 0.3)), T2, s, cx, cy, R)
        labels.append((cx, cy + 860 if cy < 2000 else cy + 790,
                       "Start" if it == 0 else ("Converged" if it == 8 else f"Step {it}"),
                       f"λ₁ = {r['lambda1']:.2f}    ‖H‖ = {r['H_L2']:.2g}"))
    finish(img, "flow_newton_to_lawson", "Starting at λ₁ = 1.30, the attack lands back on λ₁ = 2",
           "Two spheres joined by four thin necks (genus 3), driven to zero mean curvature by "
           "Gauss-Newton with the exact Jacobian matrix",
           labels, ("mean curvature H, square-root scale", "≤ -4", "0", "≥ 4"))


def ghost():
    img, labels = canvas(), []
    z = np.load(RES / "doubling_2_0_n3.npz")
    a = np.load(RES / "audit_doubling_2_0_n3_e1.npz")
    d = json.loads((RES / "audit_doubling_2_0_n3_e1.json").read_text())
    c = np.load(RES / "audit_restart_2_1_n6_e10.npz")
    e = json.loads((RES / "audit_restart_2_1_n6_e10.json").read_text())
    for X, T, cx, name, r in ((z["e1"], z["T"], 1350, "False solution, coarse mesh", d["coarse"]),
                              (a["X"], a["T"], 3840, "Same solution, refined mesh", d["resolved"]),
                              (c["X"], c["T"], 6330, "Real solution, refined mesh", e["resolved"])):
        me = Mesh(T, len(X))
        raster(img, project(X, (1.0, 0.25, 0.4)), T, curvature(me, X, 4.0), cx, 2130, 1130,
               wire=True)
        labels.append((cx, 3480, name, f"λ₁ = {r['lambda1']:.2f}    ‖H‖ = {r['H_L2']:.2g}\n"
                       + ("embedded" if r["embedded"] else "crosses itself")))
    finish(img, "ghost_audit", "The two λ₁ < 2 hits from thin necks were mesh artifacts",
           "Each solution was subdivided and solved again. The false one (genus 1, left) falls "
           "apart at its neck; the real one stays put",
           labels, ("mean curvature H", "≤ -4", "0", "≥ 4"))


def charts():
    plt.rcParams.update({"font.size": 10, "text.color": INK, "axes.labelcolor": MUTED,
                         "axes.edgecolor": "#4a4a4a", "xtick.color": MUTED, "ytick.color": MUTED,
                         "axes.facecolor": BG, "figure.facecolor": BG, "axes.grid": True,
                         "grid.color": "#2f2f2f", "axes.spines.top": False, "legend.frameon": False,
                         "axes.spines.right": False, "axes.axisbelow": True})

    def load(n):
        return json.loads((RES / f"{n}.json").read_text())
    fig, ax = plt.subplots(2, 3, figsize=(19.2, 10.8), dpi=400)
    fig.subplots_adjust(left=0.05, right=0.975, top=0.86, bottom=0.07, wspace=0.32, hspace=0.36)
    fig.text(0.05, 0.955, "Jacobian attack on Yau's conjecture: no counterexample found",
             fontsize=21, weight="bold")
    fig.text(0.05, 0.92, "Numerical evidence on coarse meshes, not a proof. ‖H‖ is the L² norm of "
             "mean curvature; a minimal surface has ‖H‖ = 0.", fontsize=12, color=MUTED)
    fig.text(0.05, 0.02, "Source: results_jacobian/*.json", fontsize=9, color=MUTED)
    # a: the matrix
    a = ax[0, 0]
    X, T = lawson(2, 1, 4)
    me = Mesh(T, len(X))
    J = me.jacobian(X, me.normals(X)).tocoo()
    from scipy.sparse.csgraph import reverse_cuthill_mckee
    p = np.argsort(reverse_cuthill_mckee(J.tocsr(), True))
    q = np.quantile(abs(J.data), 0.97)
    a.scatter(p[J.col], p[J.row], c=J.data / q, cmap=CMAP, vmin=-1, vmax=1, s=1.6, lw=0)
    a.set(xlim=(0, len(X)), ylim=(len(X), 0), aspect="equal", xlabel="vertex pushed",
          ylabel="vertex where H changes", title="The Jacobian matrix dH/dφ of ξ₂,₁")
    a.grid(False)
    # b: Sym(4) singular values
    a = ax[0, 1]
    for i, (f, lab) in enumerate((("identity_1_1_n6", "Clifford torus: rank 5"),
                                  ("identity_2_1_n8", "ξ₂,₁: rank 9"))):
        s = load(f)["sym4_singular_values"]
        a.bar(np.arange(1, 11) + (i - 0.5) * 0.38, s, 0.34, color=SER[i], label=lab)
    a.set(xticks=range(1, 11), xlabel="singular value index", ylabel="singular value",
          title="First-order control over the 4 coordinate modes")
    a.grid(axis="x", visible=False)
    a.legend(loc="upper right")
    # c: frontier
    a = ax[0, 2]
    for i, (f, mk) in enumerate((("frontier_1_1_n6", (1, 1)), ("frontier_2_1_n8", (2, 1)),
                                 ("frontier_3_1_n6", (3, 1)), ("frontier_2_2_n6", (2, 2)))):
        r = [q for q in load(f)["rows"] if q["embedded"] and q["min_angle"] >= 5]
        a.plot([q["extra"] for q in r], [q["H_L2"] for q in r], "-o", color=SER[i], lw=2, ms=6,
               mec=BG, mew=1, label=NAMES[mk])
    a.axvline(2, color=INK, lw=1.2, ls="--")
    a.text(1.96, 4.95, "counterexample\nneeds a point here\nat ‖H‖ = 0", ha="right", va="top",
           fontsize=9, color=MUTED)
    a.set(xlim=(1.2, 4.5), ylim=(0, 5.2), xlabel="lowest non-coordinate eigenvalue",
          ylabel="‖H‖ of the best surface found",
          title="Curvature cost of pushing a new mode down")
    a.legend(loc="upper right")
    # d: convergence histories
    a = ax[1, 0]
    for i, (f, lab) in enumerate((("restart_1_1_n6", "Clifford"), ("restart_2_1_n6", "ξ₂,₁"),
                                  ("restart_3_1_n6", "ξ₃,₁"), ("restart_2_2_n6", "ξ₂,₂"))):
        for j, r in enumerate(load(f)["rows"]):
            h = [r["start"]["H_L2"]] + [max(q[0], 1e-14) for q in r["history"]]
            a.semilogy(h, color=SER[i], lw=1.3, alpha=0.75, label=lab if j == 0 else None)
    a.set(xlabel="Gauss-Newton step", ylabel="‖H‖", title="48 random restarts from four surfaces")
    a.legend(loc="upper right")
    # e: start vs end
    a = ax[1, 1]
    X1, Y1 = [], []
    for f in ("restart_1_1_n6", "restart_2_1_n6", "restart_3_1_n6", "restart_2_2_n6"):
        for r in load(f)["rows"]:
            if r["end"]["H_L2"] < 1e-3 and r["end"]["embedded"]:
                X1.append(r["start"]["lambda1"])
                Y1.append(r["end"]["lambda1"])
    d4 = load("doubling_4_0_n3")["rows"][0]
    X1.append(d4["start"]["lambda1"])
    Y1.append(d4["end"]["lambda1"])
    a.scatter(X1, Y1, s=70, color=SER[0], ec=BG, lw=1, label=f"embedded, converged ({len(X1)})",
              zorder=3)
    r = load("control_3_1_n9")["rows"]
    a.scatter([q["start"]["lambda1"] for q in r], [q["end"]["lambda1"] for q in r], s=80,
              marker="s", color=SER[1], ec=BG, lw=1, label="control: immersed torus (4)", zorder=3)
    g = [load(f"doubling_{n}_0_n3")["rows"][0] for n in (2, 3)]
    a.scatter([q["start"]["lambda1"] for q in g], [q["end"]["lambda1"] for q in g], s=80,
              marker="X", color=SER[2], ec=BG, lw=1, label="mesh artifact (2)", zorder=3)
    a.axhline(2, color=INK, lw=1.2, ls="--")
    a.set(xlim=(0.4, 2.15), ylim=(0, 2.35), xlabel="λ₁ at the start",
          ylabel="λ₁ after reaching ‖H‖ ≈ 0", title="Every embedded solution returns to λ₁ = 2")
    a.legend(loc="lower right")
    # f: audit
    a = ax[1, 2]
    aud = [("doubling_2_0_n3_e1", "2 necks, genus 1"), ("doubling_3_0_n3_e1", "3 necks, genus 2"),
           ("doubling_4_0_n3_e1", "4 necks, genus 3"), ("restart_1_1_n6_e10", "restart, genus 1"),
           ("restart_2_1_n6_e10", "restart, genus 2"), ("control_3_1_n9_e3", "immersed control")]
    for i, (f, lab) in enumerate(aud[::-1]):
        r = load("audit_" + f)
        v = max(r["resolved"]["H_L2"], 1e-14)
        bad = v > 1e-3
        a.plot([1e-14, v], [i, i], color=SER[1] if bad else SER[0], lw=2)
        a.scatter(v, i, s=80, color=SER[1] if bad else SER[0], marker="X" if bad else "o", zorder=3)
        a.text(v * (0.2 if bad else 5), i + (0.28 if bad else 0),
               ("not a solution" if bad else f"real, λ₁ = {r['resolved']['lambda1']:.2f}"),
               va="center", ha="right" if bad else "left", fontsize=10)
    a.set(xscale="log", xlim=(1e-14, 1e2), yticks=range(6), ylim=(-0.6, 5.6),
          xlabel="‖H‖ after subdividing the mesh and solving again",
          title="Refinement separates real solutions from artifacts")
    a.set_yticklabels([q[1] for q in aud[::-1]])
    a.grid(axis="y", visible=False)
    for q in ax.ravel():
        q.set_title(q.get_title(), loc="left", fontsize=13, weight="bold", pad=10)
        q.title.set_text("")
    VIS.mkdir(exist_ok=True)
    fig.savefig(VIS / "results_dashboard_8k.png", dpi=400)
    im = Image.open(VIS / "results_dashboard_8k.png").convert("RGB")
    assert im.size == (W, H)
    im.resize((1920, 1080), Image.LANCZOS).save(VIS / "results_dashboard_preview.jpg", quality=90)


def glb(path, Y, T, s):
    """Minimal binary glTF with normals and vertex colours."""
    col = np.round(CMAP(np.clip(s, -1, 1) * 0.5 + 0.5) * 255).astype(np.uint8)
    col[:, 3] = 255
    parts = [Y.astype("<f4"), vnormals(Y, T).astype("<f4"), col, T.astype("<u4").ravel()]
    views, blob = [], b""
    for i, p in enumerate(parts):
        b = p.tobytes()
        views.append(dict(buffer=0, byteOffset=len(blob), byteLength=len(b),
                          target=34963 if i == 3 else 34962))
        blob += b
    nv = len(Y)
    f = parts[0]
    doc = dict(asset=dict(version="2.0"), scene=0, scenes=[dict(nodes=[0])], nodes=[dict(mesh=0)],
               materials=[dict(doubleSided=True, pbrMetallicRoughness=dict(
                   metallicFactor=0.1, roughnessFactor=0.35))],
               meshes=[dict(primitives=[dict(attributes=dict(POSITION=0, NORMAL=1, COLOR_0=2),
                                             indices=3, material=0)])],
               accessors=[dict(bufferView=0, componentType=5126, count=nv, type="VEC3",
                               min=f.min(0).tolist(), max=f.max(0).tolist()),
                          dict(bufferView=1, componentType=5126, count=nv, type="VEC3"),
                          dict(bufferView=2, componentType=5121, count=nv, type="VEC4",
                               normalized=True),
                          dict(bufferView=3, componentType=5125, count=T.size, type="SCALAR")],
               bufferViews=views, buffers=[dict(byteLength=len(blob))])
    j = json.dumps(doc).encode()
    j += b" " * (-len(j) % 4)
    path.write_bytes(struct.pack("<4sII", b"glTF", 2, 28 + len(j) + len(blob))
                     + struct.pack("<I4s", len(j), b"JSON") + j
                     + struct.pack("<I4s", len(blob), b"BIN\0") + blob)


def stl(path, Y, T):
    P = Y[T].astype("<f4")
    n = np.cross(P[:, 1] - P[:, 0], P[:, 2] - P[:, 0])
    n /= np.maximum(np.linalg.norm(n, axis=1, keepdims=True), 1e-30)
    rec = np.zeros(len(T), np.dtype([("n", "<f4", 3), ("v", "<f4", (3, 3)), ("a", "<u2")]))
    rec["n"], rec["v"] = n, P
    path.write_bytes(b"\0" * 80 + struct.pack("<I", len(T)) + rec.tobytes())


def models():
    out = VIS / "models"
    out.mkdir(parents=True, exist_ok=True)
    jobs = []
    for m, k in NAMES:
        X, T = lawson(m, k, 12)
        jobs.append((f"minimal_xi_{m}_{k}", X, T, sensitivity(Mesh(T, len(X)), X)))
    z = np.load(RES / "doubling_4_0_n3.npz")
    for key, name in (("s1", "attack_start_4_necks"), ("e1", "attack_end_4_necks")):
        jobs.append((name, z[key], z["T"], curvature(Mesh(z["T"], len(z[key])), z[key], 4.0)))
    z = np.load(RES / "frontier_2_1_n8.npz")
    jobs.append(("stressed_xi_2_1", z["t2.00"], z["T"],
                 curvature(Mesh(z["T"], len(z["t2.00"])), z["t2.00"], 8.0)))
    for name, X, T, s in jobs:
        Y = project(X)
        glb(out / f"{name}.glb", Y, T, s)
        stl(out / f"{name}.stl", Y, T)
    print("models", len(jobs))


if __name__ == "__main__":
    globals()[sys.argv[1]]()
