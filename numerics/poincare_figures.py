"""8K figures and 3D models for the Poincare sphere attack.

    python3 numerics/poincare_figures.py [cells hero gallery ball charts models] [--draft]
Needs the results of numerics/poincare_sphere.py. Pictures: visuals_poincare/, models:
models_poincare/. Each 8K picture gets a small preview in visuals_poincare/preview/.
"""
import json
import sys
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402
import pyvista as pv  # noqa: E402
from matplotlib.colors import LinearSegmentedColormap  # noqa: E402
from PIL import Image  # noqa: E402

sys.path.insert(0, str(Path(__file__).resolve().parent))
import poincare_sphere as ps  # noqa: E402

Image.MAX_IMAGE_PIXELS = None
pv.OFF_SCREEN = True
ROOT = Path(__file__).resolve().parent.parent
VIS, MOD = ROOT / "visuals_poincare", ROOT / "models_poincare"
DRAFT = "--draft" in sys.argv
WIDE = (1920, 1080) if DRAFT else (7680, 4320)
BG, INK, INK2, GRID = "#0c0f16", "#efefef", "#a6abb5", "#262b36"
COLORS = {"A4": "#338ced", "B4": "#e76624", "D4": "#d28e05", "F4": "#00a888", "H4": "#9b6bf2"}
# nodal map: cyan / violet against gold / red, bright at both ends, dark on the nodal line
NODAL = LinearSegmentedColormap.from_list("nodal", [
    "#7df9ff", "#19c3ff", "#2b6bff", "#4a2bd6", "#241a4d", "#8a1c5a", "#ff3d5a", "#ff9a1f",
    "#ffe96b"])
HEAT = LinearSegmentedColormap.from_list("heat", [
    "#1b0f4a", "#3b1fa8", "#2b6bff", "#19c3ff", "#3df0b0", "#ffe96b"])
plt.rcParams.update({
    "font.family": "DejaVu Sans", "font.size": 11, "figure.facecolor": BG, "axes.facecolor": BG,
    "savefig.facecolor": BG, "text.color": INK, "axes.labelcolor": INK2, "axes.edgecolor": GRID,
    "axes.titlecolor": INK, "axes.titlesize": 13, "axes.titleweight": "bold",
    "axes.titlelocation": "left", "axes.titlepad": 10, "xtick.color": INK2, "ytick.color": INK2,
    "axes.spines.top": False, "axes.spines.right": False, "axes.grid": True, "grid.color": GRID,
    "grid.linewidth": 0.8, "axes.axisbelow": True, "legend.frameon": False,
    "legend.labelcolor": INK2, "lines.linewidth": 2})


def load():
    return json.loads((ps.OUT / "surfaces.json").read_text())["surfaces"]


def find(name, k):
    return next(r for r in load() if r["group"] == name and
                [list(s) for s in r["split"]] == [list(s) for s in ps.SPLITS[k]])


def stereo(X):
    """Stereographic projection of S^3 from the point -e_0; the centre e_0 goes to 0."""
    return X[..., 1:] / (1 + X[..., :1])


def centring(v):
    """A rotation of R^4 that takes the unit vector v to e_0."""
    q = np.linalg.qr(np.c_[v, np.eye(4)[:, np.argsort(np.abs(v))[:3]]])[0].T
    return q * np.sign(q @ v)[:1, None] if q[0] @ v < 0 else q


class Surface:
    """Patches of the closed surface with the first eigenfunction of its free quotient."""

    def __init__(self, r, n=16, mode=1):
        self.name, self.split = r["group"], tuple(map(tuple, r["split"]))
        a = np.array(r["angles16"])
        self.P = ps.Patch(self.name, self.split, 16)
        if n > 16:
            self.P, a = ps.refine(self.name, self.split, a, 16, int(np.log2(n // 16)))[-1]
        elif n < 16:
            self.P = ps.Patch(self.name, self.split, n)
            a = a.reshape(17, 17)[:: 16 // n, :: 16 // n].ravel()
        self.a, self.x = a, self.P.frame(a)[0]
        self.W, self.right, idx, pt = ps.group(self.name)
        H = ps.deck(self.name)
        self.lab = np.full(len(self.W), -1)
        k = 0
        for w in range(len(self.W)):
            if self.lab[w] < 0:
                for h in H:
                    self.lab[idx[ps.key(self.W[h] @ self.W[w] @ pt)]] = k
                k += 1
        rep, act = ps.cosets(self.name, H)
        w, U, glued, _ = ps.spectrum(self.P, a, act)
        self.values, self.u = w, U[:, mode][glued]           # coset x patch vertex
        self.u = self.u / np.abs(self.u).max()

    def mesh(self, which, R=np.eye(4), scale=1.0):
        """Merged and smoothed mesh of the patches with the given indices, in R^3."""
        T, m = self.P.tri, len(self.x)
        X = np.einsum("ij,wjk,tk->wti", R, self.W[which], self.x).reshape(-1, 4)
        F = (T[None] + m * np.arange(len(which))[:, None, None]).reshape(-1, 3)
        flip = np.repeat(np.linalg.det(self.W[which]) < 0, len(T))
        F[flip] = F[flip][:, ::-1]
        M = pv.PolyData(scale * stereo(X), np.c_[np.full(len(F), 3), F].ravel())
        M["u"] = self.u[self.lab[which]].ravel()
        M["patch"] = np.repeat(np.linalg.det(self.W[which]), m)
        M = M.clean(tolerance=1e-7)
        return M.compute_normals(cell_normals=False, consistent_normals=False,
                                 auto_orient_normals=False, split_vertices=False)


def plotter(size, view, zoom=1.0, up=(0, 0, 1)):
    p = pv.Plotter(window_size=size, off_screen=True, lighting="none")
    p.set_background(BG)
    v = np.array(view, float) / np.linalg.norm(view)
    side = np.cross(up, v)
    side /= np.linalg.norm(side)
    top = np.cross(v, side)
    for d, c, i in ((2 * v + 1.6 * side + 2 * top, "#fff4e2", 0.85),
                    (1.5 * v - 2.4 * side + 0.4 * top, "#8fb8ff", 0.5),
                    (-1.5 * v + 2.5 * top, "#ff9ad5", 0.45), (v, "#ffffff", 0.22)):
        p.add_light(pv.Light(position=tuple(50 * d), focal_point=(0, 0, 0), color=c, intensity=i,
                             light_type="scene light"))
    p.camera.position, p.camera.focal_point, p.camera.up = tuple(8 * v), (0, 0, 0), up
    p.camera.view_angle = 28 / zoom
    return p


LOOK = {"smooth_shading": True, "specular": 0.55, "specular_power": 28, "ambient": 0.34,
        "diffuse": 0.9, "show_scalar_bar": False}


def shoot(p):
    p.enable_anti_aliasing("ssaa") if DRAFT else p.enable_anti_aliasing("msaa", multi_samples=8)
    p.camera.clipping_range = (0.5, 60)
    img = p.screenshot(return_img=True)
    p.close()
    return img


def compose(name, panels, title, sub, labels=(), size=(16, 9)):
    """Rendered panels [(image, (left, bottom, width, height))] with text, at 8K."""
    fig = plt.figure(figsize=size)
    for img, box in panels:
        ax = fig.add_axes(box)
        ax.imshow(img, interpolation="none" if not DRAFT else "antialiased", aspect="auto")
        ax.axis("off")
    text(fig, title, sub)
    for x, y, head, body in labels:
        fig.text(x, y, head, fontsize=13, fontweight="bold", va="top")
        fig.text(x, y - (0.027 if head else 0.003), body, fontsize=10.2, color=INK2, va="top", linespacing=1.5)
    save(fig, name, photo=True)


def shade(img, top=0.17):
    """Darken the top of a picture so that a title can be read on it."""
    h = img.shape[0]
    t = np.clip((np.arange(h) / h - 0.6 * top) / (0.75 * top), 0, 1)[:, None, None]
    bg = np.array([12, 15, 22])
    return (bg + (img.astype(float) - bg) * (0.06 + 0.94 * t * t * (3 - 2 * t))).astype(np.uint8)


def text(fig, title, sub):
    h = fig.get_size_inches()[1]
    fig.text(0.025, 1 - 0.28 / h, title, fontsize=21, fontweight="bold", va="top")
    fig.text(0.025, 1 - 0.76 / h, sub, fontsize=11.5, color=INK2, va="top", linespacing=1.5)


def save(fig, name, photo=False):
    (VIS / "preview").mkdir(parents=True, exist_ok=True)
    fig.canvas.draw()
    fig.savefig(VIS / f"{name}.png", dpi=WIDE[0] / fig.get_size_inches()[0])
    plt.close(fig)
    im = Image.open(VIS / f"{name}.png").convert("RGB")
    im.resize((1920, im.height * 1920 // im.width), Image.LANCZOS).save(
        VIS / "preview" / f"{name}.jpg", quality=90)
    if photo:           # rendered pictures: high-quality JPEG without chroma subsampling
        im.save(VIS / f"{name}.jpg", quality=93, subsampling=0, optimize=True)
        (VIS / f"{name}.png").unlink()
    print(name, im.size)


# ---------------------------------------------------------------- the dodecahedral cell

def cell_patches(S, vertex=3):
    """Patches in the cell around the chamber vertex v_3: the Dirichlet domain of 2I."""
    v = ps.walls(S.name)[1][vertex]
    return np.flatnonzero(np.abs(S.W @ v - v).max(1) < 1e-6), v


def dodecahedron(S, R, scale):
    """Edges and faces (as curved patches) of the cell, faces labelled by gluing pairs."""
    V = ps.walls("H4")[1]
    stab, v = cell_patches(S)
    s = np.linspace(0, 1, 25)
    seen, edges, faces = set(), [], {}
    for w in stab:
        g = R @ S.W[w]
        # vertex v_0 of the chamber: corner of the cell; v_1: middle of an edge; v_2: of a face
        k = ps.key(g @ V[1])
        if k not in seen:
            seen.add(k)
            a = g @ V[0]
            b = g @ ps.reflections("H4")[0] @ V[0]
            edges.append(scale * stereo(ps.Patch.arc(a, b, s)))
        faces.setdefault(ps.key(g @ V[2]), []).append(g)
    return edges, faces


def cells():
    panels, labels, W = [], [], WIDE[0] // 3
    H = int(WIDE[1] * 0.80)
    for i, k in enumerate((0, 1, 2)):
        r = find("H4", k)
        S = Surface(r, 32)
        stab, v = cell_patches(S)
        R = centring(v)
        sc = 1 / np.linalg.norm(stereo(R @ ps.walls("H4")[1][0]))
        p = plotter((W, H), (1.0, 0.55, 0.42), 1.32)
        p.add_mesh(S.mesh(stab, R, sc), scalars="u", cmap=NODAL, clim=(-1, 1), **LOOK)
        edges, _ = dodecahedron(S, R, sc)
        for e in edges:
            p.add_mesh(pv.Spline(e, 60).tube(radius=0.011, n_sides=20), color="#f4f6ff",
                       smooth_shading=True, specular=0.8, ambient=0.45)
        panels.append((shoot(p), (i / 3, 0.0, 1 / 3, 0.80)))
        q = r["quotient"]
        labels.append((i / 3 + 0.03, 0.845, f"genus {q['genus']} in S³/2I",
                       f"lifts to genus {r['genus']} in S³\nλ₁ = {q['lambda1']:.2f}, "
                       f"area = {r['area'] / 120:.4f}"))
    compose("p1_poincare_cells", panels, "Three minimal surfaces in the Poincaré homology sphere",
            "Each closes up when opposite faces of the dodecahedron are glued with a 36° turn. "
            "Colour: a first eigenfunction (dark = nodal line).", labels)


# ---------------------------------------------------------------- whole surfaces

def hero():
    r = find("H4", 0)
    S = Surface(r, 8 if DRAFT else 16)
    _, v = cell_patches(S)
    R = centring(v)
    c = np.einsum("ij,wjk,k->wi", R, S.W, v)              # cell centre of every patch
    y = stereo(c + 1e-12)
    view = np.array([1.0, 0.62, 0.5])
    keep = (c[:, 0] > 0.25) & ~((y @ np.array([1.0, 0, 0]) > 0.12) & (y[:, 1] > -0.05)
                                & (y[:, 2] > -0.05))
    p = plotter(WIDE, view, 1.22)
    p.add_mesh(S.mesh(np.flatnonzero(keep), R, 1.9).translate((0, 0, -0.22)), scalars="u", cmap=NODAL, clim=(-1, 1), **LOOK)
    compose("p2_genus_601", [(shade(shoot(p)), (0, 0, 1, 1))],
            "One patch, 14 400 mirror images: a minimal surface of genus 601 in S³",
            f"Stereographic view of part of the surface, with a corner removed. Area "
            f"{r['area']:.3f}. Colour: a first eigenfunction of its quotient in\n"
            f"the Poincaré sphere (λ = {r['quotient']['lambda1']:.2f}), repeated 120 times by "
            "the binary icosahedral group.")


def gallery():
    jobs = [r for r in load() if r["group"] != "D4"]
    cols, rows = 4, 3
    row, pic = 0.85 / rows, 0.85 / rows - 0.045
    w, h = WIDE[0] // cols, int(WIDE[1] * pic)
    panels, labels = [], []
    for i, r in enumerate(jobs):
        S = Surface(r, 8 if r["group"] in ("F4", "H4") else 16)
        v = ps.walls(S.name)[1][3]
        R = centring(v)
        y = stereo(np.einsum("ij,wjk,tk->wti", R, S.W, S.x))
        far = np.linalg.norm(y, axis=2).max(1)
        cut = {"A4": 2.6, "B4": 1.5, "F4": 1.05, "H4": 0.62}[S.name]
        keep = np.flatnonzero(far < cut)
        size = far[keep].max()
        p = plotter((w, h), (1.0, 0.6, 0.45), 1.28)
        p.add_mesh(S.mesh(keep, R, 1.5 / size), scalars="u", cmap=NODAL, clim=(-1, 1), **LOOK)
        x0, y0 = (i % cols) / cols, 0.85 - (i // cols + 1) * row
        panels.append((shoot(p), (x0, y0, 1 / cols, pic)))
        labels.append((x0 + 0.025, y0 + row - 0.004, f"{S.name}, genus {r['genus']}", ""))
        labels.append((x0 + 0.132, y0 + row - 0.005, "", f"area {r['area']:.2f}"))
    compose("p3_gallery", panels, "Twelve saddles of the area found by Riemannian optimization",
            "One four-sided patch per surface, orthogonal to four mirrors (A4 … H4: the reflection "
            "group). Outer parts are cut off. Colour: a first eigenfunction of the quotient\nby a "
            "free group. The quotient lies in a lens space (A4), S³/Q₈ (B4), S³/2T (F4) or the "
            "Poincaré sphere S³/2I (H4).", labels)


# ---------------------------------------------------------------- the Poincare ball

def ball():
    r = find("A4", 0)
    X, w = ps.orbit_measure("A4", ps.SPLITS[0], r["angles16"])
    V = ps.walls("A4")[1]
    e1 = V[2]                                             # the mirror plane spanned by v_2, v_3
    e2 = ps.unit(V[3] - (V[3] @ e1) * e1)
    n = 160 if DRAFT else 420
    rad, th = np.tanh(np.linspace(0, 1.9, n)), np.linspace(0, 2 * np.pi, 2 * n)
    A, B = np.meshgrid(rad, th, indexing="ij")
    q = np.stack([A * np.cos(B), A * np.sin(B)], -1)

    def values(q):
        pts = q.reshape(-1, 2) @ np.stack([e1, e2])
        out = [ps.ball_functionals(X.astype(np.float32), w.astype(np.float32),
                                   c.astype(np.float32)) for c in
               np.array_split(pts, max(1, len(pts) // 400))]
        return [np.concatenate(o).reshape(q.shape[:-1]) for o in zip(*out)]
    F, area = values(q)
    panels = []
    paths = []
    for k in range(12):                                    # descend from the rim to the centre
        a = 0.93 * (np.cos(k * np.pi / 6 + 0.2) * e1 + np.sin(k * np.pi / 6 + 0.2) * e2)
        pts = [a]
        for _ in range(400):                               # small Moebius steps: gradient flow
            m = w @ ps.mobius(-pts[-1], X)
            pts.append(ps.mobius(pts[-1], 0.06 * m[None])[0])
        P = np.array(pts)
        paths.append(np.c_[P @ e1, P @ e2])
    for k, Z in enumerate((area, np.exp(F / 2))):
        size = (WIDE[0] // 2, int(WIDE[1] * 0.78))
        p = plotter(size, (0.25, -1.0, 0.62), 1.62)
        zs, z0 = 1.35, -0.62
        G = pv.StructuredGrid(q[..., 0], q[..., 1], z0 + zs * Z)
        G["v"] = Z.ravel(order="F")
        p.add_mesh(G, scalars="v", cmap=HEAT, clim=(0, 1), **LOOK)

        def lift(c):
            z = values(c)[1 - k]
            return np.c_[c, z0 + zs * (np.exp(z / 2) if k else z) + 0.006]
        t = np.linspace(0, 2 * np.pi, 400)
        for d in (0.4, 0.8, 1.2, 1.6):                     # hyperbolic circles, equally spaced
            c = np.tanh(d) * np.c_[np.cos(t), np.sin(t)]
            p.add_mesh(pv.Spline(lift(c), 800).tube(radius=0.0055), color="#ffffff",
                       ambient=0.7)
        for P in paths:
            p.add_mesh(pv.Spline(lift(P), 600).tube(radius=0.0085, n_sides=16), color="#ff3d7f",
                       smooth_shading=True, ambient=0.55, specular=0.6)
            p.add_mesh(pv.Sphere(radius=0.022, center=lift(P[:1])[0]), color="#ff9ad5", ambient=0.5)
        p.add_mesh(pv.Sphere(radius=0.035, center=lift(np.zeros((1, 2)))[0]), color="#ffffff",
                   ambient=0.6)
        panels.append((shoot(p), (k / 2, 0, 0.5, 0.78)))
    compose("p4_poincare_ball", panels, "Balancing is an optimization problem on the Poincaré ball",
            "Points a of the ball are conformal motions of S³. Slice through the ball for the "
            "genus-6 surface. White circles: equal hyperbolic steps. Pink: Riemannian gradient "
            "ascent of F.",
            [(0.03, 0.85, "Area of the moved surface / area",
              "Greatest at the centre: a minimal surface is the largest\nin its conformal orbit "
              "(Li–Yau, Montiel–Ros)."),
             (0.53, 0.85, "exp(F/2),  F(a) = mean of log (1−|a|²)/|x−a|²",
              "Lean: the centre is the maximum exactly when the\nbarycentre is 0 "
              "(balanced_iff_isMax).")])


# ---------------------------------------------------------------- charts

def charts():
    res = load()
    fig = plt.figure(figsize=(16, 9))
    text(fig, "Each minimal surface is the summit of its sweepout",
         "Least area of a surface at a given mean height between two opposite edges of the chamber "
         "(whole surface, all mirror images). Dots: saddles found by Newton's method.\nCurves end "
         "where the continuation of the least-area surface stops.")
    for i, g in enumerate(("A4", "B4", "F4", "H4")):
        ax = fig.add_axes((0.045 + 0.243 * i, 0.09, 0.2, 0.7))
        rs = [r for r in res if r["group"] == g]
        for r in rs:
            s = np.array(r["sweepout"])
            ax.plot(s[:, 0], s[:, 1], color=COLORS[g], lw=2.2)
            k = np.argmin(np.abs(s[:, 2]))
            ax.plot(s[k, 0], s[k, 1], "o", ms=9, color=COLORS[g], mec=BG, mew=1.6)
            ax.annotate(f"genus {r['genus']}", s[k, :2], (0, 9), textcoords="offset points",
                        ha="center", color=INK, fontsize=10.5)
        ax.set_title(f"{g}: " + f"{ps.ORDER[g]:,} mirror images".replace(",", " "))
        ax.set_xlabel("mean height (radians)")
        ax.margins(y=0.08)
        if i == 0:
            ax.set_ylabel("area in S³")
    save(fig, "p5_sweepouts")

    fig = plt.figure(figsize=(16, 9))
    text(fig, "In the quotients, the first eigenvalue is far above Yau's threshold",
         "First eigenvalue of the quotient surface Σ/Γ in S³/Γ. Yau's conjecture for Σ needs only "
         "λ₁(Σ/Γ) ≥ 2.")
    ax = fig.add_axes((0.17, 0.09, 0.36, 0.72))
    rs = [r for r in res if r["group"] != "D4"]
    ys = np.arange(len(rs))[::-1]
    for y, r in zip(ys, rs):
        q = r["quotient"]
        ax.plot([2, q["lambda1"]], [y, y], color=COLORS[r["group"]], lw=2)
        ax.plot(q["lambda1"], y, "o", ms=10, color=COLORS[r["group"]], mec=BG, mew=1.6)
        ax.annotate(f"{q['lambda1']:.2f}", (q["lambda1"], y), (10, 0), textcoords="offset points",
                    va="center", color=INK, fontsize=10.5)
    short = {"A4": "lens space", "B4": "S³/Q₈", "F4": "S³/2T", "H4": "S³/2I (Poincaré)"}
    ax.set_yticks(ys, [f"{short[r['group']]}, genus {r['quotient']['genus']}" for r in rs])
    ax.set_xscale("log")
    ax.set_xlim(0.8, 260)
    ax.set_xticks([1, 2, 5, 10, 20, 50, 100], ["1", "2", "5", "10", "20", "50", "100"])
    ax.minorticks_off()
    ax.grid(axis="y", visible=False)
    ax.axvline(2, color=INK, lw=1.6)
    ax.axvline(1, color=INK2, lw=1.6, ls=(0, (4, 3)))
    ax.set_ylim(-0.7, len(rs) + 0.35)
    ax.text(2.08, len(rs) - 0.2, "Yau: 2", color=INK, fontsize=10.5)
    ax.text(0.97, len(rs) - 0.2, "Choi–Wang: 1", color=INK2, fontsize=10.5, ha="right")
    ax.set_xlim(0.45, 260)
    ax.set_xlabel("λ₁(Σ/Γ), log scale")

    ax = fig.add_axes((0.61, 0.09, 0.36, 0.72))
    g = np.arange(0, 23)
    ax.step(g, (g + 3) // 2, where="mid", color=INK2, lw=1.8)
    ax.text(12.4, 8.0, "Yang–Yau upper bound", color=INK2, fontsize=10.5, ha="right")
    for r in rs:
        q = r["quotient"]
        y = q["lambda1"] * r["area"] / q["order"] / (8 * np.pi)
        ax.plot(q["genus"], y, "o", ms=10, color=COLORS[r["group"]], mec=BG, mew=1.6)
        if q["yang_yau"] > 0.8 or q["genus"] > 10:
            ax.annotate(f"{100 * q['yang_yau']:.0f}%", (q["genus"], y),
                        (0, 9) if q["genus"] == 6 else (0, -18),
                        textcoords="offset points", ha="center", color=INK, fontsize=10.5)
    for k, (g0, nm) in enumerate(short.items()):
        ax.plot([], [], "o", ms=9, color=COLORS[g0], label=nm)
    ax.legend(loc="upper left", fontsize=10.5)
    ax.set_xlabel("genus of the quotient surface")
    ax.set_title("λ₁ · area / 8π against the Yang–Yau bound")
    ax.set_ylim(0, 13)
    save(fig, "p6_quotient_spectra")


def gap():
    data = json.loads((ps.OUT / "gap.json").read_text())
    fig = plt.figure(figsize=(16, 9))
    text(fig, "The coordinate sector gives a lower bound close to the true first eigenvalue",
         "λ₁(Σ/Γ) ≥ ν − 2, where ν is the next eigenvalue of coordinate-type sections (computed). "
         "Hollow: the bound. Filled: λ₁. Percentages: bound / λ₁.")
    ax = fig.add_axes((0.2, 0.09, 0.74, 0.74))
    short = {"B4": "S³/Q₈", "F4": "S³/2T", "H4": "S³/2I (Poincaré)"}
    ys = np.arange(len(data))[::-1]
    for y, d in zip(ys, data):
        c, b, t = COLORS[d["group"]], d["nu"] - 2, d["lambda1"]
        ax.plot([b, t], [y, y], color=c, lw=2)
        ax.plot(b, y, "o", ms=11, mfc=BG, mec=c, mew=2.2)
        ax.plot(t, y, "o", ms=11, color=c, mec=BG, mew=1.6)
        ax.annotate(f"{b:.1f}", (b, y), (-12, 0), textcoords="offset points", ha="right",
                    va="center", color=INK2)
        ax.annotate(f"{t:.1f}   ({100 * b / t:.0f}%)", (t, y), (12, 0),
                    textcoords="offset points", va="center", color=INK)
    ax.axvline(2, color=INK, lw=1.6)
    ax.text(2.9, len(data) - 0.45, "Yau: 2", color=INK)
    ax.set_yticks(ys, [f"{short[d['group']]}, genus {d['genus']}" for d in data])
    ax.set_xlim(0, 118)
    ax.set_ylim(-0.6, len(data) - 0.1)
    ax.grid(axis="y", visible=False)
    ax.set_xlabel("eigenvalue")
    save(fig, "p7_gap_transfer")


def small():
    data = json.loads((ps.OUT / "small_nu.json").read_text())["lawson"]
    fig = plt.figure(figsize=(16, 9))
    text(fig, "On the Lawson surfaces ν falls with the genus, but levels off near 5",
         "ν of the Q₈-invariant Lawson surfaces of genus (p − 1)², computed. Target: ν ≥ 4. "
         "The approach to 5 is an observed trend, not a theorem.")
    ax = fig.add_axes((0.07, 0.1, 0.87, 0.73))
    d = [(r["p"], r["nu_odd"], r["genus"]) for r in data if r["Q8"]]
    c = COLORS["H4"]
    ax.plot([v[0] for v in d], [v[1] for v in d], "-o", color=c, lw=2, ms=11, mec=BG, mew=1.6)
    for p, v, g in d:
        ax.annotate(f"{v:.2f}\ngenus {g}", (p, v), (8, 10), textcoords="offset points", color=INK)
    ax.axhline(4, color=INK, lw=1.6)
    ax.text(20.9, 4.07, "target: 4", color=INK, ha="right")
    ax.axhline(5, color=INK2, lw=1.2, ls=(0, (5, 5)))
    ax.text(20.9, 4.78, "5: smallest value for unions of Clifford tori", color=INK2, ha="right")
    ax.set_xlim(1.2, 21.4)
    ax.set_ylim(3.5, 11)
    ax.set_xticks([v[0] for v in d])
    ax.set_xlabel("p")
    ax.set_ylabel("ν")
    save(fig, "p8_small_nu")


# ---------------------------------------------------------------- models

def models():
    import trimesh
    MOD.mkdir(exist_ok=True)

    def export(M, name, extra=None):
        F = M.faces.reshape(-1, 4)[:, 1:]
        c = (NODAL((M["u"] + 1) / 2) * 255).astype(np.uint8)
        t = trimesh.Trimesh(M.points, F, vertex_colors=c, process=False)
        t.export(MOD / f"{name}.stl")
        if extra is not None:
            e = trimesh.Trimesh(extra.points, extra.faces.reshape(-1, 4)[:, 1:], process=False)
            e.visual.vertex_colors = np.tile([240, 244, 255, 255], (len(e.vertices), 1))
            t = trimesh.util.concatenate([t, e])
        t.export(MOD / f"{name}.glb")
        print(name, len(F), "triangles")
    for k in (0, 1, 2):
        r = find("H4", k)
        S = Surface(r, 16)
        stab, v = cell_patches(S)
        R = centring(v)
        sc = 1 / np.linalg.norm(stereo(R @ ps.walls("H4")[1][0]))
        edges, _ = dodecahedron(S, R, sc)
        tubes = pv.merge([pv.Spline(e, 12).tube(radius=0.012, n_sides=10).triangulate()
                          for e in edges]).extract_surface(algorithm="dataset_surface")
        export(S.mesh(stab, R, sc), f"poincare_cell_genus{r['quotient']['genus']}", tubes)
    for g, k, cut in (("A4", 0, 9.0), ("B4", 0, 9.0), ("F4", 0, 4.0)):
        r = find(g, k)
        S = Surface(r, 16 if g == "A4" else 8)
        R = centring(ps.walls(g)[1][3])
        y = stereo(np.einsum("ij,wjk,tk->wti", R, S.W, S.x))
        keep = np.flatnonzero(np.linalg.norm(y, axis=2).max(1) < cut)
        export(S.mesh(keep, R), f"surface_{g}_genus{r['genus']}")


ALL = {"cells": cells, "hero": hero, "gallery": gallery, "ball": ball, "charts": charts, "gap": gap, "small": small,
       "models": models}
if __name__ == "__main__":
    names = [a for a in sys.argv[1:] if not a.startswith("--")] or list(ALL)
    for nm in names:
        ALL[nm]()
