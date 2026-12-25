"""Figures and 3D models of the polyhedral attack.

    python3 numerics/polyhedral_figures.py [name ...]    # all by default
Figures go to visuals_polyhedral/ (4K), models to models_polyhedral/ (GLB and STL).
"""
import json
import sys
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402
import pyvista as pv  # noqa: E402
import trimesh  # noqa: E402
from matplotlib.colors import LinearSegmentedColormap  # noqa: E402

sys.path.insert(0, str(Path(__file__).resolve().parent))
import polyhedral_yau as py  # noqa: E402

pv.OFF_SCREEN = True
ROOT = Path(__file__).resolve().parent.parent
VIS, MOD = ROOT / "visuals_polyhedral", ROOT / "models_polyhedral"
BG, INK, INK2, GRID = "#0c0f16", "#efefef", "#a6abb5", "#262b36"
BLUE, ORANGE, AQUA, MAGENTA, YELLOW = "#338ced", "#e76624", "#00a888", "#e24d8b", "#d28e05"
RED = "#eb6263"
DIV = LinearSegmentedColormap.from_list("div", ["#7cc4ff", "#338ced", "#1c4f8f", "#3a3f4a",
                                                "#a33c12", "#e76624", "#ffb489"])
SEQ = LinearSegmentedColormap.from_list("seq", ["#10294a", "#1757ac", "#338ced", "#84b9f3",
                                                "#e2f0ff"])
plt.rcParams.update({
    "font.family": "DejaVu Sans", "font.size": 11, "figure.facecolor": BG, "axes.facecolor": BG,
    "savefig.facecolor": BG, "text.color": INK, "axes.labelcolor": INK2, "axes.edgecolor": GRID,
    "axes.titlecolor": INK, "axes.titlesize": 12.5, "axes.titleweight": "bold",
    "axes.titlelocation": "left", "axes.titlepad": 10, "xtick.color": INK2, "ytick.color": INK2,
    "axes.spines.top": False, "axes.spines.right": False, "axes.grid": True, "grid.color": GRID,
    "grid.linewidth": 0.8, "axes.axisbelow": True, "legend.frameon": False,
    "legend.labelcolor": INK2, "lines.linewidth": 2})


def figure(title, sub, size=(16, 9)):
    fig = plt.figure(figsize=size)
    fig.text(0.025, 1 - 0.3 / size[1], title, fontsize=20, fontweight="bold", va="top")
    fig.text(0.025, 1 - 0.78 / size[1], sub, fontsize=12, color=INK2, va="top", linespacing=1.5)
    return fig


def save(fig, name):
    VIS.mkdir(exist_ok=True)
    fig.savefig(VIS / f"{name}.png", dpi=240)
    plt.close(fig)
    print("figure", name)


# --------------------------------------------------------------------------- 3D helpers
def stereo_from(pole):
    """Stereographic projection of S^3 from the point `pole`."""
    pole = pole / np.linalg.norm(pole)
    B = np.linalg.svd(pole[None])[2][1:]
    return lambda X: (X @ B.T) / (1 - X @ pole)[:, None]


def unit(X):
    return X / np.linalg.norm(X, axis=-1, keepdims=True)


def fan(V, F, k):
    """Subdivide planar k-gons into rings and project them to the sphere."""
    P = V[F]                                        # faces x sides x dim
    c, q = P.mean(1, keepdims=True), P.shape[1]
    t = np.arange(k) / k
    edge = P[:, :, None] * (1 - t)[:, None] + np.roll(P, -1, 1)[:, :, None] * t[:, None]
    ring = edge.reshape(len(F), q * k, -1)
    X = np.concatenate([c] + [c + (ring - c) * r / k for r in range(1, k + 1)], 1)
    m, tri = q * k, []
    a = np.arange(m)
    b = (a + 1) % m
    tri.append(np.c_[np.zeros(m, int), 1 + a, 1 + b])
    for r in range(k - 1):
        i, o = 1 + r * m, 1 + (r + 1) * m
        tri += [np.c_[i + a, o + a, o + b], np.c_[i + a, o + b, i + b]]
    T = np.concatenate(tri)
    T = (T[None] + (np.arange(len(F)) * X.shape[1])[:, None, None]).reshape(-1, 3)
    return unit(X.reshape(-1, V.shape[1])), T


def poly(X, T):
    return pv.PolyData(X, np.c_[np.full(len(T), 3), T].ravel())


def arcs3(V, E, proj, k=9):
    """Great arcs of a net as polylines in R^3."""
    t = np.linspace(0, 1, k)[None, :, None]
    X = unit(V[E[:, 0]][:, None] * (1 - t) + V[E[:, 1]][:, None] * t)
    Y = proj(X.reshape(-1, 4))
    n = len(E)
    cells = np.c_[np.full(n, k), np.arange(n * k).reshape(n, k)].ravel()
    pd = pv.PolyData()
    pd.points, pd.lines = Y, cells
    return pd


def shot(add, size=(1900, 1900), view=(1, 0.7, 0.55), zoom=1.45, light=1.0):
    pl = pv.Plotter(off_screen=True, window_size=size, lighting="none")
    pl.set_background(BG)
    for pos, col, i in (((4, 3, 6), "#fff4e6", 0.95), ((-6, 2, 2), "#cfe2ff", 0.55),
                        ((1, -6, -3), "#ffd9ec", 0.4)):
        pl.add_light(pv.Light(position=pos, focal_point=(0, 0, 0), color=col,
                              intensity=i * light, light_type="scene light"))
    pl.add_light(pv.Light(light_type="headlight", intensity=0.35 * light))
    add(pl)
    pl.enable_anti_aliasing("ssaa")
    pl.view_vector(view)
    pl.camera.zoom(zoom)
    im = pl.screenshot(return_img=True)
    pl.close()
    return im


def image(fig, box, im, title=None, sub=None):
    ax = fig.add_axes(box)
    ax.imshow(im, interpolation="lanczos")
    ax.axis("off")
    if title:
        ax.set_title(title, fontsize=13.5)
    if sub:
        ax.text(0, -0.02, sub, transform=ax.transAxes, va="top", color=INK2, fontsize=10.5,
                linespacing=1.45)
    return ax


def rgba(c):
    return (np.array(matplotlib.colors.to_rgba(c)) * 255).astype(np.uint8)


def export(name, parts, stl=None, scale=1.0):
    """GLB with one coloured mesh per part; STL (single solid) if a closed mesh is given."""
    MOD.mkdir(exist_ok=True)
    sc = trimesh.Scene()
    for i, (X, T, c) in enumerate(parts):
        m = trimesh.Trimesh(X * scale, T, process=False)
        m.visual = trimesh.visual.TextureVisuals(material=trimesh.visual.material.PBRMaterial(
            baseColorFactor=rgba(c), metallicFactor=0.1, roughnessFactor=0.45, doubleSided=True))
        sc.add_geometry(m, node_name=f"part{i}")
    sc.export(MOD / f"{name}.glb")
    if stl is not None:
        stl.apply_scale(scale)
        assert stl.is_watertight, name
        stl.export(MOD / f"{name}.stl")
    print("model", name)


# --------------------------------------------------------------------------- Coxeter surfaces
COL = {0: BLUE, 1: ORANGE, 2: AQUA, 3: MAGENTA}


def surface(name, k, split=((0, 1), (2, 3))):
    V, nbr, faces, om = py.coxeter(name, split)
    D = unit(np.linalg.inv(py.walls(*py.GROUPS[name])).T)
    pole = D[np.argmin((V @ D.T).max(0))]
    proj = stereo_from(pole)
    parts = []
    for i, (ab, F) in enumerate(sorted(faces.items())):
        X, T = fan(V, F, k)
        parts.append((proj(X), T, COL[i], F.shape[1], len(F)))
    E = np.array([(v, w) for v in range(len(V)) for w in nbr[v] if v < w])
    return V, E, parts, proj


def v1():
    fig = figure("Balanced polyhedral surfaces of genus 6, 17, 73 and 601 in S³",
                 "First eigenvalue of every edge net: exactly 1. Built from the reflection groups A₄, B₄, F₄, H₄: four types of faces, colour = "
                 "type, white = the balanced net of great arcs. Stereographic projection.\n"
                 "Each net has exactly one negative direction and nullity 4, so Yau’s equality "
                 "holds for the net.", (16, 17.2))
    for i, (g, k, w) in enumerate((("A4", 14, .012), ("B4", 10, .0085), ("F4", 7, .0055),
                                   ("H4", 4, .0022))):
        V, E, parts, proj = surface(g, k)
        size = max(np.linalg.norm(p[0], axis=1).max() for p in parts)

        def add(pl):
            for X, T, c, *_ in parts:
                m = poly(X / size, T).clean().compute_normals(auto_orient_normals=False)
                pl.add_mesh(m, color=c, smooth_shading=True, specular=0.45, specular_power=25,
                            ambient=0.12)
            pl.add_mesh(arcs3(V, E, lambda X: proj(X) / size).tube(radius=w, n_sides=8),
                        color="#fff7ea", specular=0.4, ambient=0.2)
        im = shot(add, zoom=1.6)
        genus = {"A4": 6, "B4": 17, "F4": 73, "H4": 601}[g]
        count = {}
        for *_, n, c in parts:
            count[n] = count.get(n, 0) + c
        kinds = " · ".join(f"{c} {dict([(4, 'squares and rectangles'), (6, 'hexagons'), (8, 'octagons')])[n]}"
                           for n, c in sorted(count.items()))
        image(fig, [0.02 + 0.49 * (i % 2), 0.485 - 0.455 * (i // 2), 0.47, 0.395], im,
              f"{g[0]}{'₀₁₂₃₄'[int(g[1])]} · genus {genus} · {len(V):,} vertices".replace(",", " "), kinds)
    save(fig, "v1_skew_polyhedra")


def torus_tiles(n, m, k):
    a, b = (2 * np.pi * (np.arange(N) + 0.5) / N for N in (n, m))
    V = np.c_[np.repeat(np.c_[np.cos(a), np.sin(a)], m, 0),
              np.tile(np.c_[np.cos(b), np.sin(b)], (n, 1))] / np.sqrt(2)
    ix = lambda i, j: (i % n) * m + j % m
    I, J = (x.ravel() for x in np.meshgrid(np.arange(n), np.arange(m), indexing="ij"))
    F = np.c_[ix(I, J), ix(I + 1, J), ix(I + 1, J + 1), ix(I, J + 1)]
    E = np.r_[np.c_[ix(I, J), ix(I + 1, J)], np.c_[ix(I, J), ix(I, J + 1)]]
    return V, F, E, fan(V, F, k)


def v2():
    fig = figure("Polyhedral Clifford tori: Yau’s equality holds for every N × M grid, not only "
                 "in the limit",
                 "Edge graph of the N × M duoprism on the torus S¹ × S¹ ⊂ S³. Colour: the "
                 "coordinate x₁ − x₄, a first eigenfunction.\nThe equality for all N, M ≥ 3 is "
                 "proved in Lean (duoprismNet_gap).", (16, 14.6))
    proj = stereo_from(np.array([0, 0, 1.0, 0]))
    for i, (n, m) in enumerate(((3, 3), (5, 4), (12, 12), (96, 96))):
        V, F, E, (X, T) = torus_tiles(n, m, {3: 22, 5: 16, 12: 7, 96: 1}[n])

        def add(pl):
            me = poly(proj(X), T)
            me["u"] = X[:, 0] - X[:, 3]
            me = me.clean(tolerance=1e-9).compute_normals(auto_orient_normals=True,
                                                         split_vertices=n < 96, feature_angle=25)
            pl.add_mesh(me, scalars="u", cmap=DIV, clim=(-1, 1), smooth_shading=True,
                        specular=0.4, specular_power=22, ambient=0.15, show_scalar_bar=False)
            if n < 96:
                pl.add_mesh(arcs3(V, E, proj, 25).tube(radius=0.022, n_sides=12), color="#fff7ea",
                            specular=0.4, ambient=0.2)
        ax3 = np.cross(*(proj(np.eye(4)[[0, 1]])))       # axis of revolution
        side = proj(np.array([[1, 0, 0, -1.0]]) / np.sqrt(2))[0]
        im = shot(add, (1900, 1560), view=ax3 * 1.1 + 0.55 * np.cross(ax3, side) - 0.25 * side,
                  zoom=1.3)
        image(fig, [0.015 + 0.495 * (i % 2), 0.47 - 0.455 * (i // 2), 0.475, 0.405], im,
              f"{n} × {m}" if n < 96 else "Clifford torus (limit)")
    save(fig, "v2_duoprism_tori")


ARCS = [("Clifford S² × S¹", 1, 1, "clifford", 0), ("Exotic S³ (Hsiang)", 1, 1, "exchange", -1),
        ("S² × S¹, first mirror arc", 1, 1, "mirror", -1),
        ("S⁴ × S¹, mirror arc", 3, 1, "mirror", -1)]


def full_arc(m1, m2, kind, which, n=901):
    """Whole profile (x1, x2, x3), pinching parameter and generating curves P, Q."""
    if kind == "clifford":
        eps = np.arctan(np.sqrt(m2 / (1 + m1))) * (1 - 1e-7)
    else:
        eps = sorted(py.arcs(m1, m2, kind))[which]
    b = py.body(eps, m1, m2, n)
    x, a, P, Q = b["x"], b["pinch"], np.array(b["P"]), np.array(b["Q"])
    sh = (P[1, -1] + Q[1, -1]) / 2
    P[1] -= sh
    Q[1] -= sh
    if kind == "exchange":                          # symmetry (x1, x2, x3) -> (x2, x1, -x3)
        flip = lambda c: np.array([c[0, ::-1], -c[1, ::-1]])
        P, Q = np.c_[P, flip(Q)], np.c_[Q, flip(P)]
        x = np.c_[x, np.array([x[1], x[0], -x[2]])[:, ::-1]]
        a = np.r_[a, 1 - a[::-1]]
    else:
        flip = lambda c: np.array([c[0, ::-1], -c[1, ::-1]])
        P, Q = np.c_[P, flip(P)], np.c_[Q, flip(Q)]
        x = np.c_[x, np.array([x[0], x[1], -x[2]])[:, ::-1]]
        a = np.r_[a, a[::-1]]
    return dict(eps=eps, x=x, a=np.clip(a, 0, 1), P=P, Q=Q)


def hull3(P, Q, step=3):
    p, q = P[:, ::step], Q[:, ::step]
    z = lambda c: np.zeros(c.shape[1])
    X = np.r_[np.c_[z(p), p[0], p[1]], np.c_[z(p), -p[0], p[1]], np.c_[q[0], z(q), q[1]],
              np.c_[-q[0], z(q), q[1]]]
    return trimesh.convex.convex_hull(np.unique(np.round(X, 5), axis=0))


def ruled(mesh, size):
    m = mesh.subdivide_to_size(size, max_iter=14)
    a, b = abs(m.vertices[:, 0]), abs(m.vertices[:, 1])
    return m, a / np.maximum(a + b, 1e-9)


def v3():
    fig = figure("The convex body behind a minimal hypersurface",
                 "Slice of the body K whose area measure on Σ is a multiple of the metric of Σ. It "
                 "is the convex hull of two curves in orthogonal planes: blue P and orange Q.\n"
                 "The Alexandrov–Fenchel inequality for K is exactly λ₁(Σ) ≥ n. The hull is convex "
                 "because Σ is pinched (Lean: pinched_of_arc, exists_polar_body).", (16, 16.4))
    for i, (name, m1, m2, kind, w) in enumerate(ARCS):
        A = full_arc(m1, m2, kind, w)
        P, Q = A["P"], A["Q"]

        def add(pl):
            m, u = ruled(hull3(P, Q), 0.06)
            me = poly(np.array(m.vertices), np.array(m.faces))
            me["u"] = u
            pl.add_mesh(me.compute_normals(split_vertices=True, feature_angle=30), scalars="u",
                        cmap=DIV, clim=(0, 1), smooth_shading=True, specular=0.5,
                        specular_power=30, ambient=0.15, show_scalar_bar=False)
            z = np.zeros(P.shape[1])
            for s in (1, -1):
                pl.add_mesh(pv.lines_from_points(np.c_[z, s * P[0], P[1]]).tube(radius=0.017),
                            color="#7cc4ff", ambient=0.35)
                pl.add_mesh(pv.lines_from_points(np.c_[s * Q[0], z, Q[1]]).tube(radius=0.017),
                            color="#ffb489", ambient=0.35)
        im = shot(add, view=(1, 0.75, 0.5), zoom=1.5 if m1 < 3 else 1.28)
        image(fig, [0.015 + 0.495 * (i % 2), 0.455 - 0.452 * (i // 2), 0.475, 0.405], im, name,
              f"n = {m1 + m2 + 1}, start angle ε = {A['eps']:.4f}")
    save(fig, "v3_polar_bodies")


def v4():
    from matplotlib.collections import LineCollection
    fig = figure("Pinching: the profile curvature never leaves the interval between the two orbit "
                 "curvatures",
                 "Colour: position a of κ between −c₂ (a = 1) and c₁ (a = 0) for the symmetry "
                 "O(2) × O(2), n = 3. All arcs that start below the Clifford angle stay in [0, 1] "
                 "up to the equator.", (16, 9))
    ax = fig.add_axes([0.05, 0.1, 0.36, 0.7])
    names = []
    for kind, w in (("clifford", 0), ("exchange", -1), ("mirror", -1), ("exchange", 0),
                    ("mirror", 0))[:3]:
        A = full_arc(1, 1, kind, w)
        ph, z = np.degrees(np.arctan2(A["x"][1], A["x"][0])), A["x"][2]
        pts = np.c_[ph, z]
        lc = LineCollection(np.stack([pts[:-1], pts[1:]], 1), array=A["a"][:-1], cmap=DIV,
                            clim=(0, 1), lw=3.2, capstyle="round")
        ax.add_collection(lc)
        names.append((A["eps"], kind))
    for y, l in ((0.71, "Clifford"), (0.925, "exotic S³"), (1.025, "S² × S¹")):
        ax.text(72, y, l, ha="center", va="bottom" if y > 1 else "top", fontsize=9.5)
    ax.set(xlim=(-2, 92), ylim=(-1.05, 1.1), xticks=(0, 45, 90), xlabel="angle between the axes (°)",
           ylabel="height x₃", title="Closed embedded arcs in the quotient")
    ax.axhline(0, color=INK2, lw=1, ls=(0, (6, 4)))
    ax.text(91, 0.02, "equator", ha="right", va="bottom", color=INK2, fontsize=9.5)
    ax2 = fig.add_axes([0.5, 0.1, 0.4, 0.7])
    E, M, _ = py.pinching_map(1, 1, 90, 260)
    im = ax2.pcolormesh(np.linspace(0, 1, 260), np.degrees(E), M, cmap=DIV, vmin=0, vmax=1,
                        shading="gouraud", rasterized=True)
    for e, kind in names[1:]:
        ax2.axhline(np.degrees(e), color=INK, lw=1.2, ls="-" if kind == "exchange" else (0, (5, 3)))
        ax2.text(0.99, np.degrees(e) + 0.25, "exotic S³" if kind == "exchange" else "S² × S¹",
                 ha="right", va="bottom", fontsize=9.5)
    ax2.set(xlabel="arc length from the axis to the equator (fraction)",
            ylabel="start angle ε (°)", title="All start angles below Clifford (35.26°)")
    ax2.grid(False)
    cb = fig.colorbar(im, cax=fig.add_axes([0.925, 0.1, 0.013, 0.7]))
    cb.outline.set_visible(False)
    cb.set_label("a = 0: κ = c₁          a = 1: κ = −c₂")
    save(fig, "v4_pinching")


def revolution(r, z, cut=1.5 * np.pi, k=160):
    t = np.linspace(0, cut, k)
    X = np.stack([r[:, None] * np.cos(t), r[:, None] * np.sin(t),
                  np.repeat(z[:, None], k, 1)], -1)
    g = pv.StructuredGrid(*np.moveaxis(X[:, :, None], -1, 0))
    return g


def v5():
    fig = figure("Two convex shadows",
                 "Every embedded arc-type minimal hypersurface with symmetry O(p+1) × O(q+1) casts "
                 "two convex shadows: both radii are concave functions of the height (Lean: "
                 "convex_shadows).\nΣ is the part of the sphere that lies on the boundary of both "
                 "convex cylinders. Colour of the surfaces: pinching parameter a.", (16, 15))
    for i, (name, m1, m2, kind, w) in enumerate((ARCS[1], ARCS[2])):
        A = full_arc(m1, m2, kind, w)
        x, a = A["x"], A["a"]
        ax = fig.add_axes([0.06, 0.5 - 0.455 * i, 0.27, 0.34])
        for j, c in ((0, BLUE), (1, ORANGE)):
            ax.plot(x[2], x[j], color=c, label=("first", "second")[j] + " radius")
            ax.fill_between(x[2], 0, x[j], color=c, alpha=0.13, lw=0)
        ax.legend(loc="upper left", ncols=2)
        ax.set(xlabel="height x₃", xlim=(-1.02, 1.02), ylim=(0, 1.12), title=name)
        for j, c in ((0, BLUE), (1, ORANGE)):
            def add(pl):
                g = revolution(x[j], x[2])
                g["a"] = np.tile(a, 160)
                pl.add_mesh(g, scalars="a", cmap=DIV, clim=(0, 1), smooth_shading=True,
                            specular=0.4, ambient=0.18, show_scalar_bar=False)
                z = np.zeros(len(a))
                for rim in (np.c_[x[j], z, x[2]], np.c_[z, -x[j], x[2]]):
                    pl.add_mesh(pv.lines_from_points(rim).tube(radius=0.012), color=c, ambient=0.4)
            im = shot(add, (1500, 1500), view=(1, -0.55, 0.45), zoom=1.45)
            image(fig, [0.36 + 0.32 * j, 0.47 - 0.455 * i, 0.31, 0.38], im,
                  ("first" if j == 0 else "second") + " shadow, a quarter removed")
    save(fig, "v5_convex_shadows")


def v6():
    fig = figure("Balanced and two-piece is not enough",
                 "Two triangles in orthogonal planes of ℝ⁴, all 15 arcs. The net is balanced for "
                 "all weights, and every hemisphere cuts it in a connected set.\nBut if the links "
                 "are weaker than t = ω₃/√(ω₁ω₂) = 1, there is a second negative direction and "
                 "λ₁ < 1 (Lean: triangleNet_indexOne_iff).", (16, 9))
    t = 2 * np.pi * np.arange(3) / 3 + 0.5
    Z = np.zeros(3)
    V = np.r_[np.c_[np.cos(t), np.sin(t), Z, Z], np.c_[Z, Z, np.cos(t + .3), np.sin(t + .3)]]
    # project from the point of S^3 farthest from the net
    t = np.linspace(0, 1, 40)[:, None]
    N = unit(np.concatenate([V[i] * (1 - t) + V[j] * t for i in range(6) for j in range(i)]))
    cand = unit(np.random.default_rng(0).normal(size=(20000, 4)))
    proj = stereo_from(cand[np.argmin((cand @ N.T).max(1))])
    groups = (([(0, 1), (1, 2), (0, 2)], BLUE, .05), ([(3, 4), (4, 5), (3, 5)], ORANGE, .05),
              ([(i, j) for i in range(3) for j in range(3, 6)], "#8b919e", .02))

    def add(pl):
        for E, c, r in groups:
            for e in E:
                pl.add_mesh(arcs3(V, np.array([e]), proj, 60).tube(radius=r, n_sides=24), color=c,
                            specular=0.5, ambient=0.2)
        for X in proj(V):
            pl.add_mesh(pv.Sphere(radius=0.11, center=X, theta_resolution=60, phi_resolution=60),
                        color="#fff7ea", specular=0.5, ambient=0.2)
    image(fig, [0.01, 0.02, 0.47, 0.78], shot(add, view=(0.2, 1, 0.5), zoom=1.4))
    ax = fig.add_axes([0.55, 0.12, 0.41, 0.63])
    x = np.linspace(0, 2, 200)
    ax.plot(x, -3 * (1 + x), color=BLUE)
    ax.plot(x, -3 * (1 - x), color=ORANGE)
    ax.axhline(0, color=INK2, lw=1)
    ax.axvline(1, color=INK2, lw=1.2, ls=(0, (6, 4)))
    ax.axvspan(0, 1, color=RED, alpha=0.10, lw=0)
    ax.text(0.5, 3.1, "two negative directions\nλ₁ < 1: equality fails", ha="center", va="top")
    ax.text(1.5, -1.2, "one negative direction\nλ₁ = 1", ha="center", va="top")
    ax.text(1.55, -8.3, "constants, −3(1 + t)", ha="right", va="top", color=INK2)
    ax.text(1.04, 3.2, "triangle against\ntriangle, −3(1 − t)", ha="left", va="top", color=INK2)
    ax.set(xlim=(0, 2), ylim=(-9.3, 3.4), xlabel="strength of the links t = ω₃/√(ω₁ω₂)",
           title="Nonzero eigenvalues of the vertex form (ω₁ = ω₂ = 1)")
    save(fig, "v6_countermodel")


def v7():
    R = json.loads((ROOT / "results_polyhedral" / "polyhedral.json").read_text())["isoparametric"]
    fig = figure("One convex body gives almost all of λ₁ = n for isoparametric hypersurfaces",
                 "Lower bound for λ₁/n from the hull of the two focal manifolds. It is sharp for "
                 "g = 2 and well above Choi–Wang’s 1/2. The true value is 1 (Tang–Yan).", (16, 9))
    ax = fig.add_axes([0.17, 0.09, 0.78, 0.74])
    y = -np.arange(len(R), dtype=float)
    y -= np.array([r["g"] for r in R]) * 0.25
    v = np.array([r["bound"] / r["n"] for r in R])
    ax.hlines(y, 0.5, v, color=BLUE, lw=2.4, alpha=0.55)
    ax.plot(v, y, "o", ms=11, color=BLUE, mec=BG, mew=2, ls="")
    for yy, vv, r in zip(y, v, R):
        ax.text(vv - 0.012, yy + 0.2, f"{r['bound']:.3f} of {r['n']}", ha="right", va="bottom", fontsize=9.5)
    ax.set_yticks(y, [f"g = {r['g']},  m = ({r['m1']}, {r['m2']})" for r in R])
    for c, l in ((0.5, "Choi–Wang"), (1, "truth")):
        ax.axvline(c, color=INK2, lw=1.4, ls=(0, (6, 4)))
        ax.text(c + 0.004, 0.45, l, color=INK2, va="bottom")
    ax.set(xlim=(0.48, 1.05), ylim=(y[-1] - 0.7, 1.1), xlabel="λ₁ / n")
    ax.grid(axis="y", visible=False)
    save(fig, "v7_isoparametric")


def m1():
    for g, k in (("A4", 9), ("B4", 6), ("F4", 4)):
        *_, parts, proj = surface(g, k)
        size = max(np.linalg.norm(p[0], axis=1).max() for p in parts)
        off, X, T = 0, [], []
        for x, t, *_ in parts:
            X.append(x)
            T.append(t + off)
            off += len(x)
        X, T = np.concatenate(X), np.concatenate(T)
        _, ix, inv = np.unique(np.round(X, 7), axis=0, return_index=True, return_inverse=True)
        solid = trimesh.Trimesh(X[ix], inv.ravel()[T], process=False)
        solid.fix_normals()
        genus = 1 - solid.euler_number // 2
        assert genus == {"A4": 6, "B4": 17, "F4": 73}[g], genus
        export(f"skew_{g}_genus{genus}", [(x, t, c) for x, t, c, *_ in parts], solid, 50 / size)


def m2():
    for (_, m1_, m2_, kind, w), name in zip(ARCS, ("clifford", "exotic_S3", "S2xS1", "S4xS1")):
        A = full_arc(m1_, m2_, kind, w)
        solid = hull3(A["P"], A["Q"], 2)
        m, u = ruled(solid, 0.14)
        cen = u[m.faces].mean(1)
        k = np.clip((cen * 10).astype(int), 0, 9)
        sub = [(m.submesh([np.where(k == i)[0]], append=True), DIV(i / 10 + .05))
               for i in range(10) if (k == i).any()]
        export(f"polar_body_{name}", [(p.vertices, p.faces, c) for p, c in sub], solid, 40)


def m3():
    for n, m in ((3, 3), (5, 4), (12, 12)):
        V, F, E, (X, T) = torus_tiles(n, m, 10)
        Y = stereo_from(np.array([0, 0, 1.0, 0]))(X)
        u = (X[:, 0] - X[:, 3])[T].mean(1)
        c = np.clip(((u + 1) / 2 * 12).astype(int), 0, 11)
        _, ix, inv = np.unique(np.round(Y, 8), axis=0, return_index=True, return_inverse=True)
        solid = trimesh.Trimesh(Y[ix], inv.ravel()[T], process=False)
        solid.fix_normals()
        export(f"duoprism_{n}x{m}", [(Y, T[c == i], DIV((i + .5) / 12)) for i in range(12)
                                     if (c == i).any()], solid, 20)


ALL = {n: f for n, f in list(globals().items()) if n[0] in "vm" and n[1:].isdigit()}
if __name__ == "__main__":
    for n in sys.argv[1:] or ALL:
        ALL[n]()
