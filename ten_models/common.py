"""Shared plotting, rendering, FEM and I/O helpers for the ten geometric models."""
import json
import sys
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402
from matplotlib.collections import PolyCollection  # noqa: E402
from matplotlib.colors import LinearSegmentedColormap, to_rgb  # noqa: E402
from PIL import Image  # noqa: E402
from scipy.sparse import coo_matrix  # noqa: E402

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "scripts"))  # lawson_spectrum.py (Plateau solver)

INK, INK2, GRID, AXIS = "#191919", "#666666", "#e7e7e7", "#c2c2c2"
BLUE, ORANGE, AQUA, RED = "#257de0", "#f47230", "#00b894", "#ec4647"
SEQ = LinearSegmentedColormap.from_list("seq", ["#cce3fd", "#84b9f3", "#338ced", "#1757ac",
                                                "#0e3d7e"])
DIV = LinearSegmentedColormap.from_list("div", ["#0f4a96", "#338ced", "#9dc8f7", "#efefef",
                                                "#f6b0ae", "#ec4647", "#98201f"])
plt.rcParams.update({
    "font.family": "sans-serif", "font.sans-serif": ["Helvetica Neue", "Arial", "DejaVu Sans"],
    "font.size": 11, "axes.edgecolor": AXIS, "axes.labelcolor": INK2, "axes.titlecolor": INK,
    "axes.titlesize": 12, "axes.titleweight": "bold", "axes.titlelocation": "left",
    "axes.titlepad": 10, "xtick.color": INK2, "ytick.color": INK2, "axes.linewidth": 0.8,
    "axes.spines.top": False, "axes.spines.right": False, "axes.grid": True, "grid.color": GRID,
    "grid.linewidth": 0.8, "axes.axisbelow": True, "legend.frameon": False,
    "legend.labelcolor": INK2, "lines.linewidth": 2, "lines.solid_capstyle": "round",
    "figure.facecolor": "white", "savefig.facecolor": "white", "mathtext.fontset": "dejavusans"})


# ---------------------------------------------------------------------------- figures and files
def figure(title, subtitle, size=(16, 6.4)):
    fig = plt.figure(figsize=size)
    fig.text(0.025, 1 - 0.28 / size[1], title, fontsize=17, fontweight="bold", color=INK, va="top")
    fig.text(0.025, 1 - 0.68 / size[1], subtitle, fontsize=11.5, color=INK2, va="top",
             linespacing=1.45)
    return fig


def save(fig, name, dpi=150):
    """Render at twice the resolution and downsample (removes seams between tiny polygons)."""
    out = HERE / "figures" / f"{name}.png"
    out.parent.mkdir(exist_ok=True)
    fig.savefig(out, dpi=2 * dpi)
    plt.close(fig)
    with Image.open(out) as im:
        im.convert("RGB").resize((im.width // 2, im.height // 2), Image.LANCZOS).save(
            out, optimize=True)
    print("figure: figures/" + name + ".png")


def run(name, compute, draw):
    """`python3 mXX.py` computes, stores and draws; `--plot` redraws from the stored data."""
    if "--plot" not in sys.argv:
        dump(name, compute())
    draw(json.loads((HERE / "data" / f"{name}.json").read_text()))


def dump(name, data):
    def conv(o):
        if isinstance(o, np.ndarray):
            return o.tolist()
        if isinstance(o, np.generic):
            return o.item()
        raise TypeError(type(o))
    (HERE / "data").mkdir(exist_ok=True)
    (HERE / "data" / f"{name}.json").write_text(json.dumps(data, indent=1, default=conv) + "\n")
    print("data: data/" + name + ".json")


def ref_line(ax, value, label, axis="y", side="right", dy=3, dx=5):
    """Dashed reference line that ends in its own name and number."""
    kw = dict(color=INK2, lw=1.3, ls=(0, (6, 4)), zorder=1.5)
    if axis == "y":
        ax.axhline(value, **kw)
        x, ha = (0.995, "right") if side == "right" else (0.008, "left")
        ax.annotate(label, (x, value), xycoords=("axes fraction", "data"), ha=ha,
                    va="bottom" if dy >= 0 else "top", xytext=(0, dy),
                    textcoords="offset points", color=INK2, fontsize=9.5)
    else:
        ax.axvline(value, **kw)
        ax.annotate(label, (value, 0.985), xycoords=("data", "axes fraction"),
                    ha="left" if dx >= 0 else "right", va="top", xytext=(dx, 0),
                    textcoords="offset points", color=INK2, fontsize=9.5)


# ------------------------------------------------------------------------------------ rendering
def view_matrix(azim=30, elev=20):
    a, e = np.radians(azim), np.radians(elev)
    f = np.array([np.cos(e) * np.cos(a), np.cos(e) * np.sin(a), np.sin(e)])  # towards the eye
    r = np.array([-np.sin(a), np.cos(a), 0.0])
    return np.array([r, np.cross(f, r), f])


def stereo(X, pole=3):
    """Stereographic projection S^3 -> R^3 from the point e_pole."""
    keep = [i for i in range(4) if i != pole]
    return X[:, keep] / np.maximum(1 - X[:, [pole]], 1e-9)


def render_mesh(ax, V, T, values=None, cmap=DIV, vmin=None, vmax=None, view=(30, 20), alpha=1.0,
                color="#9dc8f7", ambient=0.45, clip=None):
    """Painter's-algorithm renderer: orthographic, two-sided Lambert shading, soft highlight."""
    P = V @ view_matrix(*view).T
    if values is not None:
        f = np.asarray(values) if len(values) == len(T) else np.asarray(values)[T].mean(1)
    if clip is not None:
        ok = np.linalg.norm(V[T], axis=2).max(1) < clip
        T = T[ok]
        f = f[ok] if values is not None else None
    A, B, C = P[T[:, 0]], P[T[:, 1]], P[T[:, 2]]
    N = np.cross(B - A, C - A)
    N /= np.maximum(np.linalg.norm(N, axis=1, keepdims=True), 1e-300)
    light = np.array([-0.35, 0.55, 0.76])
    half = light + np.array([0, 0, 1.0])
    spec = np.abs(N @ (half / np.linalg.norm(half))) ** 40
    if values is None:
        base = np.tile(to_rgb(color), (len(T), 1))
    else:
        lo = f.min() if vmin is None else vmin
        hi = f.max() if vmax is None else vmax
        base = cmap(np.clip((f - lo) / (hi - lo + 1e-300), 0, 1))[:, :3]
    shade = ambient + (1 - ambient) * np.abs(N @ light)
    rgb = np.clip(base * shade[:, None] + 0.18 * spec[:, None], 0, 1)
    o = np.argsort(A[:, 2] + B[:, 2] + C[:, 2])
    solid = alpha == 1
    ax.add_collection(PolyCollection(
        np.stack([A, B, C], 1)[o][:, :, :2], facecolors=np.c_[rgb[o], np.full(len(o), alpha)],
        edgecolors="face" if solid else "none", linewidths=0.3 if solid else 0,
        antialiased=solid))
    ax.set_aspect("equal")
    ax.autoscale_view()
    ax.axis("off")
    return P


def draw_lines(ax, lines, view, color=INK, lw=0.9, alpha=1.0, zorder=3):
    R = view_matrix(*view)
    for L in lines:
        Q = np.asarray(L) @ R.T
        ax.plot(Q[:, 0], Q[:, 1], color=color, lw=lw, alpha=alpha, zorder=zorder)


# --------------------------------------------------------------------------- P1 finite elements
def fem(X, T, w=None, nv=None):
    """Weighted cotangent stiffness and consistent mass matrices of a triangulated surface in R^d.
    X may hold one row per triangle corner index used in T; nv is the number of unknowns."""
    nv = len(X) if nv is None else nv
    w = np.ones(len(T)) if w is None else w
    e = [X[T[:, 2]] - X[T[:, 1]], X[T[:, 0]] - X[T[:, 2]], X[T[:, 1]] - X[T[:, 0]]]
    g11, g22, g12 = (e[2] ** 2).sum(1), (e[1] ** 2).sum(1), -(e[2] * e[1]).sum(1)
    A = 0.5 * np.sqrt(np.maximum(g11 * g22 - g12 ** 2, 1e-300))
    I, J, KV, MV = [], [], [], []
    for a in range(3):
        for b in range(3):
            I.append(T[:, a])
            J.append(T[:, b])
            KV.append(w * (e[a] * e[b]).sum(1) / (4 * A))
            MV.append(w * A * (2 if a == b else 1) / 12)
    I, J = np.concatenate(I), np.concatenate(J)
    K = coo_matrix((np.concatenate(KV), (I, J)), (nv, nv)).tocsr()
    M = coo_matrix((np.concatenate(MV), (I, J)), (nv, nv)).tocsr()
    return K, M, A
