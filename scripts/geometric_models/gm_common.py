"""Shared helpers for the geometric-model experiments (paths, style, Lawson meshes, plots)."""
import json
import sys
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
RES, VIS = ROOT / "results_geometric", ROOT / "visuals_geometric"
BLUE, ORANGE, GREEN, RED, GREY = "#2563a8", "#d9761a", "#2a8a57", "#c0343a", "#777777"
plt.rcParams.update({"font.size": 10, "axes.grid": True, "grid.alpha": 0.25,
                     "axes.spines.top": False, "axes.spines.right": False,
                     "axes.titlesize": 11, "legend.frameon": False})


def save(name, data, fig):
    RES.mkdir(exist_ok=True)
    VIS.mkdir(exist_ok=True)

    def conv(o):
        return o.tolist() if hasattr(o, "tolist") else str(o)
    (RES / f"{name}.json").write_text(json.dumps(data, indent=1, default=conv) + "\n")
    fig.savefig(VIS / f"{name}.png", dpi=200, bbox_inches="tight", facecolor="white")
    print("saved", name)


def lawson(m, k, n=16):
    """Closed triangulated Lawson surface xi_{m,k} (solver: scripts/lawson_spectrum.py)."""
    from lawson_spectrum import assemble, solve_quad
    s = assemble(solve_quad(m, k, n))
    return s["X"], s["T"]


def closed_rot(H, r0, lobes, nr=40, nphi=96):
    """Triangulated closed rotational surface made of `lobes` profile periods."""
    t, _, sol = rot_profile(H, r0)
    u = np.linspace(0, t, nr + 1)
    r, a = sol(np.maximum(u, 1e-6))[:2]
    r = np.r_[r, r[-2:0:-1]]
    a = np.r_[a, 2 * a[-1] - a[-2:0:-1]]
    adv = 2 * sol(t)[1]
    r = np.tile(r, lobes)
    a = np.concatenate([a + i * adv for i in range(lobes)])
    N = len(r)
    p = 2 * np.pi * np.arange(nphi) / nphi
    X = np.stack([np.outer(np.sin(r), np.cos(p)), np.outer(np.sin(r), np.sin(p)),
                  np.repeat((np.cos(r) * np.cos(a))[:, None], nphi, 1),
                  np.repeat((np.cos(r) * np.sin(a))[:, None], nphi, 1)], -1).reshape(-1, 4)
    i, j = np.divmod(grid_tris(N + 1, nphi + 1), nphi + 1)
    return X, (i % N) * nphi + j % nphi


def stereo(X, pole):
    """Stereographic projection of S^3 from `pole`."""
    p = np.asarray(pole, float) / np.linalg.norm(pole)
    B = np.linalg.svd(p[None])[2][1:]
    return (X @ B.T) / (1 - X @ p)[:, None]


def surf3d(ax, Y, T, c, cmap="viridis", vmin=None, vmax=None, cut=4.0):
    """Shaded triangulated surface coloured by a vertex function c (triangles beyond cut hidden)."""
    from mpl_toolkits.mplot3d.art3d import Poly3DCollection
    T = T[(np.linalg.norm(Y[T], axis=2) < cut).all(1)]
    P = Y[T]
    N = np.cross(P[:, 1] - P[:, 0], P[:, 2] - P[:, 0])
    N /= np.linalg.norm(N, axis=1, keepdims=True) + 1e-30
    shade = 0.55 + 0.45 * np.abs(N @ (np.array([1, -1, 1.5]) / np.sqrt(4.25)))
    nrm = plt.Normalize(np.min(c) if vmin is None else vmin,
                        np.max(c) if vmax is None else vmax)
    col = plt.get_cmap(cmap)(nrm(c[T].mean(1)))
    col[:, :3] *= shade[:, None]
    ax.add_collection3d(Poly3DCollection(P, facecolors=col, edgecolors="none", antialiased=False))
    r = np.abs(P).max()
    ax.set(xlim=(-r, r), ylim=(-r, r), zlim=(-r, r))
    ax.set_box_aspect((1, 1, 1), zoom=1.35)
    ax.set_axis_off()
    return plt.cm.ScalarMappable(nrm, cmap)


def grid_tris(a, b):
    """Triangles of an a x b vertex grid (row-major)."""
    i, j = (v.ravel() for v in np.meshgrid(np.arange(a - 1), np.arange(b - 1), indexing="ij"))
    q = i * b + j
    return np.vstack([np.c_[q, q + b, q + b + 1], np.c_[q, q + b + 1, q + 1]])


def merge(parts):
    """Merge [(Y, T, c), ...] into one mesh so that matplotlib depth-sorts the pieces together."""
    off = np.cumsum([0] + [len(p[0]) for p in parts[:-1]])
    return (np.vstack([p[0] for p in parts]), np.vstack([p[1] + o for p, o in zip(parts, off)]),
            np.concatenate([p[2] for p in parts]))


def far_pole(X, trials=4000, seed=0):
    """Point of S^3 far from the surface X: a good centre for stereographic projection."""
    from scipy.spatial import cKDTree
    V = np.random.default_rng(seed).normal(size=(trials, 4))
    V /= np.linalg.norm(V, axis=1, keepdims=True)
    return V[cKDTree(X).query(V)[0].argmax()]


def rot_profile(H, r0):
    """Rotational surface (sin r e^{i phi}, cos r e^{i a}) of constant mean curvature H in S^3.

    Unit-speed profile r' = cos s, a' = sin s / cos r, s' = 2H - 2 sin s cot 2r, started at an
    extremum r0 (s = pi/2).  Returns (half period, a-advance per period, dense solution)."""
    from scipy.integrate import solve_ivp

    def f(_, y):
        r, _, s = y
        return [np.cos(s), np.sin(s) / np.cos(r), 2 * H - 2 * np.sin(s) / np.tan(2 * r)]

    def ev(_, y):
        return np.cos(y[2])
    ev.direction = -1 if r0 < 0.5 * np.arctan2(1, H) else 1
    ev.terminal = True
    sol = solve_ivp(f, (1e-6, 60), [r0, 0, np.pi / 2 + 1e-6 * f(0, [r0, 0, np.pi / 2])[2]],
                    events=ev, dense_output=True, rtol=1e-10, atol=1e-12, max_step=0.05)
    t = sol.t_events[0][0]
    return t, 2 * sol.sol(t)[1], sol.sol
