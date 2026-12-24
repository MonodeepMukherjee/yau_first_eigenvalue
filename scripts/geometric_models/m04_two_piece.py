"""Model 4: the two-piece property as a map on the sphere of directions.

If lambda_1 = n, every linear function x.v is a first eigenfunction, so by Courant each great
hypersphere cuts Sigma into exactly 2 pieces.  Contrapositive: a direction v with 3 or more pieces
certifies lambda_1 < n.  (Ros proved the two-piece property for embedded minimal surfaces in S^3, so
no such certificate exists there; it is a necessary condition for Yau, not a proof.)

The map v -> #pieces is computed on embedded Lawson surfaces and on immersed minimal controls:
* Lawson's ruled tori/Klein bottles tau_{m,k}(x,y) = (e^{imx} cos y, e^{ikx} sin y).  A generic cut
  is the graph tan y = g(x), hence always 2 pieces; only directions in the planes z1 = 0 or z2 = 0 can
  fail.  So a random search over v misses the certificate, and symmetric directions must be tested.
* the Otsuki torus with 3 lobes and 2 turns, which fails on an open set of directions.
"""
import numpy as np
from gm_common import (BLUE, GREY, ORANGE, RED, closed_rot, far_pole, grid_tris, lawson, plt, rot_profile,
                    save, stereo, surf3d)
from scipy.optimize import brentq
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components


def ruled(m, k, nx=240, ny=121):
    """tau_{m,k} (m, k coprime), abstract closed surface: fundamental domain 0 <= x < pi."""
    nx -= nx % 4
    x, y = np.pi * np.arange(nx) / nx, 2 * np.pi * np.arange(ny - 1) / (ny - 1)
    x, y = (g.ravel() for g in np.meshgrid(x, y, indexing="ij"))
    X = np.c_[np.cos(m * x) * np.cos(y), np.sin(m * x) * np.cos(y),
              np.cos(k * x) * np.sin(y), np.sin(k * x) * np.sin(y)]
    N = ny - 1
    T = grid_tris(nx + 1, ny)
    i, j = np.divmod(T, ny)
    j %= N
    # (x + pi, y) ~ y + pi (m, k odd), -y (m even), pi - y (k even)
    glue = {(1, 1): j + N // 2, (0, 1): -j, (1, 0): N // 2 - j}[m % 2, k % 2]
    j = np.where(i == nx, glue % N, j)
    return X, (i % nx) * N + j


def pieces(X, T, V):
    E = np.unique(np.sort(np.vstack([T[:, [0, 1]], T[:, [1, 2]], T[:, [2, 0]]]), 1), axis=0)
    out = []
    for v in V:
        f = X @ v
        s = np.sign(np.where(np.abs(f) < 1e-9, 0, f))     # nodal vertices belong to no piece
        e = E[(s[E[:, 0]] == s[E[:, 1]]) & (s[E[:, 0]] != 0)]
        n, lab = connected_components(coo_matrix((np.ones(len(e)), e.T), (len(X),) * 2), False)
        out.append((np.bincount(lab) > 3).sum())      # ignore specks of <= 3 grid vertices
    return np.array(out)


def main():
    rng = np.random.default_rng(1)
    V = rng.normal(size=(1200, 4))
    V[:4] = np.eye(4)                                     # the symmetric directions
    V /= np.linalg.norm(V, axis=1, keepdims=True)
    r0 = brentq(lambda r: rot_profile(0, r)[1] - 4 * np.pi / 3, 0.05, np.pi / 4 - 0.02)
    data = {}
    for name, (X, T) in {"ξ_(2,1)": lawson(2, 1, 12), "ξ_(3,2)": lawson(3, 2, 12),
                         "ξ_(5,1)": lawson(5, 1, 12), "ξ_(4,4)": lawson(4, 4, 8),
                         "τ_(2,1) Klein": ruled(2, 1), "τ_(3,1) torus": ruled(3, 1),
                         "τ_(5,3) torus": ruled(5, 3),
                         "Otsuki (3 lobes)": closed_rot(0, r0, 3)}.items():
        data[name] = (X, T, pieces(X, T, V))
        print(name, np.unique(data[name][2][4:], return_counts=True),
              "axes", data[name][2][:4])
    fig = plt.figure(figsize=(15, 9))
    for i, name in enumerate(["τ_(3,1) torus", "Otsuki (3 lobes)"]):
        X, T, c = data[name]
        ax = fig.add_subplot(2, 3, 1 + 3 * i, projection="3d")
        v = V[c.argmax()]
        E = T.ravel()
        f = X @ v
        s = np.where(np.abs(f) < 1e-9, 0, np.sign(f))
        e = np.vstack([T[:, [0, 1]], T[:, [1, 2]], T[:, [2, 0]]])
        e = e[s[e[:, 0]] == s[e[:, 1]]]
        lab = connected_components(coo_matrix((np.ones(len(e)), e.T), (len(X),) * 2), False)[1]
        big = np.argsort(-np.bincount(lab[E]))[:c.max()]
        col = np.array([np.where(big == a)[0][0] if a in big else 0 for a in lab], float)
        surf3d(ax, stereo(X, far_pole(X)), T, col, "Set2", 0, 7, cut=7)
        ax.set_title(f"{name}, worst cut found: {c.max()} pieces")
        ax = fig.add_subplot(2, 3, 2 + 3 * i, projection="3d")
        W = V * np.sign(V[:, 3:])                          # v ~ -v: directions fill a 3-ball
        sc = ax.scatter(*W[:, :3].T, c=c, cmap="viridis_r", s=np.where(c > 2, 22, 5), vmin=2,
                        vmax=6)
        ax.set_box_aspect((1, 1, 1))
        ax.set_title(f"{name}: pieces for each direction v ∈ RP³")
        fig.colorbar(sc, ax=ax, shrink=0.6, ticks=range(2, 7))
    ax = fig.add_subplot(1, 3, 3)
    names = list(data)
    left = np.zeros(len(names))
    for p, col in zip((2, 3, 4, 5), (BLUE, ORANGE, RED, GREY)):
        f = np.array([(data[a][2][4:] == p).mean() if p < 5
                      else (data[a][2][4:] >= 5).mean()
                      for a in names])
        ax.barh(names, f, left=left, color=col, label=f"{p}" if p < 5 else "≥ 5")
        left += f
    for y, a in enumerate(names):
        ax.text(1.02, y, f"axes: max {data[a][2][:4].max()}", va="center")
    ax.invert_yaxis()
    ax.legend(title="pieces", loc="upper center", ncol=4, bbox_to_anchor=(0.5, -0.06))
    ax.set(title="1196 random directions, and the 4 axes", xlim=(0, 1))
    fig.suptitle("Model 4. Two-piece property: embedded surfaces pass every cut; "
                 "ruled ones fail only on a null set",
                 fontsize=13)
    fig.tight_layout()
    save("m04_two_piece", dict(rows=[dict(surface=a, max_pieces=int(c.max()),
                                          axis_pieces=c[:4],
                                          random_share_two=float((c[4:] == 2).mean()))
                                     for a, (_, _, c) in data.items()], directions=len(V),
         status="necessary condition only; sampled directions; Ros's theorem covers the embedded rows"),
         fig)


if __name__ == "__main__":
    main()
