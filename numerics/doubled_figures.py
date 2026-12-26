"""Picture of the doubled great sphere and its T/W (7680 x 4320 pixels): visuals_gluing/17_doubled_sphere_8k.png.

    python3 numerics/doubled_sphere.py && python3 numerics/doubled_figures.py
"""
import json
import multiprocessing as mp

import doubled_sphere as ds
import gluing_figures as gf
import gluing_yau as gy
import hessian_resonance as hr
import numpy as np
from gluing_figures import AQUA, BG, BLUE, DIM, INK, ORANGE, canvas, style
from matplotlib import colormaps

PINK = "#ff2e88"


CAM = np.array([3.2, 1.5, 1.9])


def splat(job):
    """Nearest samples of the given triangles: pixel, depth, colour.  Each triangle is sampled finer than the pixels."""
    P, N, s, T, top, size = job
    w = CAM / np.linalg.norm(CAM)
    u = hr._unit(np.cross([0, 0, 1.0], w)[None])[0]
    v = np.cross(w, u)
    light = hr._unit((0.35 * u + 0.75 * v + 0.75 * w)[None])[0]
    half = hr._unit((light + w)[None])[0]
    depth, img = np.full(size * size, -np.inf, np.float32), np.zeros((size * size, 3), np.float32)
    x = P[T]
    edge = np.linalg.norm(x - np.roll(x, 1, 1), axis=2).max(1) * size / 2.95 * 1.45
    need = 2 ** np.ceil(np.log2(np.maximum(edge * 1.1, 1))).astype(int)
    for sub in np.unique(need):
        b = np.array([(i + 1 / 3, j + 1 / 3) for i in range(sub) for j in range(sub - i)]
                     + [(i + 2 / 3, j + 2 / 3) for i in range(sub) for j in range(sub - 1 - i)]) / sub
        b = np.c_[b, 1 - b.sum(1)]
        Q = T[need == sub]
        step = max(1, 1500000 // len(b))
        for a in range(0, len(Q), step):
            t = Q[a:a + step]
            q = np.einsum("qi,fid->fqd", b, P[t]).reshape(-1, 3)
            keep = np.flatnonzero(~(q > 0).all(1))                  # the window
            q = q[keep]
            z = q @ w
            k = size / 2.95 / (1 - z / 5.5)
            px = np.clip((size / 2 - (q @ v) * k).astype(int), 0, size - 1) * size + np.clip(((q @ u) * k + size / 2).astype(int), 0, size - 1)
            near = np.flatnonzero(z > depth[px])
            o = near[np.lexsort((-z[near], px[near]))]
            if len(o) == 0:
                continue
            o = o[np.r_[True, px[o][1:] != px[o][:-1]]]
            f, c = np.divmod(keep[o], len(b))
            g = hr._unit(np.einsum("ni,nid->nd", b[c], N[t[f]]))
            h = np.einsum("ni,ni->n", b[c], s[t[f]])
            g = g * np.where(g @ w < 0, -1, 1)[:, None]
            col = colormaps["plasma"](0.12 + 0.80 * (h / top + 1) / 2)[:, :3]
            depth[px[o]] = z[o]
            img[px[o]] = np.clip(col * (0.30 + 0.70 * np.maximum(g @ light, 0))[:, None] + 0.35 * np.maximum(g @ half, 0)[:, None] ** 40, 0, 1)
    p = np.flatnonzero(depth > -np.inf)
    return p, depth[p], img[p]


def picture(m, n, size):
    """The surface in stereographic projection (the great sphere becomes the unit sphere), with a window cut out."""
    X, T, *_ = ds.closed(m, n)
    s = np.arcsin(np.clip(X[:, 3], -1, 1))
    P = X[:, :3] / (1 - X[:, 3:])
    T = gy.oriented(T)
    f = np.cross(P[T[:, 1]] - P[T[:, 0]], P[T[:, 2]] - P[T[:, 0]])
    N = np.zeros_like(P)
    for i in range(3):
        np.add.at(N, T[:, i], f)
    N = hr._unit(N)
    T = np.random.default_rng(0).permutation(T)
    with mp.Pool(4) as pool:
        parts = pool.map(splat, [(P, N, s, T[i::4], np.abs(s).max(), size) for i in range(4)])
    depth, img = np.full(size * size, -np.inf), np.tile(np.array([int(BG[i:i + 2], 16) / 255 for i in (1, 3, 5)]), (size * size, 1))
    for p, z, c in parts:
        k = z > depth[p]
        depth[p[k]], img[p[k]] = z[k], c[k]
    return img.reshape(size, size, 3)


def main():
    D = json.loads((hr.OUT / "doubled_sphere.json").read_text())
    L = json.loads((hr.OUT / "thickness.json").read_text())["sides"]
    fig = canvas("No constant works on one side: the doubled great sphere",
                 "Two almost parallel great spheres joined by small necks, embedded and minimal. Between the sheets, T/W tends to 0.")
    a = fig.add_axes([0.0, 0.05, 0.475, 0.475 * 16 / 9])
    a.imshow(picture(12, 32, 3648), interpolation="none")
    a.axis("off")
    r = next(r for r in D["thin"] if r["m"] == 12 and r["n"] == 32)
    fig.text(0.02, 0.05, f"12 necks on a great circle and one at each pole, genus {r['genus']}; one eighth cut away", fontsize=28, color=DIM, va="center")
    a = fig.add_axes([0.55, 0.13, 0.42, 0.74])
    R = sorted((r for r in D["thin"] if r["n"] == 32), key=lambda r: r["m"])
    lam = lambda r: 1 / min(r["waist"])
    x = np.geomspace(1, 1.2e4, 300)
    a.axhline(2, color=INK, lw=4, ls=(0, (6, 6)))
    a.text(1.1e4, 2.5, "needed for Yau's conjecture", fontsize=28, ha="right", va="bottom")
    a.plot(x, 1 / (3 * (1 + x * x)), color=AQUA, lw=9)
    a.text(20, 1.2e-4, "proved lower bound\n1 / 3(1 + Λ²)", fontsize=28, ha="right", va="center")
    a.plot([lam(r) for r in R], [r["ratio"] for r in R], color=PINK, lw=5)
    a.scatter([lam(r) for r in R], [r["ratio"] for r in R], s=1200, color=PINK, edgecolor=BG, lw=4, zorder=4)
    a.text(1500, 3e-3, "between the two\ngreat spheres", fontsize=28, va="center")
    for q in (R[0], R[3], R[-1]):
        a.text(lam(q) * 0.72, q["ratio"] * 0.62, f"{q['m']} necks", fontsize=25, color=DIM, ha="right", va="center")
    best = {}
    for r in sorted(D["sides"], key=lambda r: r["n"]):
        best[r["kind"], r["m"]] = r
    w = {r["m"]: lam(r) for r in R}
    S = [(w.get(m), r["both"]) for (k, m), r in best.items() if k == "sphere" and m in w]
    a.scatter(*zip(*S), s=1000, marker="D", color=BLUE, edgecolor=BG, lw=4, zorder=4, label="doubled great sphere, both sides together")
    one = {}
    for r in sorted(L, key=lambda r: r["n"]):
        one[r["m"], r["k"]] = r
    a.scatter([r["curvature"] for r in one.values()], [min(s["kappa"] for s in r["sides"]) for r in one.values()], s=1000, marker="s", color=ORANGE, edgecolor=BG, lw=4, zorder=3,
              label="Lawson surfaces, one side")
    a.legend(loc="lower left", fontsize=27, bbox_to_anchor=(0.0, 0.0), handletextpad=0.3)
    style(a, "largest principal curvature Λ, about 1 / neck radius", "smallest T / W")
    a.set(xscale="log", yscale="log", xlim=(0.8, 1.2e4), ylim=(1e-9, 8))
    a.minorticks_off()
    gf.save(fig, "17_doubled_sphere_8k.png")


if __name__ == "__main__":
    main()
