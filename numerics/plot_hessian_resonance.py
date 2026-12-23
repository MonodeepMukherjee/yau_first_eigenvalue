"""Figures for the two-sided Hessian attack -> visuals_hessian/.  Run hessian_resonance.py first."""
import os
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import json
import pathlib
import sys
from multiprocessing import Pool

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib import cm, colors
from mpl_toolkits.mplot3d.art3d import Poly3DCollection
from scipy.spatial import cKDTree

HERE = pathlib.Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "scripts")]
import hessian_identity_check as C  # noqa: E402
from lawson_figures import stereo  # noqa: E402

OUT, VIS = HERE.parent / "results_hessian", HERE.parent / "visuals_hessian"
BLUE, ORANGE, AQUA, VIOLET = "#257de0", "#f47230", "#00b894", "#6a4ce2"
INK, MUTED, GRID = "#191919", "#666666", "#e4e4e4"
plt.rcParams.update({"font.family": ["Inter", "DejaVu Sans"], "font.size": 10,
                     "axes.edgecolor": "#bbbbbb", "axes.labelcolor": MUTED, "text.color": INK,
                     "xtick.color": MUTED, "ytick.color": MUTED, "axes.grid": True,
                     "grid.color": GRID, "grid.linewidth": 0.8, "axes.axisbelow": True,
                     "axes.spines.top": False, "axes.spines.right": False,
                     "axes.titlelocation": "left", "axes.titlesize": 11.5,
                     "axes.titleweight": "semibold", "legend.frameon": False})


def label(name):
    f, m, k = name.split("_") if "_" in name else ("S", "2", "")
    return {"xi": "ξ", "tau": "τ"}.get(f, "S²") + (f"$_{{{m},{k}}}$" if k else "")


def finest(recs):
    best = {}
    for r in recs:
        if r["name"] not in best or r["V"] > best[r["name"]]["V"]:
            best[r["name"]] = r
    return best


# ------------------------------------------------------------------ 1. surfaces in R^3
DARK = "#0b1020"
DIV = colors.LinearSegmentedColormap.from_list(
    "d", ["#7fe9ff", "#2b8cf0", "#243a8f", "#3a3f55", "#a02c62", "#ff6b4a", "#ffe08a"])


def draw_surface(fig, rect, X, T, v, cmap):
    """Shaded stereographic view of a surface coloured by v, cut open near the pole."""
    P = stereo(X, T)
    P = P - np.median(P, axis=0)
    cut = np.quantile(np.linalg.norm(P, axis=1), 0.93)
    T = T[(np.linalg.norm(P[T], axis=2) < cut).all(1)]
    tri = P[T]
    n = np.cross(tri[:, 1] - tri[:, 0], tri[:, 2] - tri[:, 0])
    n /= np.linalg.norm(n, axis=1, keepdims=True) + 1e-12
    s = 0.5 + 0.5 * np.abs(n @ np.array([0.35, 0.25, 0.9]))
    val = v[T].mean(1) / np.quantile(np.abs(v), 0.985)
    c = cmap(colors.Normalize(-1, 1)(val))
    c[:, :3] = np.clip(c[:, :3] * s[:, None] + 0.18 * s[:, None] ** 12, 0, 1)
    a = fig.add_axes(rect,
                     projection="3d", facecolor=DARK)
    a.add_collection3d(Poly3DCollection(tri, facecolors=c, edgecolors=c, linewidths=0.15))
    lo, hi = P[np.unique(T)].min(0), P[np.unique(T)].max(0)
    mid, r = (lo + hi) / 2, np.linalg.norm(P[np.unique(T)] - (lo + hi) / 2, axis=1).max()
    a.set(xlim=(mid[0] - r, mid[0] + r), ylim=(mid[1] - r, mid[1] + r),
          zlim=(mid[2] - r, mid[2] + r))
    a.set_box_aspect((1, 1, 1), zoom=1.5)
    a.set_axis_off()
    a.view_init(28, 40)


def fig_surfaces():
    sel = [("xi_1_2_16", "ξ$_{1,2}$ · genus 2"), ("xi_2_2_12", "ξ$_{2,2}$ · genus 4"),
           ("xi_1_5_16", "ξ$_{1,5}$ · genus 5"), ("xi_3_3_12", "ξ$_{3,3}$ · genus 9"),
           ("xi_1_9_12", "ξ$_{1,9}$ · genus 9"), ("xi_1_19_12", "ξ$_{1,19}$ · genus 19")]
    fig = plt.figure(figsize=(15, 10.6), facecolor="#0b1020")
    cmap = DIV
    norm = colors.Normalize(-1, 1)
    for i, (f, title) in enumerate(sel):
        z = np.load(OUT / f"{f}.npz")
        X, T, v = z["X"], z["T"], z["minimiser"]
        draw_surface(fig, [0.01 + 0.33 * (i % 3), 0.462 - 0.415 * (i // 3), 0.32, 0.375],
                     X, T, v, cmap)
        kr = float(z["w3"][0])
        ok = kr > 2
        fig.text(0.17 + 0.33 * (i % 3), 0.862 - 0.415 * (i // 3), title, color="white", ha="center",
                 fontsize=13, weight="semibold")
        fig.text(0.17 + 0.33 * (i % 3), 0.839 - 0.415 * (i // 3),
                 f"κ_res = {kr:.3f} {'>' if ok else '<'} 2   "
                 f"{'✓ criterion holds' if ok else '✗ criterion fails'}",
                 color="#c9d3ea", ha="center", fontsize=10.5, family="DejaVu Sans")
    fig.text(0.02, 0.955, "The most dangerous density on each Lawson surface", color="white",
             fontsize=20, weight="bold")
    fig.text(0.02, 0.922, "φ minimising (trace-free Hessian energy) / (layer energy), over densities "
             "orthogonal to constants and coordinates. Stereographic view, cut open near the pole.",
             color="#c9d3ea", fontsize=11.5)
    cb = fig.colorbar(cm.ScalarMappable(norm, cmap), cax=fig.add_axes([0.36, 0.035, 0.28, 0.013]),
                      orientation="horizontal", ticks=[-1, 0, 1])
    cb.ax.set_xticklabels(["negative φ", "0", "positive φ"], color="white")
    cb.outline.set_visible(False)
    cb.ax.tick_params(colors="white", length=0)
    fig.savefig(VIS / "critical_densities_3d.png", dpi=200, facecolor=fig.get_facecolor())
    plt.close(fig)


# ------------------------------------------------------------------ 2. ambient Hessian slices
def fig_ambient(pool):
    sel = [("xi_1_1_16", "Clifford torus ξ$_{1,1}$"), ("xi_1_2_16", "ξ$_{1,2}$ · genus 2"),
           ("xi_2_2_12", "ξ$_{2,2}$ · genus 4")]
    N, R = 220, 2.3
    g = np.linspace(-R, R, N)
    A, B = np.meshgrid(g, g)
    r2 = (A ** 2 + B ** 2).ravel()
    # stereographic plane x4 = const direction: slice by the totally geodesic S^2 {n.y = 0}
    fig, ax = plt.subplots(1, 3, figsize=(16, 6.4), facecolor="#0b1020")
    for a, (f, title) in zip(ax, sel):
        z = np.load(OUT / f"{f}.npz")
        X, T, j = z["X"], z["T"], z["rest"][0]
        nu = C.H._unit(C.H.L.vertex_normals(X, T)[T].mean(1))
        if f == "xi_2_2_12":  # large triangles: full 6-point rule
            Q, w = C.sources(X, T, z["U"][:, j])
            nu = np.repeat(nu, 6, axis=0)
        else:  # one source per triangle is enough outside the masked band
            Q = C.H._unit(X[T].mean(1))
            w = z["U"][T, j].mean(1) * C.H.L.fem_area(X, T)
        F = np.linalg.qr(np.array([[1, 0.18, 0.35, 0.1], [-0.2, 1, 0.12, 0.3],
                                   [0.1, -0.2, 1, 0.4], [0, 0, 0, 1.0]]).T)[0]
        Y = (np.c_[2 * A.ravel(), 2 * B.ravel(), r2 - 1] / (1 + r2)[:, None]) @ F[:, :3].T
        t = np.concatenate(pool.map(C.one, [(y, Q, w) for y in np.array_split(Y, 64)]))
        d, near = cKDTree(Q).query(Y)
        sd = np.abs(((Y - Q[near]) * nu[near]).sum(1))
        t = t / np.median(t[d > 0.1])
        im = np.ma.array(np.log10(t), mask=sd < 0.07).reshape(N, N)
        m = a.imshow(im, extent=(-R, R, -R, R), origin="lower", cmap="magma", vmin=-1.6, vmax=1.2,
                     interpolation="bilinear")
        a.set_facecolor("#9fe8ff")
        a.set(xticks=[], yticks=[])
        a.grid(False)
        for s in a.spines.values():
            s.set_visible(False)
        a.set_title(f"{title}   λ = {z['lam'][j]:.3f}", color="white", fontsize=13)
    fig.subplots_adjust(left=0.02, right=0.98, top=0.78, bottom=0.13, wspace=0.04)
    fig.text(0.02, 0.93, "Where the Hessian energy lives inside S³", color="white", fontsize=20,
             weight="bold")
    fig.text(0.02, 0.875, "|∇²f + f g|² for the resonant extension f of the first non-coordinate "
             "eigenfunction, on a great 2-sphere. Pale-blue band: the surface Σ (masked).",
             color="#c9d3ea", fontsize=11.5)
    cb = fig.colorbar(m, cax=fig.add_axes([0.36, 0.075, 0.28, 0.02]), orientation="horizontal",
                      ticks=[-1, 0, 1])
    cb.ax.set_xticklabels(["0.1× median", "median", "10× median"], color="white")
    cb.ax.tick_params(length=0)
    cb.outline.set_visible(False)
    fig.savefig(VIS / "ambient_hessian_slices.png", dpi=200, facecolor=fig.get_facecolor())
    plt.close(fig)


# ------------------------------------------------------------------ 3. the criterion
def threshold(a, y, text, x=0.995, va="bottom", ha="right"):
    a.axhline(y, color=MUTED, lw=1.5, ls=(0, (4, 2.7)), zorder=1)
    a.annotate(text, (x, y), xycoords=("axes fraction", "data"), xytext=(0, 3 if va == "bottom"
               else -3), textcoords="offset points", ha=ha, va=va, color=MUTED, fontsize=9)


def fig_criterion(recs):
    best = finest(recs)
    fig, (a, b) = plt.subplots(1, 2, figsize=(15, 6.4), width_ratios=[1.15, 1])
    fam = sorted((r for r in best.values() if r["name"].startswith("xi_1_")
                  and r["params"][2] >= 12), key=lambda r: r["params"][1])
    k = [r["params"][1] for r in fam]
    ker = dict(marker="o", ms=7, mec="white", mew=1.5, lw=2)
    for key, col, txt in (("ceiling", AQUA, "2λ$_{next}$ − 2: ceiling"),
                          ("kappa_res", BLUE, "κ_res: resonant, μ = 3"),
                          ("kappa0", ORANGE, "κ₀: harmonic, μ = 0")):
        a.plot(k, [r[key] for r in fam], color=col, label=txt, **ker)
    threshold(a, 2, "needed for Yau: κ > n = 2", x=0.012, ha="left")
    a.axvspan(15, 17, color=BLUE, alpha=0.10, lw=0)
    a.annotate("κ_res drops below 2\nbetween k = 15 and 17\n(computed meshes)", (16, 2.02),
               xytext=(12.2, 3.2), color=INK, fontsize=9.5,
               arrowprops=dict(arrowstyle="-", color=MUTED, lw=1))
    a.set(xlabel="k   (surface ξ$_{1,k}$, genus k)", ylabel="Hessian quotient", ylim=(1.6, 6.3),
          title="Along ξ$_{1,k}$ the resonant criterion works, then fails", xticks=range(1, 20, 2))
    a.legend(loc="upper right")
    rows = sorted((r for r in best.values() if r["name"] not in {x["name"] for x in fam[3:]} | {"xi_1_11", "xi_1_24"}
                   or r["name"] in ("xi_1_9", "xi_1_19")), key=lambda r: r["kappa_res"])
    y = np.arange(len(rows))
    b.hlines(y, 2, [r["kappa_res"] for r in rows], color="#cfcfcf", lw=1.5, zorder=1)
    for grp, col, mk, txt in ((lambda r: r["name"].startswith("tau"), ORANGE, "D",
                               "immersed, not embedded (control)"),
                              (lambda r: not r["name"].startswith("tau"), BLUE, "o", "embedded")):
        i = [q for q, r in enumerate(rows) if grp(r)]
        b.scatter([rows[q]["kappa_res"] for q in i], i, s=70, color=col, marker=mk, ec="white",
                  lw=1.5, zorder=3, label=txt)
    for q, r in enumerate(rows):
        v = r["kappa_res"]
        b.annotate(f"{v:.2f}", (v, q), xytext=(9 if v > 2 else -9, 0), va="center",
                   ha="left" if v > 2 else "right", textcoords="offset points", fontsize=8.5,
                   color=MUTED)
    b.axvline(2, color=MUTED, lw=1.5, ls=(0, (4, 2.7)))
    b.text(2.1, len(rows) - 0.35, "κ = n = 2", color=MUTED, fontsize=9)
    b.set_yticks(y, [label(r["name"]) for r in rows], fontsize=10, color=INK)
    b.set(xlim=(-5.8, 11.5), ylim=(-0.7, len(rows) + 0.3), xlabel="κ_res",
          title="Immersed counterexamples are rejected")
    b.grid(axis="y", visible=False)
    b.legend(loc="lower right")
    fig.tight_layout()
    fig.savefig(VIS / "resonant_criterion.png", dpi=200)
    plt.close(fig)


# ------------------------------------------------------------------ 4. one-sided / mu sweep
def fig_mechanism(recs, cf):
    fig, (a, b, c) = plt.subplots(1, 3, figsize=(17, 5.8))
    modes = [r for r in cf if r["mu"] == 0 and (r["j"], r["l"]) in ((1, 0), (0, 1), (1, 1))]
    for i, r in enumerate(modes):
        q = r["one_sided_quotient"]
        for dx, v, col in ((-0.25, q[0], BLUE), (0, q[1], ORANGE),
                           (0.25, r["two_sided_quotient"], AQUA)):
            a.bar(i + dx, v, 0.22, color=col, zorder=2)
            a.text(i + dx, v + 0.08, f"{v:.2f}", ha="center", fontsize=9, color=INK)
    threshold(a, 2, "n = 2", x=0.995)
    a.set_xlim(-0.5, 2.8)
    for col, t in ((BLUE, "side 1"), (ORANGE, "side 2"), (AQUA, "both sides")):
        a.bar(0, 0, color=col, label=t)
    a.set_xticks(range(3), ["cos α\n(coordinate)", "cos β\n(coordinate)", "cos α cos β\n(λ = 4)"])
    a.grid(axis="x", visible=False)
    a.set(ylim=(0, 8), ylabel="∫|∇²f|² / ∫|∇f|²,  harmonic f",
          title="Clifford torus: one side is lopsided,\ntwo sides give exactly 2λ − 2")
    a.legend(loc="upper left", ncol=3)
    sw = {r["name"]: r for r in recs if "mu_sweep" in r}
    ramp = ["#84b9f3", "#519ced", "#257de0", "#1757ac", "#0e3d7e"]
    fam = [n for n in ("xi_1_2", "xi_1_5", "xi_1_9", "xi_1_15", "xi_1_24") if n in sw]
    for n, col in zip(fam, ramp):
        c0 = 2 * min(sw[n]["coord_eigs"]) - 2  # value of the discrete coordinates (exact: 2)
        s = {float(x): v - c0 for x, v in sw[n]["mu_sweep"].items() if float(x) <= 2.5}
        b.plot(s.keys(), s.values(), color=col, lw=2, marker="o", ms=6, mec="white", mew=1)
        b.annotate(label(n), (0, s[0.0]), xytext=(-8, 0), textcoords="offset points", ha="right",
                   va="center", color=INK, fontsize=10)
        s = {float(x): v for x, v in sw[n]["mu_sweep_perp"].items() if -8 <= float(x) <= 6}
        c.plot(s.keys(), s.values(), color=col, lw=2, marker="o", ms=6, mec="white", mew=1)
        c.annotate(label(n), (-8, s[-8.0]), xytext=(-8, -5 if n == "xi_1_24" else 4), textcoords="offset points", ha="right",
                   va="center", color=INK, fontsize=10)
    threshold(b, 0, "value at the coordinates (n = 2)", x=0.6)
    b.set(xlim=(-0.5, 2.65), xlabel="μ   (−Δf = μf)", ylabel="κ(μ) − n, all mean-zero densities",
          title="Coordinates included: κ(μ) falls short of n,\nless so as μ approaches 3")
    threshold(c, 2, "n = 2", x=0.01, ha="left", va="top")
    c.axvline(3, color=MUTED, lw=1)
    c.text(3.2, 3.75, "resonance μ = 3:\nonly the Hessian is left", fontsize=9, color=MUTED,
           va="top")
    c.set(xlim=(-10.6, 7.6), ylim=(0.8, 4.5), xlabel="μ", ylabel="κ(μ), densities orthogonal to 1, x$_i$",
          title="Coordinates removed: room above 2,\nused up as k and μ grow")
    fig.tight_layout(w_pad=2.5)
    fig.savefig(VIS / "hessian_mechanism.png", dpi=200)
    plt.close(fig)


if __name__ == "__main__":
    VIS.mkdir(exist_ok=True)
    data = json.loads((OUT / "hessian_resonance.json").read_text())
    todo = sys.argv[1:] or ["criterion", "mechanism", "surfaces", "ambient"]
    if "criterion" in todo:
        fig_criterion(data["surfaces"])
    if "mechanism" in todo:
        fig_mechanism(data["surfaces"], data["closed_form"])
    if "surfaces" in todo:
        fig_surfaces()
    if "ambient" in todo:
        with Pool(4) as pool:
            fig_ambient(pool)
