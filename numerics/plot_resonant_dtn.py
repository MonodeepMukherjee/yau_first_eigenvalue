"""Figures for the Dirichlet-to-Neumann attack -> visuals_dtn/.  Run resonant_dtn.py first.
Usage: python3 numerics/plot_resonant_dtn.py [charts] [surfaces] [slices]"""
import json
import pathlib
import sys
from multiprocessing import Pool

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import plot_hessian_resonance as P  # noqa: E402  (sets style and thread count)
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402
from matplotlib import cm, colors  # noqa: E402

H = P.C.H
ROOT = P.HERE.parent
SRC, OUT, VIS = ROOT / "results_hessian", ROOT / "results_dtn", ROOT / "visuals_dtn"
PALE = "#c9d3ea"


def fig_charts(d):
    recs = {r["name"]: r for r in d["surfaces"]}
    lam = {r["name"]: r["eigenvalues"] for r in json.loads(
        (SRC / "hessian_resonance.json").read_text())["surfaces"]}  # finest mesh comes last
    fig, (a, b, c) = plt.subplots(1, 3, figsize=(17, 6.2), width_ratios=[1.35, 1, 1])
    names = ["xi_1_1", "xi_1_2", "xi_2_2", "xi_3_4", "xi_1_19", "tau_3_1", "tau_5_3"]
    for i, n in enumerate(names):
        nc = 4  # coordinates: exact kernel of M
        for dx, vals, col in ((-0.19, recs[n]["M_eigs"] + [0.0] * nc, P.BLUE),
                              (0.19, [x - 2 for x in lam[n]], P.ORANGE)):
            v = np.array([x for x in vals if x < 4.5])
            a.hlines(v, i + dx - 0.15, i + dx + 0.15, color=col, lw=2.2,
                     label=None if i else ("M: two-sided DtN at μ = 3" if dx < 0 else
                                           "−Δ$_Σ$ − 2: Yau's operator"))
            neg = int((v < -0.02).sum())
            a.text(i + dx, -5.55, neg, ha="center", color=P.INK, fontsize=10,
                   weight="bold" if neg > 1 else "normal")
    a.axhline(0, color=P.MUTED, lw=1)
    a.axvspan(4.5, 6.5, color="#f4f4f4", zorder=0)
    a.text(5.5, 4.75, "immersed controls", ha="center", color=P.MUTED, fontsize=9)
    a.text(-0.62, -5.05, "number of negative eigenvalues", color=P.MUTED, fontsize=9)
    a.set_xticks(range(len(names)), [P.label(n) for n in names], fontsize=11, color=P.INK)
    a.grid(axis="x", visible=False)
    a.set(ylim=(-5.9, 6.3), xlim=(-0.7, 6.5), ylabel="eigenvalue",
          title="M has one negative eigenvalue on every surface;\nYau asks the same of −Δ − n")
    a.legend(loc="upper left", ncol=2)
    r = [x["r"] for x in d["control"]]
    b.plot(r, [x["bulk_min"] for x in d["control"]], color=P.ORANGE, lw=2,
           label="round spheres of radius r")
    b.plot([np.pi / 2], [3], "o", ms=11, color=P.BLUE, mec="white", mew=2,
           label=f"{len(d['surfaces'])} minimal surfaces: 2.99–3.00")
    P.threshold(b, 3, "n + 1 = 3", x=0.02, ha="left")
    b.set_xticks([0.4, 0.8, 1.2, np.pi / 2], ["0.4", "0.8", "1.2", "π/2"])
    b.set(ylim=(0, 3.5), xlabel="r   (minimal only at π/2)", ylabel="min ∫|∇F|² / ∫F²  on S³",
          title="Mean zero over Σ: minimal surfaces reach\nthe sharp constant, other round spheres miss it")
    b.legend(loc="lower right")
    fam = sorted((x for n, x in recs.items() if n.startswith("xi_1_")
                  and n not in ("xi_1_11", "xi_1_24")), key=lambda x: int(x["name"].split("_")[2]))
    k = [int(x["name"].split("_")[2]) for x in fam]
    c.plot(k, [x["c_star"] for x in fam], color=P.BLUE, lw=2, marker="o", ms=8, mec="white", mew=1.5)
    P.threshold(c, 0, "Yau (simple form) holds while c* > 0", x=0.98)
    for i in (0, len(k) - 1):
        c.annotate(f"{fam[i]['c_star']:.3f}", (k[i], fam[i]["c_star"]), xytext=(9, 7),
                   textcoords="offset points", color=P.INK, fontsize=9.5,
                   ha="left" if i == 0 else "right")
    c.set(ylim=(-0.06, 0.82), xlabel="k   (surface ξ$_{1,k}$)", ylabel="c*", xticks=range(1, 20, 3),
          title="Surface deficit over bulk deficit:\npositive, but no uniform constant")
    fig.tight_layout(w_pad=2.5)
    fig.savefig(VIS / "dtn_spectra_and_criteria.png", dpi=200)
    plt.close(fig)


def fig_surfaces():
    sel = [("xi_1_2_16", "ξ$_{1,2}$ · genus 2"), ("xi_2_2_12", "ξ$_{2,2}$ · genus 4"),
           ("xi_2_3_12", "ξ$_{2,3}$ · genus 6"), ("xi_3_3_12", "ξ$_{3,3}$ · genus 9"),
           ("xi_1_9_12", "ξ$_{1,9}$ · genus 9"), ("xi_4_4_8", "ξ$_{4,4}$ · genus 16")]
    cmap = colors.LinearSegmentedColormap.from_list(
        "m", ["#b6ff9e", "#1fc7a4", "#155e8a", "#2c2f4a", "#7b2fa8", "#ef4fa6", "#ffd1a8"])
    fig = plt.figure(figsize=(15, 10.6), facecolor=P.DARK)
    for i, (f, title) in enumerate(sel):
        z = np.load(SRC / f"{f}.npz")
        r = np.r_[0, z["rest"]]
        w, V = np.linalg.eigh(np.linalg.inv(z["S3"][np.ix_(r, r)]))
        keep = r < z["U"].shape[1]
        v = z["U"][:, r[keep]] @ V[keep, 1]
        x, y = 0.33 * (i % 3), 0.415 * (i // 3)
        P.draw_surface(fig, [0.01 + x, 0.462 - y, 0.32, 0.375], z["X"], z["T"], v, cmap)
        fig.text(0.17 + x, 0.862 - y, title, color="white", ha="center", fontsize=13,
                 weight="semibold")
        fig.text(0.17 + x, 0.839 - y, f"DtN eigenvalue {w[1]:.3f}", color=PALE, ha="center",
                 fontsize=10.5)
    fig.text(0.02, 0.955, "First positive modes of the two-sided Dirichlet-to-Neumann operator",
             color="white", fontsize=20, weight="bold")
    fig.text(0.02, 0.922, "Below them M has only the coordinates (eigenvalue 0) and one negative "
             "mode. Stereographic view, cut open near the pole.", color=PALE, fontsize=11.5)
    cb = fig.colorbar(cm.ScalarMappable(colors.Normalize(-1, 1), cmap),
                      cax=fig.add_axes([0.36, 0.035, 0.28, 0.013]), orientation="horizontal",
                      ticks=[-1, 0, 1])
    cb.ax.set_xticklabels(["negative", "0", "positive"], color="white")
    cb.ax.tick_params(length=0)
    cb.outline.set_visible(False)
    fig.savefig(VIS / "dtn_modes_3d.png", dpi=200, facecolor=P.DARK)
    plt.close(fig)


def potential(a):
    Y, Q, w = a
    out = np.empty(len(Y))
    for i in range(0, len(Y), 128):
        d2 = np.maximum(2 - 2 * Y[i:i + 128] @ Q.T, 1e-14)
        out[i:i + 128] = H.kernel(H.polar(d2), 3) @ w
    return out


def fig_slices():
    sel = [("xi_1_1_16", "Clifford torus ξ$_{1,1}$"), ("xi_1_2_16", "ξ$_{1,2}$ · genus 2"),
           ("xi_2_2_12", "ξ$_{2,2}$ · genus 4"), ("xi_1_5_16", "ξ$_{1,5}$ · genus 5")]
    N, R = 260, 2.3
    A, B = np.meshgrid(*[np.linspace(-R, R, N)] * 2)
    r2 = (A ** 2 + B ** 2).ravel()
    F = np.linalg.qr(np.array([[1, 0.18, 0.35, 0.1], [-0.2, 1, 0.12, 0.3],
                               [0.1, -0.2, 1, 0.4], [0, 0, 0, 1.0]]).T)[0]
    Y = (np.c_[2 * A.ravel(), 2 * B.ravel(), r2 - 1] / (1 + r2)[:, None]) @ F[:, :3].T
    fig, ax = plt.subplots(1, 4, figsize=(18, 5.9), facecolor=P.DARK)
    norm = colors.Normalize(-0.59, -0.04)
    cmap = colors.LinearSegmentedColormap.from_list(
        "p", ["#fff3b0", "#ffb35c", "#f0596b", "#9a2f8f", "#3d2a86", "#101a4d"])
    for a, (f, title) in zip(ax, sel):
        z = np.load(SRC / f"{f}.npz")
        X, T = z["X"], z["T"]
        Q, w = H._unit(X[T].mean(1)), H.L.fem_area(X, T)
        with Pool(4) as pool:
            v = np.concatenate(pool.map(potential, [(y, Q, w) for y in np.array_split(Y, 32)]))
        v = v.reshape(N, N)
        m = a.imshow(v, extent=(-R, R, -R, R), origin="lower", cmap=cmap, norm=norm,
                     interpolation="bicubic")
        a.contour(A, B, v, levels=np.arange(-0.6, 0, 0.025), colors="k", linewidths=0.45,
                  alpha=0.45, linestyles="solid")
        a.set(xticks=[], yticks=[])
        a.grid(False)
        a.set_aspect("equal")
        for s in a.spines.values():
            s.set_visible(False)
        a.set_title(f"{title}   mean over Σ: {z['S3'][0, 0]:.3f}", color="white", fontsize=11)
        print(f, "range", v.min().round(3), v.max().round(3))
    fig.subplots_adjust(left=0.02, right=0.98, top=0.76, bottom=0.13, wspace=0.05)
    fig.text(0.02, 0.92, "The unit-jump potential that proves the bulk inequality", color="white",
             fontsize=20, weight="bold")
    fig.text(0.02, 0.86, "f solves −Δf = 3f off Σ and its normal derivative jumps by 1 across Σ. "
             "Shown on a great 2-sphere of S³ with level curves; dark ridges trace Σ (tiny loops there are quadrature noise).",
             color=PALE, fontsize=11.5)
    cb = fig.colorbar(m, cax=fig.add_axes([0.36, 0.075, 0.28, 0.02]), orientation="horizontal",
                      ticks=[-0.5, -0.3, -0.1])
    cb.ax.tick_params(length=0, colors="white")
    cb.outline.set_visible(False)
    fig.savefig(VIS / "unit_jump_potential.png", dpi=200, facecolor=P.DARK)
    plt.close(fig)


if __name__ == "__main__":
    VIS.mkdir(exist_ok=True)
    todo = sys.argv[1:] or ["charts", "surfaces", "slices"]
    if "charts" in todo:
        fig_charts(json.loads((OUT / "resonant_dtn.json").read_text()))
    if "surfaces" in todo:
        fig_surfaces()
    if "slices" in todo:
        fig_slices()
