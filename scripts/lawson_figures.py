"""Figures for the Lawson-surface spectral study (300 DPI, written to visuals_lawson/).

Run after scripts/lawson_sweep.py:  python3 scripts/lawson_figures.py
"""
import glob
import json
import os
import sys

os.environ.setdefault("OMP_NUM_THREADS", "1")
import matplotlib  # noqa: E402

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402
from matplotlib import cm, colors  # noqa: E402
from mpl_toolkits.mplot3d.art3d import Poly3DCollection  # noqa: E402

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lawson_spectrum as L  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
RES = os.path.join(ROOT, "results_lawson")
VIS = os.path.join(ROOT, "visuals_lawson")
FAM = {"xi_{1,k}": "#2a78d6", "xi_{2,k}": "#1baf7a", "xi_{m,m}": "#d55181"}
plt.rcParams.update({"font.size": 9, "axes.spines.top": False, "axes.spines.right": False,
                     "axes.grid": True, "grid.alpha": 0.25, "grid.linewidth": 0.5})


def load():
    recs = [json.load(open(p)) for p in glob.glob(os.path.join(RES, "raw", "xi_*.json"))]
    return {(r["m"], r["k"]): r for r in recs}


def lam_next(r):
    return r.get("lambda2_next_extrap", r["lambda2_next"])


def family(R, name):
    if name == "xi_{1,k}":
        keys = sorted(k for k in R if k[0] == 1)
    elif name == "xi_{2,k}":
        keys = sorted(k for k in R if k[0] == 2)
    else:
        keys = sorted(k for k in R if k[0] == k[1] and k[0] >= 1)
    return [R[k] for k in keys]


# ------------------------------------------------------------------ Figure 1
def fig_atlas(R, conv):
    fig, ax = plt.subplots(2, 2, figsize=(12, 9.6))
    # (a) heatmap of the first non-coordinate eigenvalue over the 8x8 block
    N = 8
    Z = np.full((N, N), np.nan)
    for m in range(1, N + 1):
        for k in range(1, N + 1):
            r = R.get((min(m, k), max(m, k)))
            if r:
                Z[m - 1, k - 1] = lam_next(r)
    a = ax[0, 0]
    im = a.imshow(Z, origin="lower", cmap="turbo", extent=(0.5, N + .5, 0.5, N + .5))
    cs = a.contour(np.arange(1, N + 1), np.arange(1, N + 1), Z, levels=[2.5, 3, 3.5, 4, 5],
                   colors="white", linewidths=0.9)
    a.clabel(cs, fmt="%.1f", fontsize=7)
    for m in range(N):
        for k in range(N):
            a.text(k + 1, m + 1, f"{Z[m, k]:.2f}", ha="center", va="center", fontsize=6.5,
                   color="white" if Z[m, k] < 2.6 or Z[m, k] > 5 else "black")
    dev = max(r["lambda1_dev"] for r in R.values())
    a.set(xlabel="k", ylabel="m", xticks=range(1, N + 1), yticks=range(1, N + 1),
          title=f"(a) first eigenvalue above the coordinate eigenspace\n"
                f"(λ₁ = 2 on every surface; max |λ₁ − 2| = {dev:.1e}, discretisation)")
    a.grid(False)
    fig.colorbar(im, ax=a, shrink=0.85, label="min non-coordinate eigenvalue")
    # (b) area vs eigenvalues
    a = ax[0, 1]
    for name, col in FAM.items():
        fr = family(R, name)
        A = np.array([r["area"] for r in fr]) / np.pi
        a.plot(A, [lam_next(r) for r in fr], "o-", color=col, ms=4, lw=1.5,
               label=f"{name}: first non-coordinate λ")
        a.plot(A, [r["lambda1"] for r in fr], "s", color=col, ms=3, alpha=0.6)
    for lim, lab in [(8, "8π (ξ₁,ₖ → 2 great spheres)"), (12, "12π (ξ₂,ₖ → 3 spheres)")]:
        a.axvline(lim, ls="--", lw=0.8, color="0.4")
        a.text(lim - 0.1, 5.6, lab, rotation=90, ha="right", va="top", fontsize=7, color="0.3")
    a.axhspan(1, 2, color="#e34948", alpha=0.10)
    a.text(a.get_xlim()[0] if False else 4.3, 1.5, "unproven zone 1 < λ < 2 (empty)",
           fontsize=8, color="#b02a2a")
    a.axhline(2, color="k", lw=1)
    a.set(xlabel="Area / π  (= Willmore energy / π)", ylabel="eigenvalue", ylim=(1, 6),
          title="(b) λ₁ (squares) and first non-coordinate eigenvalue vs area")
    a.legend(fontsize=7, loc="upper right")
    # (c) irrep-by-irrep lowest eigenvalues
    a = ax[1, 0]
    sel = [(0, 2), (1, 1), (1, 2), (2, 2), (1, 3), (3, 3), (2, 5), (1, 8), (4, 4), (6, 6),
           (1, 15), (2, 15), (1, 30), (12, 12)]
    sel = [s for s in sel if s in R]
    cmap = plt.get_cmap("viridis")
    for x, s in enumerate(sel):
        r = R[s]
        seen = {}
        for c in r["clusters"][1:]:
            key = (c["dim"], c["chi_key"])
            if key not in seen:
                seen[key] = c
        for c in seen.values():
            coord = c["coord_overlap"] > 0.5
            a.scatter(x + (0.12 if coord else 0), c["eig"], s=14 + 6 * c["dim"],
                      marker="*" if coord else "o",
                      color="#e34948" if coord else cmap(min(c["dim"], 8) / 8),
                      edgecolor="white", linewidth=0.4, zorder=3)
    a.axhspan(1, 2, color="#e34948", alpha=0.10)
    a.axhline(2, color="k", lw=1)
    a.set_xticks(range(len(sel)), [f"ξ{s[0]},{s[1]}" for s in sel], rotation=50, fontsize=7)
    a.set(ylim=(0, 12), ylabel="lowest eigenvalue in sector",
          title="(c) lowest eigenvalue per symmetry type\n"
                "red ★ coordinate irreps (λ = 2); dot colour = irrep dimension")
    sm = cm.ScalarMappable(norm=colors.Normalize(0, 8), cmap=cmap)
    fig.colorbar(sm, ax=a, shrink=0.85, label="irrep dimension")
    # (d) convergence
    a = ax[1, 1]
    pal = plt.get_cmap("plasma")(np.linspace(0.05, 0.85, len({(c["m"], c["k"]) for c in conv})))
    for col, mk in zip(pal, sorted({(c["m"], c["k"]) for c in conv})):
        cc = sorted([c for c in conv if (c["m"], c["k"]) == mk], key=lambda c: c["h"])
        h = np.array([c["h"] for c in cc])
        e1 = np.array([max(abs(np.array(c["coord_eigs"]) - 2)) for c in cc])
        a.loglog(h, e1, "o-", color=col, ms=4, lw=1.5, label=f"ξ{mk[0]},{mk[1]}: |λ₁ − 2|")
        ln = np.array([c["lambda2_next"] for c in cc])
        ext = (4 * ln[0] - ln[1]) / 3
        a.loglog(h[1:], np.abs(ln[1:] - ext), "^--", color=col, ms=3, lw=1, alpha=0.8)
    hh = np.array([0.03, 0.3])
    a.loglog(hh, 0.6 * hh ** 2, "k:", lw=1.2, label="slope 2 (O(h²))")
    a.set(xlabel="mesh size h", ylabel="error",
          title="(d) mesh convergence\n|λ₁ − 2| (solid), |λ_next(h) − λ_next(0)| (dashed)")
    a.legend(fontsize=6.5, ncol=2)
    fig.tight_layout()
    fig.savefig(os.path.join(VIS, "lawson_mk_spectral_atlas.png"), dpi=300)
    plt.close(fig)


# ------------------------------------------------------------------ Figure 2
def stereo(X, T):
    rng = np.random.default_rng(0)
    cand = rng.normal(size=(4000, 4))
    cand /= np.linalg.norm(cand, axis=1, keepdims=True)
    from scipy.spatial import cKDTree
    d, _ = cKDTree(X).query(cand)
    p = cand[np.argmax(d)]
    B = np.linalg.qr(np.c_[p, rng.normal(size=(4, 3))])[0]
    B = B[:, [1, 2, 3, 0]] * np.r_[1, 1, 1, np.sign(B[:, 0] @ p)]
    Y = X @ B
    return Y[:, :3] / (1 - Y[:, 3:4])


def shaded(P, T, val, cmap, norm):
    tri = P[T]
    n = np.cross(tri[:, 1] - tri[:, 0], tri[:, 2] - tri[:, 0])
    n /= np.linalg.norm(n, axis=1, keepdims=True) + 1e-12
    light = np.array([0.4, 0.3, 0.87])
    s = 0.45 + 0.55 * np.abs(n @ light)
    c = cmap(norm(val[T].mean(1)))
    c[:, :3] = np.clip(c[:, :3] * s[:, None], 0, 1)
    return tri, c


def fig_gallery():
    sel = [(1, 1), (1, 2), (2, 2), (1, 3), (3, 3), (1, 8), (2, 3), (4, 4), (6, 6)]
    fig = plt.figure(figsize=(12, 12))
    for i, (m, k) in enumerate(sel):
        n = 20 if (m + 1) * (k + 1) <= 9 else (14 if (m + 1) * (k + 1) <= 20 else 12)
        _, d = L.analyse(m, k, n, nev=12, with_chars=False, with_jacobi=False, keep=True)
        X, T = d["surf"]["X"], d["surf"]["T"]
        P = stereo(X, T)
        row = i // 3
        if row == 1:
            val, cmap, lab = d["F"]["Kgauss"], plt.get_cmap("Spectral"), "Gauss curvature K"
            norm = colors.TwoSlopeNorm(vcenter=0, vmin=min(val.min(), -1e-3),
                                       vmax=max(val.max(), 1e-3))
        else:
            ov = d["ov"]
            j = [i2 for i2 in range(1, len(ov)) if ov[i2] < 0.5][0]
            val = d["U"][:, j]
            cmap = plt.get_cmap("twilight_shifted" if row == 0 else "coolwarm")
            lab = f"first non-coordinate mode, λ = {d['vals'][j]:.3f}"
            v = np.abs(val).max()
            norm = colors.Normalize(-v, v)
        ed = np.linalg.norm(P[T] - P[T[:, [1, 2, 0]]], axis=2).max(1)
        T = T[ed < 4 * np.median(ed)]  # cut away the blow-up around the projection pole
        tri, c = shaded(P, T, val, cmap, norm)
        a = fig.add_subplot(3, 3, i + 1, projection="3d")
        a.add_collection3d(Poly3DCollection(tri, facecolors=c, edgecolor="none"))
        lo, hi = np.percentile(P, 1, axis=0), np.percentile(P, 99, axis=0)
        ctr, rad = (lo + hi) / 2, (hi - lo).max() / 2
        a.set(xlim=(ctr[0] - rad, ctr[0] + rad), ylim=(ctr[1] - rad, ctr[1] + rad),
              zlim=(ctr[2] - rad, ctr[2] + rad))
        a.set_box_aspect((1, 1, 1))
        a.view_init(elev=24, azim=35)
        a.set_axis_off()
        a.set_title(f"ξ{m},{k}  (genus {m * k})\n{lab}", fontsize=9)
    fig.suptitle("Lawson minimal surfaces ξ_{m,k} ⊂ S³, stereographic projection to R³ (cut open around the projection pole)",
                 fontsize=13)
    fig.tight_layout()
    fig.savefig(os.path.join(VIS, "lawson_3d_stereographic_gallery.png"), dpi=300)
    plt.close(fig)


# ------------------------------------------------------------------ Figure 3
def fig_nodal(m=1, k=3, n=32):
    rec, d = L.analyse(m, k, n, nev=20, with_jacobi=False, keep=True)
    q, surf = d["q"], d["surf"]
    Z = L.rhombus(q.UV, m, k)
    base = surf["base_idx"]
    import matplotlib.tri as mtri
    tr = mtri.Triangulation(Z[:, 0], Z[:, 1], q.T)
    fig, ax = plt.subplots(2, 4, figsize=(15, 7.6))
    ax = ax.ravel()
    # chambers
    a = ax[0]
    s, t = q.UV[:, 0], q.UV[:, 1]
    ch = (t <= s).astype(int) + 2 * (s + t <= 1).astype(int)
    a.tripcolor(tr, ch.astype(float), cmap="Pastel1", shading="gouraud")
    lam = Z[:, 0].max()
    a.plot([-lam, 0, lam, 0, -lam], [0, 1, 0, -1, 0], "k-", lw=2)
    a.plot([-lam, lam], [0, 0], "--", color="#d55181", lw=1.5)
    a.plot([0, 0], [-1, 1], "--", color="#2a78d6", lw=1.5)
    for (x, y, lab) in [(-lam, 0, "P₁"), (lam, 0, "P₂"), (0, 1, "Q₁"), (0, -1, "Q₂")]:
        a.annotate(lab, (x, y), xytext=(x * 1.15 + (0.05 if x == 0 else 0), y * 1.1),
                   fontsize=10, ha="center")
    a.text(-lam / 2 - 0.05, 0.55, "edge P₁Q₁: geodesic\nR = π-rotation\n(N/D by R-parity)",
           fontsize=6.5, ha="right")
    a.text(0.03, -0.55, "S₁ mirror\n(Q₁Q₂ line)", fontsize=6.5, color="#2a78d6")
    a.text(lam * 0.35, 0.06, "S₂ mirror (P₁P₂)", fontsize=6.5, color="#d55181")
    a.set_title(f"ξ{m},{k}: fundamental quadrilateral\n4 chambers = fundamental domains of G",
                pad=18)
    a.set_aspect("equal")
    a.set_axis_off()
    vals, U, ov = d["vals"], d["U"], d["ov"]
    cl = L.clusters(vals)
    lab_of = {}
    for c, idx in enumerate(cl):
        info = rec["clusters"][c]
        tag = "coord" if info["coord_overlap"] > 0.5 else f"dim {info['dim']}"
        if info["dim"] == 1:
            tag += " " + "".join("N" if g > 0 else "D" for g in info["gen_chars"])
        for i in idx:
            lab_of[i] = tag
    for p in range(6):
        j = p + 1
        a = ax[p + 1]
        u = U[base, j]
        v = np.abs(u).max()
        a.tripcolor(tr, u, cmap="coolwarm", vmin=-v, vmax=v, shading="gouraud")
        a.tricontour(tr, u, levels=[0], colors="k", linewidths=1.3)
        a.plot([-lam, 0, lam, 0, -lam], [0, 1, 0, -1, 0], color="0.3", lw=1)
        a.set(title=f"u{j}: λ = {vals[j]:.4f}  [{lab_of[j]}]", aspect="equal")
        a.set_axis_off()
    a = ax[7]
    for i, e in enumerate(vals[1:], 1):
        coord = ov[i] > 0.5
        a.hlines(e, 0.1, 0.9, color="#e34948" if coord else "#2a78d6", lw=2 if coord else 1.2)
    a.axhspan(1, 2, color="#e34948", alpha=0.12)
    a.axhspan(2, rec["min_non_coordinate"], xmin=0.92, xmax=1, color="#1baf7a", alpha=0.5)
    a.text(0.5, 1.5, "unproven zone\n1 < λ < 2: empty", ha="center", va="center", fontsize=8)
    a.text(0.5, 2.06, "coordinate eigenspace λ = 2 (mult 4)", ha="center", fontsize=7,
           color="#b02a2a")
    a.set(xlim=(0, 1), ylim=(0, vals[-1] + 0.5), xticks=[], ylabel="eigenvalue",
          title=f"spectrum of ξ{m},{k}: gap above 2 = {rec['gap_above_2']:.3f}")
    fig.suptitle("Nodal lines (black) of the first six non-constant eigenmodes on the "
                 "fundamental quadrilateral (conformal rhombus coordinates)", fontsize=12)
    fig.tight_layout()
    fig.savefig(os.path.join(VIS, "lawson_irrep_nodal_domains.png"), dpi=300)
    plt.close(fig)


def main():
    os.makedirs(VIS, exist_ok=True)
    R = load()
    conv = json.load(open(os.path.join(RES, "lawson_convergence.json")))
    fig_atlas(R, conv)
    fig_nodal()
    fig_gallery()
    print("figures written to", VIS)


if __name__ == "__main__":
    main()
