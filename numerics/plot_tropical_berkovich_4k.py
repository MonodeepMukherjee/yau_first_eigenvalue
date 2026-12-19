#!/usr/bin/env python3
"""4K figures for the tropical / Berkovich / moment-polytope sweep.

Reads results/tropical_berkovich_plotdata.json (written by tropical_berkovich_moment_attack.py)
and writes two 3840x2160 PNGs to visuals/ and docs/figures/.
"""
from __future__ import annotations

import json
import shutil
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402
from matplotlib.colors import LogNorm  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
DATA = json.loads((ROOT / "results" / "tropical_berkovich_plotdata.json").read_text())
OUT = [ROOT / "visuals", ROOT / "docs" / "figures"]
FIGSIZE, DPI = (12.8, 7.2), 300
C1, C2, C3, C4 = "#2a6f97", "#c0504d", "#6a994e", "#8e6c8a"
plt.rcParams.update({"font.size": 8, "axes.spines.top": False, "axes.spines.right": False})


def save(fig, name):
    p = OUT[0] / name
    OUT[0].mkdir(exist_ok=True)
    OUT[1].mkdir(parents=True, exist_ok=True)
    fig.savefig(p, dpi=DPI)
    shutil.copy(p, OUT[1] / name)
    plt.close(fig)
    print("wrote", p)


def dashboard():
    rows = DATA["rows"]
    fig, ax = plt.subplots(2, 2, figsize=FIGSIZE, constrained_layout=True)

    # (A) skeleton lambda_1 vs genus
    a = ax[0, 0]
    sk = [r for r in rows if r["part"] == "skeleton" and r["family"] == "K2m1"]
    tv = [r for r in rows if r["part"] == "skeleton" and r["family"] == "trivalent"]
    a.axhspan(1, 2, color="0.92", zorder=0, label="Choi-Wang/coordinate band [n/2, n]")
    a.plot([r["genus"] for r in sk], [r["lambda1_exact"] for r in sk], "-", color=C1,
           lw=1.5, label=r"$K_{2,g+1}$ skeleton, exact")
    a.plot([r["genus"] for r in sk], [r["lambda1_fem40k"] for r in sk], "o", ms=2.5,
           color=C1, mfc="none", label="cable FEM, 40k nodes")
    a.plot([r["genus"] for r in tv], [r["lambda1_exact"] for r in tv], "s-", ms=2,
           lw=1, color=C2, label="trivalent skeleton (theta, K4, prism)")
    lw = DATA["lawson"]
    if lw:
        a.plot([r["genus"] for r in lw], [r["lambda1"] for r in lw], "D", ms=3.5,
               color=C3, label=r"Lawson $\xi_{g,1}$ mesh (earlier runs)")
    a.set_yscale("log")
    a.set_ylim(0.01, 10)
    a.set_xlabel("genus g")
    a.set_ylabel(r"$\lambda_1$")
    a.set_title(r"(A) Skeleton $\lambda_1$ at fixed edge length $\ell^*=\pi/(2\sqrt{2})$",
                loc="left")
    a.legend(fontsize=6, frameon=False, loc="lower left")

    # (B) dumbbell phase diagram
    b = ax[0, 1]
    db = [r for r in rows if r["part"] == "dumbbell"]
    eps = sorted({r["eps"] for r in db})
    ws = sorted({r["w_neck"] for r in db})
    Z = np.array([[next(r["lambda1"] for r in db if r["eps"] == e and r["w_neck"] == w)
                   for e in eps] for w in ws])
    pc = b.pcolormesh(eps, ws, Z, shading="nearest", cmap="viridis",
                      norm=LogNorm(Z.min(), 2.5))
    b.set_yscale("log")
    b.set_xlabel(r"edge-length asymmetry $\varepsilon$")
    b.set_ylabel("neck weight w")
    bal = [r for r in rows if r["part"] == "balanced_ref"]
    b.set_title("(B) Single-neck dumbbell: never balanced (Lean no_single_edge_neck)",
                loc="left")
    b.text(0.02, 0.04, f"max over map: $\\lambda_1$ = {Z.max():.3f} < n/2 = 1\n"
           "balanced $K_{2,8}$ ref: "
           f"$\\lambda_1 \\in$ [{min(r['lambda1'] for r in bal):.3f}, "
           f"{max(r['lambda1'] for r in bal):.3f}]", transform=b.transAxes, color="w",
           fontsize=6.5)
    fig.colorbar(pc, ax=b, label=r"$\lambda_1$")

    # (C) moment polytope lattice spectrum
    c = ax[1, 0]
    cmap = plt.get_cmap("viridis")
    for p in DATA["poly"]:
        n, k = p["n"], p["k"]
        if k != n // 2:
            continue
        cv = p["curve"]
        x = np.array([r["c"] for r in cv]) - k / n
        col = cmap((n - 3) / 5)
        c.plot(x, [r["lambda1_lattice"] / n for r in cv], color=col, lw=1.2,
               label=f"n={n}, k={k}")
        c.plot(x[::12], [r["lambda1_sl"] / n for r in cv][::12], "o", ms=2, color=col,
               mfc="none")
    c.axhline(1, color="k", lw=0.6, ls="--")
    c.set_xlim(-0.35, 0.35)
    c.set_ylim(0, 1.1)
    c.set_xlabel(r"slice offset $c - k/n$ (DH barycenter at 0)")
    c.set_ylabel(r"$\min(\langle Q_P m,m\rangle,\ \lambda_{\rm inv}) / n$")
    c.set_title("(C) Lattice shells on S^k(sqrt c) x S^{n-k}: = n only at balance "
                "(dots: SL FEM)", loc="left")
    c.legend(fontsize=6, frameon=False, ncol=2)

    # (D) degeneration proxies
    d = ax[1, 1]
    for proxy, col, lab in (("skeleton_asymmetry", C1, r"skeleton asymmetry $\varepsilon=t$"),
                            ("clifford_offbalance_n4", C2, r"Clifford off-balance $c=1/2+t$")):
        sel = [r for r in rows if r["part"] == "degeneration" and r["proxy"] == proxy]
        t = np.array([r["t"] for r in sel])
        dev = np.array([r["dev"] for r in sel])
        s = np.polyfit(np.log(t), np.log(dev), 1)[0]
        d.loglog(1 / t, dev, "o-", ms=3, color=col, label=f"{lab}, slope {s:.2f}")
    d.set_xlabel(r"$1/t$ (log scale)")
    d.set_ylabel(r"$|\lambda_1 - n|$")
    d.set_title("(D) Degeneration proxies (not surfaces)", loc="left")
    d.legend(fontsize=6.5, frameon=False)
    fig.suptitle("Tropical / Berkovich skeleta and moment polytopes: model spectra "
                 "(Yau's conjecture remains open)", fontsize=10)
    save(fig, "tropical_berkovich_spectral_bridge_4k.png")


def geometry_3d():
    fig = plt.figure(figsize=FIGSIZE, constrained_layout=True)

    # Clifford torus xi_{1,1} in S^3, stereographic projection
    ax = fig.add_subplot(1, 3, 1, projection="3d")
    u, v = np.meshgrid(np.linspace(0, 2 * np.pi, 160), np.linspace(0, 2 * np.pi, 160))
    r = 1 / np.sqrt(2)
    x1, x2, x3, x4 = r * np.cos(u), r * np.sin(u), r * np.cos(v), r * np.sin(v)
    den = 1 - x4 + 1e-9
    X, Y, Z = x1 / den, x2 / den, x3 / den
    clip = np.sqrt(X ** 2 + Y ** 2 + Z ** 2) < 4
    Zc = np.where(clip, Z, np.nan)
    ax.plot_surface(X, Y, Zc, facecolors=plt.cm.viridis((np.cos(v) + 1) / 2),
                    rstride=2, cstride=2, linewidth=0, antialiased=True, alpha=0.95)
    ax.set_title(r"Clifford torus $\xi_{1,1}\subset S^3$ (stereographic), $\lambda_1=2$")
    ax.set_box_aspect((1, 1, 1))
    ax.set_axis_off()

    # Amoeba of 1 + z + w = 0, its tropical spine, and the K_{2,4} skeleton
    ax = fig.add_subplot(1, 3, 2, projection="3d")
    th = np.linspace(-np.pi, np.pi, 900)
    rr = np.logspace(-3, 3, 900)
    R, TH = np.meshgrid(rr, th)
    zz = R * np.exp(1j * TH)
    ww = -1 - zz
    lx, ly = np.log(np.abs(zz)), np.log(np.abs(ww) + 1e-12)
    m = (np.abs(lx) < 4) & (np.abs(ly) < 4)
    ax.scatter(lx[m][::7], ly[m][::7], 0 * lx[m][::7], s=0.3, c=C1, alpha=0.25)
    for dx, dy in ((-4, 0), (0, -4), (4, 4)):
        ax.plot([0, dx], [0, dy], [0, 0], color=C2, lw=2)
    hubs = np.array([[-1.5, -1.5, 2.2], [1.5, 1.5, 2.2]])
    mids = np.array([[np.cos(a) * 1.4, -np.sin(a) * 1.4, 2.2 + 0.6 * np.sin(2 * a)]
                     for a in np.linspace(0.3, 2.8, 4)])
    for mpt in mids:
        for h in hubs:
            ax.plot(*np.c_[h, mpt], color=C4, lw=1.4)
    ax.scatter(*hubs.T, s=25, c="k")
    ax.scatter(*mids.T, s=15, c=C4)
    ax.set_title("Amoeba of 1+z+w=0, tropical spine (red),\n"
                 r"balanced skeleton $K_{2,4}$ (genus 3, above)")
    ax.set_axis_off()

    # Delzant prism Delta_2 x Delta_1 (S^5 x S^3 in S^9, n = 8), weight lattice by shell
    ax = fig.add_subplot(1, 3, 3, projection="3d")
    n, k = 8, 5
    cbal = k / n
    tri = np.array([[0, 0], [1, 0], [0.5, np.sqrt(3) / 2]])
    for z in (0, 1):
        ax.plot(*np.c_[tri.T, tri[0]], [z] * 4, color="0.3", lw=1)
    for p in tri:
        ax.plot([p[0]] * 2, [p[1]] * 2, [0, 1], color="0.3", lw=1)
    pts, vals = [], []
    D = 4
    for d1 in range(D + 1):
        for a1 in range(d1 + 1):
            for a2 in range(d1 + 1 - a1):
                a3 = d1 - a1 - a2
                bc = np.array([a1, a2, a3]) / D
                xy = bc @ tri + (1 - bc.sum()) * tri.mean(0)
                for d2 in range(D + 1):
                    for b1 in range(d2 + 1):
                        if d1 == d2 == 0:
                            continue
                        z = 0.5 + (b1 - (d2 - b1)) / (2 * D)
                        pts.append([xy[0], xy[1], z])
                        vals.append(d1 * (d1 + k - 1) / cbal
                                    + d2 * (d2 + n - k - 1) / (1 - cbal))
    pts, vals = np.array(pts), np.array(vals)
    sc = ax.scatter(*pts.T, c=vals, cmap="viridis", s=10, norm=LogNorm(n, vals.max()))
    fig.colorbar(sc, ax=ax, shrink=0.6, label=r"shell $\langle Q_P m,m\rangle$ (min = n = 8)")
    ax.set_title(r"Moment polytope $\Delta_2\times\Delta_1$ of $S^5\times S^3\subset S^9$," + "\n"
                 "weights coloured by eigenvalue shell")
    ax.set_axis_off()
    save(fig, "amoeba_moment_polytope_minimal_3d_4k.png")


if __name__ == "__main__":
    dashboard()
    geometry_3d()
