"""Pictures of the immersed three-sheet surfaces (7680 x 4320 pixels), in visuals_gluing/.

    python3 numerics/unordered_yau.py
    (cd numerics/gluing_explorer && npm install && npm run bundle)
    python3 numerics/unordered_figures.py [chart|render|previews]        # `render` needs Node with Playwright
"""
import base64
import json
import sys
import tempfile
from pathlib import Path

import gluing_figures as gf
import gluing_yau as gy
import matplotlib.pyplot as plt
import numpy as np
import unordered_yau as uy
from gluing_figures import AQUA, BG, BLUE, DIM, INK, canvas, style

PINK = "#ff2e88"


def chart():
    S = [r for r in json.loads((gy.OUT / "unordered.json").read_text()) if r["n"] == 24]
    fig = canvas("Out of order: three balanced sheets that break the bound",
                 "Closed immersed minimal surfaces in S³. The sheets A and B lie at the same height and cross. "
                 "Both are joined to C, but not to each other.")
    a = fig.add_axes([0.07, 0.15, 0.41, 0.66])
    X, _ = uy.piece(3, 5, 28)
    k = X.shape[0] // 2
    ang, t = np.arctan2(X[:, 0, 1], X[:, 0, 0]), uy.height(X[:, 0])     # the curve arg z2 = 0
    per = 2 * np.pi / 3
    for j in range(-1, 5):
        for s in (1, -1):
            for shift, c in ((0, BLUE), (per / 2, PINK)):
                a.plot(shift + j * per + s * ang[k:], t[k:], color=c, lw=9, solid_capstyle="round", zorder=3)
                a.plot(shift + j * per + s * ang[:k + 1], t[:k + 1], color=AQUA, lw=9, solid_capstyle="round", zorder=2)
    a.axhline(0, color=INK, lw=2, ls=(0, (6, 6)), zorder=1)
    style(a, "position along the first circle (angle)", "height over the Clifford torus")
    a.set(xlim=(0, 2 * np.pi), ylim=(-0.3, 0.2), xticks=[0, np.pi, 2 * np.pi])
    a.set_xticklabels(["0", "π", "2π"])
    for x, y, s in ((np.pi / 3, 0.17, "A: +1"), (2 * np.pi / 3, 0.17, "B: −1"), (np.pi / 6, -0.272, "C: 0")):
        a.text(x, y, s, fontsize=30, ha="center", va="center")
    fig.text(0.07, 0.845, "Cut along a row of necks, genus 31", fontsize=36, va="center")
    b = fig.add_axes([0.56, 0.15, 0.40, 0.66])
    b.axhspan(0.03, 1.985, color=PINK, alpha=0.10, lw=0)
    x = range(len(S))
    b.axhline(4 / 3, color=INK, lw=3, ls=(0, (6, 6)))
    b.text(-0.35, 4 / 3 + 0.05, "limit 4/3 (for the model, in Lean)", fontsize=27, va="bottom")
    b.scatter(x, [r["matched"] for r in S], s=900, facecolor="none", edgecolor=INK, lw=5, zorder=3)
    b.scatter(x, [r["first"] for r in S], s=900, color=PINK, edgecolor=BG, lw=3, zorder=4)
    b.scatter(np.repeat(x, 4), np.ravel([r["lam"][2:6] for r in S]), s=600, color=BLUE, edgecolor=BG, lw=3, zorder=3)
    b.scatter(x, [0] * len(S), s=500, color=INK, zorder=3)
    for i, r in zip(x, S):
        b.text(i, r["first"] - 0.1, f"{r['first']:.3f}", ha="center", va="top", fontsize=28)
    style(b, "genus", "eigenvalue")
    b.set(xlim=(-0.5, len(S) - 0.5), ylim=(-0.12, 2.35), xticks=list(x))
    b.set_xticklabels([f"{r['genus']:.0f}" for r in S])
    fig.text(0.56, 0.845, "First eigenvalues", fontsize=36, va="center")
    h = [plt.Line2D([], [], color=c, lw=9, label=t) for c, t in ((BLUE, "sheet A"), (PINK, "sheet B"), (AQUA, "sheet C"))]
    fig.legend(handles=h, loc="lower center", ncol=3, fontsize=28, bbox_to_anchor=(0.275, 0.01))
    h = [plt.Line2D([], [], ls="", marker="o", ms=26, color=PINK, label="λ₁, computed"),
         plt.Line2D([], [], ls="", marker="o", ms=26, mfc="none", mec=INK, mew=5, label="from matching alone"),
         plt.Line2D([], [], ls="", marker="o", ms=22, color=BLUE, label="2: the coordinates")]
    fig.legend(handles=h, loc="lower center", ncol=3, fontsize=28, bbox_to_anchor=(0.76, 0.01))
    gf.save(fig, "12_unordered_8k.png")


def pack(ka, kb, n=36):
    """One neck pair as a full annulus, and the isometries that build the closed surface from it."""
    X, T = uy.piece(ka, kb, n)
    ny, nq, _ = X.shape
    N = gy.normals(X.reshape(-1, 4), T).reshape(ny, nq, 4)
    k = ny // 2
    val = np.where(np.arange(ny) > k, 1.0, 0.02)                 # not 0: the page paints zeros black
    for _ in range(max(2, k // 6)):                          # soften the change of colour in the neck
        val[1:-1] = (val[:-2] + 2 * val[1:-1] + val[2:]) / 4
    parts = []
    for sa, sb, back in ((1, 1, 0), (-1, 1, 1), (-1, -1, 0), (1, -1, 1)):
        f = np.array([1, sa, 1, sb])
        parts.append(((X * f)[:, ::-1] if back else X * f, (N * f)[:, ::-1] if back else N * f))
    Y, M = [np.concatenate([p[c] if i == 0 else p[c][:, 1:] for i, p in enumerate(parts)], 1) for c in (0, 1)]
    ca = np.pi / ka
    flip = gy.rot(ca, 0) @ np.diag([1, -1, 1, -1])           # exchanges A and B
    G = np.array([gy.rot(2 * i * ca, 2 * np.pi * j / kb) @ g for i in range(ka) for j in range(kb)
                  for g in (np.eye(4), flip)])
    v = np.repeat(val, Y.shape[1])
    b64 = lambda a, t="<f4": base64.b64encode(np.ascontiguousarray(a, t).tobytes()).decode()
    F, U = Y.reshape(-1, 4), M.reshape(-1, 4)
    return dict(k=3, l=1, kind=1, genus=2 * ka * kb + 1, lam=0, lam5=0, ny=ny, nx=Y.shape[1], X=b64(F),
                N=b64(np.vstack([U, U])), F=b64(F), G=b64(G), torus=[0] * len(G),
                next=b64(np.round(32767 * np.concatenate([v, -v] * (ka * kb))), "<i2"),
                pole=[0, 0, 0, 1], open=[0, 0, 0, 1], scale=0.66)


def page():
    data = [pack(3, 5)] * 4                                  # the page opens with surface number 3
    html = (gf.SRC / "index.html").read_text().replace("/*DATA*/null", json.dumps(data))
    f = Path(tempfile.mkdtemp()) / "unordered.html"
    f.write_text(html.replace("/*BUNDLE*/", (gf.SRC / "bundle.js").read_text().replace("</script", "<\\/script")))
    return f


VIEWS = [(dict(id=0, color="next", open=False, circles=False, cam=[4.2, 4.6, 5.2]), "Genus 31", "The whole surface"),
         (dict(id=0, color="next", open=False, circles=False, cut=True, cam=[4.2, 4.6, 5.2]), "Genus 31, cut open",
          "A and B cross; C lies on the other side")]


def render():
    f = page()
    gf.stills = lambda: f
    gf.board(VIEWS, 2, "An immersed minimal surface with λ₁ < 2",
             "Magenta and blue: the sheets A and B, where the first eigenfunction is +1 and −1. Pale: the sheet C, where it is 0.",
             "13_unordered_surface_8k.jpg")


previews = gf.previews

if __name__ == "__main__":
    for step in sys.argv[1:] or ["chart", "render", "previews"]:
        globals()[step]()
