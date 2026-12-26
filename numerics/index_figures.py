"""Figures for the report on Morse index and nullity (7680 x 4320 pixels), in visuals_index/.

    python3 numerics/index_yau.py
    (cd numerics/gluing_explorer && npm install && npm run bundle)
    python3 numerics/index_figures.py [flow|budget|modes|previews ...]      # `modes` needs Node with Playwright
"""
import base64
import json
import sys
import tempfile
from pathlib import Path

import gluing_figures as gf
import gluing_yau as gy
import index_yau as iy
import matplotlib.pyplot as plt
import numpy as np
from gluing_figures import AQUA, BG, BLUE, DIM, INK, ORANGE, canvas, style

VIS = gf.VIS = gy.ROOT / "visuals_index"
DATA = gy.ROOT / "results_index" / "index.json"
GREY = "#6f6b96"
NAMES = {"xi_2,1": "Lawson ξ(2,1), genus 2", "xi_3,1": "Lawson ξ(3,1), genus 3", "xi_2,2": "Lawson ξ(2,2), genus 4",
         "xi_3,2": "Lawson ξ(3,2), genus 6", "xi_3,3": "Lawson ξ(3,3), genus 9", "2 tori, A": "glued tori, genus 9"}


def flow():
    """Eigenvalues of -Lap - 2 - s|A|^2 from the Laplacian (s = 0) to the Jacobi operator (s = 1)."""
    D = json.loads(DATA.read_text())
    R = {r["name"]: r for r in D["surfaces"]}
    fig = canvas("From the Laplacian to the Jacobi operator: every index direction has an origin",
                 "Eigenvalues of −Δ − 2 − s|A|². They only move down. Index = curves below 0 at s = 1.")
    tau = dict(name="tau", s=R["xi_2,1"]["s"], path=D["tau_path"], index=12)
    for n, (r, t) in enumerate(((R["xi_2,1"], "Embedded: Lawson ξ(2,1), genus 2"),
                                (R["2 tori, A"], "Embedded: glued tori, genus 9"),
                                (tau, "Immersed: Lawson’s torus τ(3,1)"))):
        a = fig.add_axes([0.06 + 0.315 * n, 0.15, 0.27, 0.66])
        P, s, i = np.array(r["path"]), r["s"], r["index"]
        low = P[0] < -0.1
        zero = np.abs(P[0]) <= 0.1
        cnt = dict(low=0, flow=0)
        for q in range(P.shape[1])[::-1]:
            if low[q] and q:
                c, w = ORANGE, 8
                cnt["low"] += 1
            elif low[q] or zero[q]:
                c, w = BLUE, 6
            elif q < i:
                c, w = AQUA, 6
                cnt["flow"] += 1
            else:
                c, w = GREY, 3
            a.plot(s, P[:, q], color=c, lw=w, zorder=3 if c != GREY else 2)
        a.axhline(0, color=INK, lw=3, zorder=1)
        style(a, "s", "eigenvalue" if n == 0 else "")
        a.set(xlim=(0, 1), ylim=(-13, 5))
        fig.text(0.06 + 0.315 * n, 0.862, t, fontsize=38, va="center")
        fig.text(0.06 + 0.315 * n, 0.832, f"index {i} = 5 + {cnt['low']} low + {cnt['flow']} crossing", fontsize=30,
                 va="center", color=DIM)
    fig.legend(handles=[plt.Line2D([], [], color=c, lw=9, label=t) for c, t in
                        ((BLUE, "constant and coordinates (always 5)"), (ORANGE, "eigenvalue of −Δ below 2: Yau’s bound fails"),
                         (AQUA, "crosses zero on the way"), (GREY, "stays positive, or nullity"))],
               loc="lower center", ncol=4, fontsize=29, bbox_to_anchor=(0.5, 0.02))
    gf.save(fig, "01_spectral_flow_8k.png")


def budget():
    """Index = 5 + N + F for embedded and immersed surfaces."""
    D = json.loads(DATA.read_text())
    fig = canvas("What the Morse index is made of", "Index = 5 + (eigenvalues of −Δ between 0 and 2) + (crossings). "
                 "Yau’s conjecture says that embedded surfaces have no orange part.")
    R = [r for r in D["surfaces"] if r["name"] in NAMES]
    rows = [(NAMES[r["name"]], 0, r["index"] - 5) for r in sorted(R, key=lambda r: r["index"])]
    imm = [(f"torus τ({t['m']},{t['k']})", t["N"], t["flow"]) for t in D["tau"] if t["m"] < 10 and t["m"] > 1]
    top = max(5 + a + b for _, a, b in rows + imm)
    for n, (rw, t) in enumerate(((rows, "Embedded surfaces"), (imm, "Immersed tori"))):
        a = fig.add_axes([(0.18, 0.62)[n], 0.15, 0.34, 0.68])
        for y, (_, low, fl) in enumerate(rw[::-1]):
            x = 0
            for v, c in ((5, BLUE), (low, ORANGE), (fl, AQUA)):
                if v:
                    a.barh(y, v, left=x, height=0.62, color=c, edgecolor=BG, lw=5, zorder=3)
                    a.text(x + v / 2, y, str(v), ha="center", va="center", fontsize=30, color="#ffffff", zorder=4,
                           fontweight="bold")
                    x += v
            a.text(x + 0.6, y, str(x), va="center", fontsize=32)
        a.set(yticks=range(len(rw)), xlim=(0, top + 4))
        a.set_yticklabels([r[0] for r in rw[::-1]])
        style(a, "Morse index", "")
        a.grid(axis="y", visible=False)
        fig.text((0.18, 0.62)[n], 0.862, t, fontsize=38, va="center")
    fig.legend(handles=[plt.Rectangle((0, 0), 1, 1, color=c, label=t) for c, t in
                        ((BLUE, "constant and coordinates"), (ORANGE, "eigenvalues of −Δ in (0, 2)"), (AQUA, "crossings"))],
               loc="lower center", ncol=3, fontsize=30, bbox_to_anchor=(0.5, 0.02))
    gf.save(fig, "02_index_budget_8k.png")


def modes():
    """Eight Jacobi modes on the glued surface of genus 9, drawn with the gluing explorer."""
    job = (2, 1, 1, 28)
    base = gf.pack((job, 4))
    q = gy.build(*job)
    X, T, idx, G = q.closed()
    T = gy.oriented(T)
    _, H, L, _ = iy.matrices(X, T)
    mu, V = iy.lowest(H, L, 33)
    ny, n1 = q.shape
    pick = [0, 1, 5, 9, 14, 18, 25, 27]
    data = []
    for i in pick:
        A = V[:, i][idx].T.reshape(ny, n1, -1)
        for ax, n in ((0, ny), (1, n1)):
            A = gf.CubicSpline(np.linspace(0, 1, n), A, axis=ax)(np.linspace(0, 1, 4 * (n - 1) + 1))
        A = A.reshape(-1, A.shape[-1]).T
        A = np.clip(A / np.abs(V[:, i]).max(), -1, 1)
        data.append(dict(base, next=base64.b64encode(np.round(32767 * A).astype("<i2").tobytes()).decode()))
    html = (gf.SRC / "index.html").read_text().replace("/*DATA*/null", json.dumps(data))
    page = Path(tempfile.mkdtemp()) / "modes.html"
    page.write_text(html.replace("/*BUNDLE*/", (gf.SRC / "bundle.js").read_text().replace("</script", "<\\/script")))
    gf.stills = lambda: page
    kind = lambda i: "lowest mode, one sign" if i == 0 else "nullity: a rotation of S³" if i > 25 else "decreases area"
    cams = ([4.0, 3.2, 6.0], [-1.9, -2.8, 7.1])
    gf.board([(dict(id=n, color="next", cam=cams[n % 2]), f"mode {i + 1},  μ = {mu[i]:.2f}".replace("-", "−"), kind(i))
              for n, i in enumerate(pick)], 4, "Jacobi modes of a glued surface of genus 9: index 26, nullity 6",
             "Blue: push to one side. Magenta: push to the other. Black lines: points that stay.", "03_jacobi_modes_8k.jpg")


previews = gf.previews


if __name__ == "__main__":
    (VIS / "previews").mkdir(parents=True, exist_ok=True)
    for step in sys.argv[1:] or ["flow", "budget", "modes", "previews"]:
        globals()[step]()
