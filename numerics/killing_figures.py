"""Explorer, 8K figures (7680 x 4320), animation and 3D models for the report on rotations of S^3.

    (cd numerics/killing_explorer && npm install && npm run bundle)
    python3 numerics/killing_yau.py && python3 numerics/killing_two_piece.py
    python3 numerics/killing_figures.py [explorer hero jacobi gauss immersed necks sectors room checks cuts combined
                                         animation models previews ...]

Renders need Node with Playwright and Chromium.
"""
import base64
import json
import multiprocessing as mp
import subprocess
import sys
import tempfile
from functools import partial
from pathlib import Path

import gluing_figures as gf
import killing_yau as ky
import matplotlib.pyplot as plt
import numpy as np
from gluing_figures import AQUA, BLUE, DIM, INK, ORANGE, canvas, pole, shots, stereographic, style

VIS = gf.VIS = ky.ROOT / "visuals_killing"
MOD, SRC = ky.ROOT / "models_killing", ky.ROOT / "numerics" / "killing_explorer"
GREY = "#8f8ab8"
XI = "Lawson ξ({},{}), genus {}"
NAME = dict(xi=lambda m, k: XI.format(m, k, m * k), tau=lambda m, k: f"Lawson torus τ({m},{k}), immersed",
            otsuki=lambda p, q: f"Otsuki torus {p}/{q}, immersed")
SHOW = [("xi", (1, 1), 28), ("xi", (2, 1), 28), ("xi", (3, 1), 26), ("xi", (2, 2), 22), ("xi", (3, 2), 18),
        ("xi", (6, 1), 20), ("tau", (3, 1), 60), ("otsuki", (2, 3), 72)]
b64 = lambda a, t: base64.b64encode(np.ascontiguousarray(a, t).tobytes()).decode()
data = lambda: json.loads((ky.OUT / "killing.json").read_text())


def pack(job, nev=11, domains=()):
    """One surface for the page. `domains`: eigenfunctions of which single nodal domains become fields."""
    kind, p, n = job
    s = ky.Surface(*ky.MAKE[kind](*p, n))
    lam, F = s.spectrum(max([nev, *(d + 2 for d in domains)]))
    q = pole(s.X)
    r = np.linalg.norm(stereographic(s.X, q), axis=1)
    fields = [dict(name=f"eigenfunction {i}, λ ≈ {lam[i]:.2f}", v=b64(np.round(32767 * F[:, i] / np.abs(F[:, i]).max()), "<i2"))
              for i in range(1, nev)]
    for i in domains:
        for d in s.domains(F[:, i]):
            f = -np.abs(F[:, i])
            f[d] *= -1
            fields.append(dict(name=f"domain {i}", lam=float(lam[i]), v=b64(np.round(32767 * f / np.abs(f).max()), "<i2"),
                               mean=(s.gauss[:, d] * s.M.diagonal()[None, d, None]).sum(1).tolist(),
                               depth=[ky.depth(s.gauss[c][d], np.eye(3)) for c in (0, 1)]))
    embedded = kind == "xi"
    info = f"{'Embedded' if embedded else 'Crosses itself'}. Computed first eigenvalue {lam[1]:.3f}" + \
        ("; the exact value is 2." if embedded else ", below 2.")
    return dict(name=NAME[kind](*p), info=info, X=b64(s.X, "<f4"), N=b64(s.N, "<f4"), T=b64(s.T, "<u4"), pole=q.tolist(),
                scale=float(1.75 / r.max()), fields=fields)


def page(D):
    html = (SRC / "index.html").read_text().replace("/*DATA*/null", json.dumps(D))
    return html.replace("/*BUNDLE*/", (SRC / "bundle.js").read_text().replace("</script", "<\\/script"))


def still(D):
    f = Path(tempfile.mkdtemp()) / "still.html"
    f.write_text(page(D))
    return f


def explorer():
    with mp.Pool(4) as pool:
        D = pool.map(pack, SHOW, chunksize=1)
    (VIS / "explorer.html").write_text(page(D))


ROT = dict(neck=[0, 0, 0, 0, 0, 1], axis=[1, 0, 0, 0, 0, 0], mix=[.3, .5, -.35, .2, .55, -.45])
CAM = gf.A


def board(page_, items, ncol, title, sub, name):
    gf.stills = lambda: page_
    gf.board(items, ncol, title, sub, name)


def hero():
    page_ = still([pack(("xi", (3, 1), 64), 2), pack(("xi", (3, 2), 48), 2)])
    for i, (a, name, cam) in enumerate(((ROT["mix"], "01_rotation_genus3_8k.jpg", gf.A), (ROT["mix"], "02_rotation_genus6_8k.jpg", gf.B))):
        shots([dict(id=i, a=a, cam=cam, fov=22, count=420, length=1.4, rad=0.009, flow=0.2)], gf.W8, gf.H8, page_)[0].save(
            VIS / name, quality=88)


def jacobi():
    page_ = still([pack(("xi", (3, 1), 48), 2)])
    q = {(0, 1): "01", (0, 2): "02", (0, 3): "03", (1, 2): "12", (1, 3): "13", (2, 3): "23"}
    s = ky.Surface(*ky.lawson(3, 1, 40))
    m = np.asarray(s.M.sum(1)).ravel()
    share = [(s.wedge[:, i] ** 2 * m).sum() / (((s.X @ A.T) ** 2).sum(1) * m).sum() for i, A in enumerate(ky.SO4)]
    items = []
    for i, e in enumerate(q):
        items.append((dict(id=0, a=np.eye(6)[i].tolist(), cam=(gf.A, gf.B)[i % 2], fov=24, rad=0.012, count=240),
                      f"rotation of the ({e[0] + 1},{e[1] + 1})-plane", f"normal part: {100 * share[i]:.0f}% of ∫|K|²"))
    board(page_, items, 3, "Six rotations of the 3-sphere seen by one minimal surface",
          "Lawson’s ξ(3,1), genus 3. White: the motion along the surface. Colour: the motion across it, u. Black: u = 0.",
          "03_six_rotations_8k.jpg")


def gauss():
    """Nodal domains and their images under the Gauss map G+."""
    jobs = [(("xi", (2, 1), 48), (1,)), (("tau", (3, 1), 96), (1,)), (("xi", (3, 1), 44), tuple(range(9, 16)))]
    with mp.Pool(3) as pool:
        D = pool.starmap(partial(pack), [(j, 1, d) for j, d in jobs], chunksize=1)
    # the third column shows the nodal domain whose image is farthest from surrounding the centre
    pick = [0, 0, int(np.argmin([min(f["depth"]) for f in D[2]["fields"]]))]
    page_ = still(D)
    head = ["Embedded, λ = 2", "Immersed, λ < 2", "Embedded, high λ"]
    top, bot = [], []
    for i, (d, k) in enumerate(zip(D, pick)):
        f = d["fields"][k]
        side = int(np.argmin(f["depth"]))
        c = np.array(f["mean"][side])
        c = 7.9 * c / np.linalg.norm(c)
        top.append((dict(id=i, color=k, cut=True, lines=False, cam=gf.A, fov=24), f"{head[i]}: one nodal domain",
                    f"{d['name']}, eigenvalue {f['lam']:.2f}"))
        ok = f["depth"][side] > 0
        bot.append((dict(id=i, color=k, view=("g+", "g-")[side], lines=False, cam=gf.A if ok else (c + [0, 2.5, 0]).tolist(), fov=21),
                    "its Gauss image surrounds the centre" if ok else "its Gauss image fits in a half-sphere",
                    "forced for every λ ≤ 2" if f["lam"] < 2.1 else "possible only for λ > 2"))
        print(head[i], f["lam"], f["depth"])
    board(page_, top + bot, 3, "Every slow nodal domain has a Gauss image that surrounds the centre",
          "Top: the region where an eigenfunction is positive. Bottom: the image of that region under one of the two Gauss "
          "maps to the 2-sphere.", "04_gauss_images_8k.jpg")


def immersed():
    with mp.Pool(4) as pool:
        D = pool.map(partial(pack, nev=3), [("xi", (1, 1), 80), ("tau", (3, 1), 110), ("tau", (5, 3), 100), ("otsuki", (2, 3), 160)],
                     chunksize=1)
    lam = [2.0] + [next(r["lam"][1] for r in data()["surfaces"] if (r["kind"], tuple(r["p"])) == k)
                   for k in (("tau", (3, 1)), ("tau", (5, 3)), ("otsuki", (2, 3)))]
    page_ = still(D)
    names = ["Clifford torus", "Lawson τ(3,1)", "Lawson τ(5,3)", "Otsuki torus 2/3"]
    items = [(dict(id=i, color=0, lines=False, cam=gf.A, fov=28), names[i], ("embedded" if not i else "crosses itself")
              + f", λ₁ = {lam[i]:.3f}") for i in range(4)]
    items += [(dict(id=i, a=ROT["mix"], cam=gf.A, fov=28, count=260, rad=0.01), "a rotation, u",
               "satisfies ∫(|A|² + 2 − λ) u f = 0") for i in range(4)]
    board(page_, items, 4, "Crossing surfaces obey every Killing identity and still vibrate below 2",
          "Top: the first eigenfunction f. Bottom: the normal part u of a rotation. The identities do not see whether a surface "
          "is embedded.", "05_immersed_8k.jpg")


def tail(a, x, y, t, c=INK, **k):
    a.text(x, y, t, fontsize=k.pop("fontsize", 27), color=c, va=k.pop("va", "center"), **k)


def necks():
    """xi_{g,1}: one rotation becomes tangent, but its commutator with the Laplacian grows."""
    R = [r for r in data()["necks"] if r["g"] >= 3]
    g = np.array([r["g"] for r in R])
    t = np.array([r["tangent"] for r in R])
    page_ = still([pack(("xi", (k, 1), n), 2) for k, n in ((3, 40), (6, 40), (10, 40))])
    ims = shots([dict(id=i, a=ROT["neck"], cam=gf.A, fov=24, rad=0.012, count=300) for i in range(3)], 2440, 1900, page_)
    fig = canvas("One rotation is almost a symmetry of high-genus Lawson surfaces, but only in the mean",
                 "Rotation along the circle of necks of ξ(g,1). Colour: normal part u. Away from the necks the surface slides along itself.")
    for i, k in enumerate((3, 6, 10)):
        a = fig.add_axes([0.015 + 0.325 * i, 0.45, 0.318, 0.44])
        a.imshow(ims[i])
        a.axis("off")
        fig.text(0.03 + 0.325 * i, 0.872, f"genus {k}", fontsize=36, va="center")
    a = fig.add_axes([0.06, 0.08, 0.26, 0.29])
    for y, c, n in ((t[:, 5], BLUE, "axis circle"), (t[:, 1:5].mean(1), AQUA, "four mixed planes"), (t[:, 0], ORANGE, "neck circle")):
        a.plot(g, y, "-o", color=c, lw=6, ms=15)
        tail(a, 10.25, y[-1], n)
    a.set(xlim=(2.7, 13), ylim=(0, 1.05), xticks=[3, 4, 6, 8, 10])
    a.set_title("share of the motion across the surface", fontsize=30, pad=22)
    style(a, "genus g", "∫u² / ∫|K|²")
    a = fig.add_axes([0.395, 0.08, 0.26, 0.29])
    a.plot(g, [r["rayleigh"][0] for r in R], "-o", color=ORANGE, lw=6, ms=15)
    a.set(xlim=(2.7, 10.4), ylim=(0, None), xticks=[3, 4, 6, 8, 10])
    a.set_title("frequency of u for the neck rotation", fontsize=30, pad=22)
    style(a, "genus g", "∫|∇u|² / ∫u²")
    a = fig.add_axes([0.72, 0.08, 0.26, 0.29])
    a.plot(g, [r["defect"][0] for r in R], "-o", color=ORANGE, lw=6, ms=15)
    a.set(xlim=(2.7, 10.4), ylim=(0, None), xticks=[3, 4, 6, 8, 10])
    a.set_title("size of the commutator term u·h", fontsize=30, pad=22)
    style(a, "genus g", "root mean square")
    gf.save(fig, "06_necks_8k.png")


def sectors():
    D = data()["sectors"]
    fig = canvas("Rotational symmetry: which Fourier modes can lie below 2?",
                 "Lowest eigenvalue of each mode e^{ikθ} along the orbits. Orange: below 2. A plane rotation protects every mode k ≥ 1; "
                 "a helical one protects none in general.")
    for n, (key, title) in enumerate((("otsuki", "Rotation of one plane: Otsuki tori"), ("tau", "Helical rotation: Lawson’s tori τ(m,k)"))):
        a = fig.add_axes([0.06 + 0.49 * n, 0.13, 0.41, 0.7])
        rows = D[key]
        kmax = 5 if key == "otsuki" else 8
        for r in rows:
            y = np.array(r["low"][:kmax + 1])
            x = np.arange(len(y))
            a.plot(x, y, "-", color=GREY, lw=3, zorder=2)
            lo = y < 2 - 1e-3
            a.plot(x[~lo], y[~lo], "o", color=BLUE, ms=20, mec=gf.BG, mew=3, zorder=3)
            a.plot(x[lo], y[lo], "o", color=ORANGE, ms=20, mec=gf.BG, mew=3, zorder=4)
        a.axhline(2, color=INK, lw=3)
        tail(a, kmax + 0.5, 2, "2", ha="left", fontsize=32)
        if key == "otsuki":
            k = np.arange(1, 6)
            a.plot(k, 1 + k ** 2, color=AQUA, lw=7, zorder=1)
            tail(a, 3.45, 9.5, "proved: λ ≥ 2 + k² − 1", ha="left", fontsize=30)
            a.set_yscale("log")
            a.set(ylim=(0.02, 60), yticks=[0.03, 0.1, 0.3, 1, 2, 5, 10, 30])
            a.set_yticklabels(["0.03", "0.1", "0.3", "1", "2", "5", "10", "30"])
            a.minorticks_off()
        else:
            a.set(ylim=(0, 7))
        a.set(xlim=(-0.3, kmax + 0.4), xticks=range(kmax + 1))
        a.set_title(title, fontsize=38, pad=28)
        style(a, "mode k", "lowest nonzero eigenvalue")
    fig.legend(handles=[plt.Line2D([], [], marker="o", ls="", color=c, ms=20, label=t) for c, t in
                        ((BLUE, "2 or more"), (ORANGE, "below 2"))], loc="lower center", ncol=2, fontsize=30, bbox_to_anchor=(0.5, 0.01))
    gf.save(fig, "07_sectors_8k.png")


def room():
    """Depth of the Gauss image against the eigenvalue, and what the orthogonality relations leave over."""
    D = data()["surfaces"]
    fig = canvas("What the Killing identities allow",
                 "Each condition is necessary for an eigenvalue below 2. Crossing surfaces meet all of them, so none can prove Yau’s bound alone.")
    a = fig.add_axes([0.06, 0.12, 0.42, 0.7])
    for r in D:
        emb = r["kind"] == "xi"
        lam = np.array(r["lam_ext"] if emb else r["lam"])
        y = np.array([min(min(x) for x in d) for d in r["depth"]])
        a.plot(lam[1:], y, "o", color=BLUE if emb else ORANGE, ms=15, mec=gf.BG, mew=2, alpha=0.9, zorder=3 if emb else 4)
    a.axhline(0, color=INK, lw=3)
    a.axvspan(0, 2, color="#ffffff", alpha=0.07, lw=0)
    tail(a, 2.15, 1.1, "← λ ≤ 2: must be above 0", ha="left")
    a.set(xlim=(0, 12), ylim=(-1.05, 1.18))
    a.set_title("Do nodal domains surround the centre under both Gauss maps?", fontsize=34, pad=28)
    style(a, "eigenvalue λ", "depth of the centre in the image (worst domain)")
    a = fig.add_axes([0.56, 0.12, 0.4, 0.7])
    t = np.linspace(0, 2, 21)
    a.fill_between(t, 0, t, color="#ffffff", alpha=0.07, lw=0)
    a.plot(t, t, color=INK, lw=3)
    for r in D:
        emb = r["kind"] == "xi"
        if emb and r["p"] != [2, 1]:
            continue
        a.plot(t, r["room"], color=BLUE if emb else ORANGE, lw=6)
        n = dict(xi="embedded: ξ(2,1)", tau="τ({},{})", otsuki="Otsuki {}/{}", cover="{}-fold cover")[r["kind"]].format(*r["p"])
        tail(a, 2.03, r["room"][-1] + {("tau", 5): 0.045, ("cover", 2): -0.03}.get((r["kind"], r["p"][0]), 0), n)
    tail(a, 1.0, 0.86, "eigenvalue possible below this line", rotation=42, rotation_mode="anchor", ha="left", c=DIM, va="top")
    a.set(xlim=(0, 2.55), ylim=(0, 2.15), xticks=[0, .5, 1, 1.5, 2])
    a.set_title("Least Rayleigh quotient that the orthogonality leaves", fontsize=34, pad=28)
    style(a, "trial eigenvalue λ", "least ∫|∇f|² / ∫f²")
    fig.legend(handles=[plt.Line2D([], [], marker="o", ls="", color=c, ms=20, label=n) for c, n in
                        ((BLUE, "embedded"), (ORANGE, "immersed"))], loc="lower center", ncol=2, fontsize=30, bbox_to_anchor=(0.5, 0.01))
    gf.save(fig, "08_what_is_allowed_8k.png")


def checks():
    D = data()
    fig = canvas("Three identities on refined meshes", "Largest relative defect over all rotations and the first 15 eigenfunctions. "
                 "Dashed: second order.")
    for n, (kind, t) in enumerate((("xi", "Embedded: ξ(2,1), genus 2"), ("tau", "Immersed: τ(3,1)"))):
        a = fig.add_axes([0.07 + 0.48 * n, 0.12, 0.32, 0.7])
        C = [r for r in D["convergence"] if r["kind"] == kind]
        L = [r for r in D["flux"] if r["kind"] == kind]
        x = np.array([r["n"] for r in C], float)
        y0 = max(C[0]["orth"])
        for y, c, nm in (([max(r["orth"]) for r in C], BLUE, "orthogonality (1)"), ([r["commutator"] for r in C], ORANGE, "commutator (2)"),
                         ([r["error"] for r in L], AQUA, "nodal flux (3)")):
            a.loglog(x, y, "-o", color=c, lw=6, ms=17)
            tail(a, x[-1] * 1.08, y[-1], nm)
        a.loglog(x, 2 * y0 * (x[0] / x) ** 2, color=DIM, lw=3, ls=(0, (6, 5)))
        a.set(xticks=x, xlim=(x[0] * 0.9, x[-1] * 1.05))
        a.set_xticklabels([str(int(v)) for v in x])
        a.minorticks_off()
        a.set_title(t, fontsize=38, pad=28)
        style(a, "mesh parameter", "relative defect" if n == 0 else "")
    gf.save(fig, "09_identities_8k.png")


def animation(steps=96, w=960, h=720):
    page_ = still([pack(("xi", (3, 1), 40), 2)])
    a = ROT["axis"]
    im = shots([dict(id=0, a=a, turn=2 * np.pi * i / steps, flow=-i / steps * 2, cam=[3.4, 2.6, 5.6], rad=0.013, count=220, fov=24)
                for i in range(steps)], w, h, page_)
    with tempfile.TemporaryDirectory() as d:
        for i, x in enumerate(im):
            x.save(f"{d}/{i:03d}.png")
        run = lambda *k: subprocess.run(["ffmpeg", "-y", "-loglevel", "error", "-framerate", "24", "-i", f"{d}/%03d.png", *k], check=True)
        run("-c:v", "libx264", "-pix_fmt", "yuv420p", "-crf", "18", str(VIS / "rotation.mp4"))
        run("-vf", "fps=12,scale=560:-1:flags=lanczos,split[a][b];[a]palettegen=128[p];[b][p]paletteuse", str(VIS / "rotation.gif"))


def ramp(v):
    C = np.array([[18, 56, 255], [0, 165, 255], [54, 227, 224], [244, 241, 234], [255, 181, 46], [255, 77, 77], [224, 17, 157]])
    t = 3 + 3 * np.sign(v) * np.abs(v) ** 0.6
    return np.stack([np.interp(t, range(7), C[:, i]) for i in range(3)], 1).round().astype(np.uint8)


def models():
    """GLB with u_A as vertex colour and the plain surface as STL (100 units wide)."""
    import trimesh
    MOD.mkdir(exist_ok=True)
    for kind, p, n in (("xi", (2, 1), 24), ("xi", (3, 1), 22), ("xi", (3, 2), 16), ("xi", (6, 1), 20), ("tau", (3, 1), 60), ("otsuki", (2, 3), 72)):
        s = ky.Surface(*ky.MAKE[kind](*p, n))
        P = stereographic(s.X, pole(s.X))
        P *= 50 / np.abs(P).max()
        u = s.wedge @ (ROT["neck"] if kind == "xi" else ROT["mix"])
        c = ramp(u / np.abs(u).max())
        name = f"{kind}_{p[0]}_{p[1]}"
        trimesh.Trimesh(P, s.T, vertex_colors=c, process=False).export(MOD / f"{name}_rotation.glb")
        trimesh.Trimesh(P, s.T, process=False).export(MOD / f"{name}.stl")


def side(s, w):
    """w with the positive pieces told apart: the largest keeps its values, the others are scaled down (yellow)."""
    import killing_two_piece as kt
    w = w / np.abs(w).max()
    w = np.where(np.abs(w) < 1e-7, 0, w)                           # pieces may touch in points where w = 0
    E = kt.edges(s.T)
    L = kt.labels(E, w > 0)
    c = np.bincount(L[w > 0], minlength=L.max() + 1)
    c[c <= 3] = 0
    extra = (w > 0) & (L != c.argmax())
    E = np.concatenate([E, E[:, ::-1]])
    rim = np.zeros(len(w), bool)
    rim[E[extra[E[:, 0]], 1]] = True                               # scale the rim too: keeps the zero line in place
    return np.where(extra | (rim & (w <= 0)), 0.22 * w, w), int((c > 0).sum())


def cuts():
    """Great spheres cut into two pieces; rotations need not, even on embedded surfaces."""
    import killing_two_piece as kt
    out = ky.Surface(*kt.tp.closed_unordered(3, 5, 26))
    lam, F = out.spectrum(4)
    glued = ky.Surface(*ky.gy.build(2, 1, 1, 48).closed()[:2])
    xi = ky.Surface(*ky.lawson(2, 2, 48))
    v = np.array([.35, .55, -.45, .6])
    b = np.array([-.09, -.32, -.94])
    best = max(((side(glued, sg * glued.gauss[c] @ b)[1], c, sg) for c in (0, 1) for sg in (1, -1)))
    A = np.array([.3, .5, -.35, .2, .55, -.45])
    gb = max((side(xi, sg * xi.gauss[c] @ np.eye(3)[1])[1], c, sg) for c in (0, 1) for sg in (1, -1))
    show = [(glued, glued.X @ v, "Great sphere, embedded surface", "glued tori, genus 9"),
            (glued, best[2] * glued.gauss[best[1]] @ b, "Rotation, embedded surface", "glued tori, genus 9"),
            (xi, gb[2] * xi.gauss[gb[1]] @ np.eye(3)[1], "Rotation, embedded surface", "Lawson ξ(2,2), genus 4"),
            (out, out.X @ v, "Great sphere, crossing surface", "out of order, genus 31"),
            (out, out.wedge @ A, "Rotation, crossing surface", "out of order, genus 31"),
            (out, F[:, 1], "Its first eigenfunction", f"λ₁ = {lam[1]:.2f}, below 2")]
    D, items = [], []
    for i, (s, w, t, st) in enumerate(show):
        q = pole(s.X)
        r = np.linalg.norm(stereographic(s.X, q), axis=1).max()
        w, n = side(s, w) if i < 5 else (w / np.abs(w).max(), 0)
        D.append(dict(name="", info="", X=b64(s.X, "<f4"), N=b64(s.N, "<f4"), T=b64(s.T, "<u4"), pole=q.tolist(),
                      scale=float(1.75 / r), fields=[dict(name="", v=b64(np.round(32767 * w), "<i2"))]))
        items.append((dict(id=i, color=0, cut=i < 5, lines=False, cam=gf.A, fov=25), t,
                      st + (f": positive side in {n} piece{'s' if n > 1 else ''}" if i < 5 else "")))
        print(t, st, n)
    board(still(D), items, 3, "Great spheres cut embedded surfaces in two. Rotations can cut off more.",
          "Shown: the points that a great sphere has on one side, or that a rotation pushes to one side. Pale: extra pieces.",
          "10_cuts_8k.jpg")


def combined():
    R = json.loads((ky.OUT / "two_piece.json").read_text())
    fig = canvas("The combined test does not separate the surfaces with λ₁ < 2",
                 "If λ₁ < 2 and the sides are connected, the zero set of the first eigenfunction must surround the centre. "
                 "The surfaces out of order pass everything.")
    y = np.arange(len(R))[::-1]
    a = fig.add_axes([0.2, 0.13, 0.36, 0.69])
    for k, c, n, d in (("x", BLUE, "great spheres (Ros)", 0.2), ("gauss", AQUA, "rotations, Gauss maps", 0), ("general", ORANGE, "all rotations", -0.2)):
        a.plot([100 * r["share"][k] for r in R], y + d, "o", color=c, ms=20, mec=gf.BG, mew=3, label=n)
    a.set(yticks=y, xlim=(20, 103), ylim=(-0.6, len(R) - 0.4))
    a.set_yticklabels([r["name"] + ("" if r["embedded"] else " *") for r in R])
    a.set_title("tested cuts with connected sides, %", fontsize=34, pad=28)
    style(a, "", "")
    fig.legend(*a.get_legend_handles_labels(), loc="lower left", ncol=3, fontsize=28, bbox_to_anchor=(0.13, 0.015))
    a = fig.add_axes([0.62, 0.13, 0.35, 0.69])
    a.axvline(0, color=INK, lw=3)
    for r, h in zip(R, y):
        c = BLUE if r["embedded"] else ORANGE
        a.plot(r["nodal_x"], h + 0.13, "o", color=c, ms=20, mec=gf.BG, mew=3)
        a.plot(r["nodal_wedge"], h - 0.13, "D", color=c, ms=16, mec=gf.BG, mew=3)
    a.set(yticks=y, xlim=(-0.8, 0.8), ylim=(-0.6, len(R) - 0.4))
    a.set_yticklabels([])
    a.set_title("depth of the centre in the image of the zero set", fontsize=34, pad=28)
    style(a, "", "")
    L = [plt.Line2D([], [], marker=m, ls="", color=c, ms=18, label=t) for m, c, t in
         (("o", DIM, "in S³"), ("D", DIM, "rotations x∧ν"), ("s", BLUE, "embedded"), ("s", ORANGE, "immersed (*)"))]
    fig.legend(handles=L, loc="lower right", ncol=4, fontsize=28, bbox_to_anchor=(0.985, 0.015))
    gf.save(fig, "11_combined_test_8k.png")


previews = gf.previews
STEPS = ["explorer", "hero", "jacobi", "gauss", "immersed", "necks", "sectors", "room", "checks", "cuts", "combined", "animation", "models", "previews"]

if __name__ == "__main__":
    (VIS / "previews").mkdir(parents=True, exist_ok=True)
    for step in sys.argv[1:] or STEPS:
        globals()[step]()
