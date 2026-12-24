#!/usr/bin/env python3
"""Builds the interactive 3D explorer and the still picture of the 3D models.

  visuals_dip/explorer.html       self-contained page (three.js, MIT licence, is embedded)
  visuals_dip/hypersurfaces.png   four models rendered with it (needs node and playwright)

Usage: python3 numerics/dip_explorer.py [--three three.module.min.js] [--no-stills]
Without --three the file is fetched with `npm pack three@0.170.0`.
"""
import argparse
import base64
import json
import math
import pathlib
import subprocess
import tempfile

import numpy as np

import dip_core as D
import dip_figures as F
import dip_render as R

HERE = pathlib.Path(__file__).resolve().parent
VIS = F.VIS
SLICE = "Rotating one radius of the profile curve gives this surface: the part of the hypersurface " \
        "in a great 3-sphere, in stereographic projection."
EMB, IMM = "Embedded: λ is never below n", "Immersed: here λ does dip"

# id, kind, mult, embedded, view of the sphere, slice (rotated axis, axes u and v, signs), view
ITEMS = [
    ("cs", "A1xA1+R", (1, 1), True, (1, .75, .32), (0, 1, 2, [[1, 1], [-1, 1]]), (1, .55, .9)),
    ("lw3", "A2+R", (1,), True, (1, .45, .35), None, None),
    ("lw4", "B2+R", (1, 1), True, (1, .5, .42), None, None),
    ("lw6", "G2+R", (2, 2), True, (1, .4, .5), None, None),
    ("t3", "A1xA1xA1", (1, 1, 1), True, (1, .62, .52),
     (0, 1, 2, [[1, 1], [-1, 1], [1, -1], [-1, -1]]), (1, .5, .8)),
    ("t3b", "A1xA1xA1", (1, 1, 2), True, (1, .62, .72),
     (0, 1, 2, [[1, 1], [-1, 1], [1, -1], [-1, -1]]), (1, .5, .8)),
    ("a2a1", "A2xA1", (1, 1), True, (1, .3, .55), None, None),
    ("b2a1", "B2xA1", (1, 1, 1), True, (1, .3, .55), None, None),
    ("g2a1", "G2xA1", (1, 1, 1), True, (.6, .35, .75), None, None),
    ("a3", "A3", (1,), True, (1, .45, .35), None, None),
    ("a3b", "A3", (4,), True, (1, .45, .35), None, None),
    ("b3", "B3", (1, 1), True, (1, .6, .42), None, None),
    ("b3b", "B3", (1, 2), True, (1, .6, .42), None, None),
    ("clifford", "A1+R2", (1,), True, (.7, .5, .75), (2, 0, 1, [[1, 1]]), (1, .7, 1)),
    ("otsuki", "A1+R2", (1,), False, (.7, .5, .75), (2, 0, 1, [[1, 1]]), (.25, .5, -1)),
    ("cs_dip", "A1xA1+R", (1, 1), False, (1, .75, .32), (0, 1, 2, [[1, 1], [-1, 1]]),
     (1, .55, .9)),
    ("t3_dip", "A1xA1xA1", (1, 1, 1), False, (1, .62, .52),
     (0, 1, 2, [[1, 1], [-1, 1], [1, -1], [-1, -1]]), (1, .5, .8)),
    ("a3_dip", "A3", (1,), False, (1, .45, .35), None, None),
]
TITLE = {"cs": "Carlotto–Schulz hypertorus S¹×S¹×S¹ in S⁴", "clifford": "Clifford torus in S³",
         "otsuki": "Otsuki torus in S³", "t3": "Four-dimensional torus in S⁵"}


def curve(fams, kind, mult, embedded):
    f = next(q for q in fams if q["kind"] == kind and tuple(q["mult"]) == mult)
    c = [q for q in f["curves"] if q["type"] == "closed" and q["embedded"] == embedded]
    if not embedded:
        c = [q for q in c if q["ratio"] < 0.9 and q["separation"] > 1e-3]
        return f, min(c, key=lambda q: (q["crossings"], q["L"]))
    return f, max(c, key=lambda q: q["separation"])


def items(fams):
    out = []
    for key, kind, mult, emb, view, sl, sview in ITEMS:
        f, c = curve(fams, kind, mult, emb)
        fam = F.family(kind, mult)
        P, U = R.closed_curve(fam, c, 512, 481 if c["L"] > 5 else 241)
        exact = abs(c["ratio"] - 1) < 1e-7
        short = f"{F.SHORT[kind]} ({', '.join(map(str, mult))})"
        if kind == "A1+R2":
            short = "Clifford torus" if emb else "Otsuki torus"
        top = 0.0 if kind == "A1+R2" else float(np.log(D.critical_point(fam) @ fam.roots.T) @ fam.m)
        out.append({
            "id": key, "section": EMB if emb else IMM, "short": short,
            "title": TITLE.get(key, short), "n": fam.n, "ratio": c["ratio"],
            "ratioText": "n exactly" if exact else f"{c['ratio']:.6f} n", "embedded": emb,
            "text": "The hypersurface meets a flat 3-space in the coloured rings, one for each "
                    "image of the profile curve under the mirrors. Brightness is orbit volume.",
            "sliceText": "The whole surface, in stereographic projection from S³ to space."
            if kind == "A1+R2" else SLICE,
            "roots": np.round(fam.roots, 9).tolist(), "m": fam.m.tolist(),
            "walls": np.round(fam.roots[fam.walls], 9).tolist(), "ramp": R.RAMPS[kind],
            "top": top, "tube": 0.016, "view": view, "sview": sview,
            "cutDefault": 1 if emb else 0.5,
            "rim": 1.6 if kind == "A1+R2" else 1.0,
            "slice": dict(zip(("rot", "u", "v", "signs"), sl)) if sl else None,
            "P": np.round(P, 5).tolist(), "U": np.round(U, 3).tolist()})
    return out


def three_js(path):
    if path:
        return pathlib.Path(path).read_bytes()
    with tempfile.TemporaryDirectory() as t:
        subprocess.run(["npm", "pack", "three@0.170.0"], cwd=t, check=True, capture_output=True)
        subprocess.run(["tar", "xzf", "three-0.170.0.tgz"], cwd=t, check=True)
        return (pathlib.Path(t) / "package/build/three.module.min.js").read_bytes()


def stills(html):
    """Render four hypersurface models in headless Chromium and compose the figure."""
    shots = [("clifford", 4.2, 1.0), ("otsuki", 3.9, 0.5), ("cs", 4.2, 1.0), ("t3", 4.2, 1.0)]
    with tempfile.TemporaryDirectory() as t:
        js = pathlib.Path(t) / "shot.js"
        js.write_text("""
const { chromium } = require('playwright');
(async () => {
  const [html, dir, shots] = [process.argv[2], process.argv[3], JSON.parse(process.argv[4])];
  const b = await chromium.launch({ args: ['--use-gl=angle', '--use-angle=swiftshader'] });
  const p = await b.newPage({ viewport: { width: 1000, height: 1000 }, deviceScaleFactor: 2 });
  p.on('pageerror', e => { console.error(String(e)); process.exitCode = 1; });
  await p.goto('file://' + html);
  await p.waitForFunction('window.ready');
  for (const [id, z, cut] of shots) {
    const u = await p.evaluate(([id, z, cut]) => { window.render(id, 'slice', z, cut);
      return document.getElementById('c').toDataURL('image/png'); }, [id, z, cut]);
    require('fs').writeFileSync(`${dir}/${id}.png`, Buffer.from(u.split(',')[1], 'base64'));
  }
  await b.close();
})();
""")
        subprocess.run(["node", str(js), str(html), t, json.dumps(shots)], check=True)
        return [(s[0], F.plt.imread(pathlib.Path(t) / f"{s[0]}.png")) for s in shots]


def compose(pics, data):
    fig = F.plt.figure(figsize=(18, 7.4))
    F.title(fig, "Four of the hypersurfaces, coloured by their lowest symmetric eigenfunction",
            "Blue positive, red negative, white zero. On the embedded ones λ ≥ n. The Otsuki torus "
            "passes through itself, and its lowest eigenvalue drops to 0.18 n.\nThe two on the "
            "right have dimension 3 and 4; the picture shows their intersection with a great "
            "3-sphere.", gap=0.065, y=0.955)
    names = {"clifford": "Clifford torus in S³", "otsuki": "Otsuki torus in S³, cut in half",
             "cs": "Carlotto–Schulz hypertorus in S⁴", "t3": "O(2)×O(2)×O(2) hypertorus in S⁵"}
    for k, (key, im) in enumerate(pics):
        d = next(q for q in data if q["id"] == key)
        ax = fig.add_axes([0.008 + 0.247 * k, 0.14, 0.243, 0.243 * 18 / 7.4])
        ax.imshow(im, interpolation="lanczos")
        ax.axis("off")
        ax.text(0.5, -0.03, names[key], transform=ax.transAxes, ha="center", fontsize=14,
                weight="bold")
        kind = "embedded" if d["embedded"] else "immersed"
        ax.text(0.5, -0.095, f"{kind},  n = {d['n']},  λ = "
                + ("n exactly" if abs(d["ratio"] - 1) < 1e-7 else f"{d['ratio']:.4f} n"),
                transform=ax.transAxes, ha="center", fontsize=12.5,
                color=F.MUTED if d["embedded"] else "#ff8a96")
    fig.savefig(VIS / "hypersurfaces.png", dpi=190)
    F.plt.close(fig)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--three")
    ap.add_argument("--no-stills", action="store_true")
    a = ap.parse_args()
    VIS.mkdir(exist_ok=True)
    data = items(F.load())
    page = (HERE / "dip_explorer.html").read_text()
    page = page.replace("__THREE__", base64.b64encode(three_js(a.three)).decode())
    page = page.replace("__DATA__", json.dumps(data, separators=(",", ":"), ensure_ascii=False))
    out = VIS / "explorer.html"
    out.write_text(page)
    print(f"wrote {out} ({out.stat().st_size / 1e6:.2f} MB, {len(data)} models)")
    if not a.no_stills:
        compose(stills(out), data)
        print("wrote", VIS / "hypersurfaces.png")


if __name__ == "__main__":
    main()
