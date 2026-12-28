"""Where can an embedded minimal surface in S^3 with lambda_1 = 2 - delta live?"""
import json, sys
from math import pi, sqrt, ceil, atan, log10
from pathlib import Path
import numpy as np
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import style4k as st

R15 = sqrt(15)


def bound(g):
    """Best quoted upper bound for lambda_1 * Area at genus g: (value, source)."""
    c = [(8 * pi * ((g + 3) // 2), "YY"),
         (2 * pi / (13 - R15) * (g + (33 - 4 * R15) * ceil(5 * g / 6) + 4 * (41 - 5 * R15)), "KV")]
    if g == 3:
        c.append((16 * (4 - sqrt(7)) * pi, "Ros"))
    return min(c)


def index_floor(g, m1=1):
    return max(6, 5 + m1, ceil(g / 3 + 4))


def curv_floor(g, lam):  # mean |A|^2 >= 2 + 8 pi (g-1) lam / B(g)
    return 2 + 8 * pi * (g - 1) * lam / bound(g)[0]


AMIN = 2 * pi**2
G = list(range(2, 41))
table = [dict(genus=g, source=bound(g)[1], B_over_pi=bound(g)[0] / pi, area_ceiling=bound(g)[0],
              forced_violation_area=bound(g)[0] / 2, mean_A2_floor=curv_floor(g, 1),
              mean_A2_floor_if_yau=curv_floor(g, 2), index_floor=index_floor(g)) for g in G]
assert all(t["area_ceiling"] > AMIN for t in table)
slope = 5 / 6 - 89 / (6 * (52 - 4 * R15))  # limsup B(g)/(8 pi g)

# min genus for a counterexample of area A: B(g) > A
min_genus = {a: next(g for g in range(2, 10**4) if bound(g)[0] > a) for a in (20, 50, 60, 100, 200, 500)}
# Duncan-Sire-Spruck, n = 2 (Remark 1.2 constants)
at3 = atan(1 / (3 * sqrt(2)))**3
a2, b2 = 3 * 2**3.5 / 3200 * at3, 5 * 2**3.5 / 8 * at3
dss = {L2: a2 / (L2**3 + b2) for L2 in (2, 3, 5, 10)}  # key = Lambda^2, value = 1 - delta_max

# --- checks against stored Lawson spectra -------------------------------------------------
root = HERE.parents[1] / "results_lawson"
law, mu2 = [], []
for f in sorted((root / "raw").glob("*.json")):
    d = json.loads(f.read_text())
    g, A = d["genus"], d["area"]
    if g < 1 or "A2_total" not in d:
        continue
    mean = d["A2_total"] / A
    gb = abs(d["A2_total"] - 2 * A - 8 * pi * (g - 1))
    r = dict(m=d["m"], k=d["k"], genus=g, area=A, lam=d["lambda1"], mean_A2=mean, gb_err=gb,
             index=d.get("index"))
    if g >= 2:
        r["yau_area_ratio"] = 2 * A / bound(g)[0]
    law.append(r)
    mu = sorted(x for x in d.get("jacobi_near_zero", []) if x < -1e-2)
    # the stored window holds eigenvalues nearest 0; mu_2 is in it iff it has >= index-1 negatives
    if d.get("index") and len(mu) >= d["index"] - 1:
        mu2.append(dict(m=d["m"], k=d["k"], genus=g, mean_A2=mean, mu2=mu[-(d["index"] - 1)]))
hi = [r for r in law if r["genus"] >= 2]
out = dict(
    table=table, slope_B_over_8pig=slope, mean_A2_floor_limit=2 + 1 / slope,
    mean_A2_floor_limit_if_yau=2 + 2 / slope, min_genus_for_area=min_genus,
    dss_one_minus_delta_max_by_Lambda2=dss,
    lawson=dict(n=len(law), max_gauss_bonnet_err=max(r["gb_err"] for r in law),
                max_2A_over_B=max(r["yau_area_ratio"] for r in hi),
                argmax=max(hi, key=lambda r: r["yau_area_ratio"]),
                min_index_minus_floor=min(r["index"] - index_floor(r["genus"]) for r in hi if r["index"])),
    mu2_check=mu2, mu2_all_hold=all(r["mu2"] <= -r["mean_A2"] + 0.01 for r in mu2),
    exact_checks=dict(clifford="|A|^2=2, mu2=-2=-mean|A|^2 (equality)",
                      equator="|A|^2=0, mu2=0=-mean|A|^2 (equality)"))
(HERE / "results.json").write_text(json.dumps(out, indent=1))
print(json.dumps({k: v for k, v in out.items() if k != "table"}, indent=1))
for t in table[:9]:
    print({k: round(v, 3) if isinstance(v, float) else v for k, v in t.items()})

# --- figure ------------------------------------------------------------------------------
from mpl_toolkits.mplot3d.art3d import Poly3DCollection
from matplotlib.colors import Normalize
from matplotlib.cm import ScalarMappable
fig = st.figure("Where a counterexample to Yau's conjecture could still live",
                "Embedded minimal surfaces in S³ with λ₁ < 2: region left open by the combined "
                "inequalities. No genus g ≥ 2 is excluded.")
C, GM = st.CAT, 30
ax = fig.add_axes([-0.02, 0.10, 0.56, 0.78], projection="3d", computed_zorder=False)
ax.set_facecolor(st.BG)
norm = Normalize(-3, GM + 3)
gs = np.arange(2, GM + 1)
la = np.linspace(log10(AMIN), log10(bound(GM)[0]), 160)
for g in gs[::-1]:
    B = bound(g)[0]
    x = np.linspace(log10(AMIN), log10(B), 90)
    y = np.minimum(2, B / 10**x)
    c = st.AURORA(norm(g))
    ax.add_collection3d(Poly3DCollection(
        [[(g, x[0], 1)] + [(g, u, v) for u, v in zip(x, y)] + [(g, x[-1], 1)]],
        facecolor=(*c[:3], 0.42), edgecolor="none", zorder=5 + (GM - g)))
    ax.plot([g] * 90, x, y, color=c, lw=1.8, zorder=5.5 + (GM - g))
wall = [[(2, la[0], 1), (GM, la[0], 1), (GM, la[0], 2), (2, la[0], 2)]]
ax.add_collection3d(Poly3DCollection(wall, facecolor=(*st.plt.matplotlib.colors.to_rgb(C[2]), .22),
                                     edgecolor=C[2], zorder=1))
floor_ = [(g, log10(bound(g)[0]), 1) for g in gs]
ax.add_collection3d(Poly3DCollection([[(2, la[0], 1)] + floor_ + [(GM, la[0], 1)]],
                                     facecolor=(*st.plt.matplotlib.colors.to_rgb(C[0]), .30),
                                     edgecolor=C[0], zorder=0))
ax.plot(gs, [log10(bound(g)[0]) for g in gs], 1, color=C[0], lw=3, zorder=60)
ax.plot(gs, [log10(bound(g)[0] / 2) for g in gs], 2, color=C[4], lw=3.5, zorder=61)
pts = [r for r in hi if r["genus"] <= GM]
ax.scatter([r["genus"] for r in pts], [log10(r["area"]) for r in pts], [2] * len(pts), s=46,
           color=C[3], edgecolor=st.BG, lw=.6, depthshade=False, zorder=70)
tk = [20, 50, 100, 200, 400]
ax.set_yticks([log10(t) for t in tk], [str(t) for t in tk])
ax.set_xlim(2, GM); ax.set_ylim(la[0], la[-1]); ax.set_zlim(1, 2.02)
ax.set_xticks([2, 10, 20, 30]); ax.set_zticks([1, 1.25, 1.5, 1.75, 2])
ax.set_xlabel("genus g", labelpad=12); ax.set_ylabel("area (log scale)", labelpad=14)
ax.set_zlabel("λ₁", labelpad=8)
for a in (ax.xaxis, ax.yaxis, ax.zaxis):
    a.pane.set_facecolor(st.PANEL); a.pane.set_edgecolor(st.GRID); a._axinfo["grid"]["color"] = st.GRID
ax.view_init(24, -52); ax.set_box_aspect((1.25, 1.1, .8), zoom=.98)
L = st.plt.Line2D
fig.legend(handles=[
    st.plt.matplotlib.patches.Patch(color=st.AURORA(.6), alpha=.6, label="open region, one sheet per genus"),
    L([], [], color=C[2], lw=6, alpha=.6, label="area > 2π² (Marques–Neves)"),
    L([], [], color=C[0], lw=4, label="λ₁ > 1 floor and area ceiling B(g)"),
    L([], [], color=C[4], lw=4, label="B(g)/2: beyond it Yau must fail"),
    L([], [], color=C[3], marker="o", ls="", ms=8, label="computed Lawson surfaces (λ₁ = 2)")],
    loc="lower left", bbox_to_anchor=(.03, .02), ncol=2, fontsize=11.5)


def panel(box, title, xl, yl):
    a = fig.add_axes(box); a.set_title(title, loc="left", pad=8); a.set_xlabel(xl); a.set_ylabel(yl)
    a.grid(True); a.set_axisbelow(True); return a


W, H, X1, X2, Y1, Y2 = .185, .315, .575, .805, .535, .09
a = panel([X1, Y1, W, H], "Area window by genus", "genus g", "area")
hiB = np.array([bound(g)[0] for g in G])
a.fill_between(G, AMIN, hiB / 2, color=C[6], alpha=.35, label="open for any λ₁ in (1, 2)")
a.fill_between(G, hiB / 2, hiB, color=C[4], alpha=.35, label="λ₁ < 2 forced")
a.plot(G, hiB, color=C[0]); a.plot(G, hiB / 2, color=C[4]); a.axhline(AMIN, color=C[2])
q = [r for r in hi if r["genus"] <= 40]
a.scatter([r["genus"] for r in q], [r["area"] for r in q], s=20, color=C[3], zorder=5, label="Lawson")
a.set_yscale("log"); a.set_ylim(17, 1500); a.set_xlim(2, 40)
a.set_yticks([20, 50, 100, 200, 500], ["20", "50", "100", "200", "500"]); a.minorticks_off()
a.legend(loc="upper left", fontsize=9.5)

a = panel([X2, Y1, W, H], "Slices at fixed genus", "area", "λ₁")
for i, g in enumerate((2, 3, 8, 16, 30)):
    B = bound(g)[0]; x = np.linspace(AMIN, B, 300); y = np.minimum(2, B / x)
    a.fill_between(x, 1, y, color=C[i], alpha=.16); a.plot(x, y, color=C[i], label=f"g = {g}")
a.set_xscale("log"); a.set_xlim(18, 450); a.set_ylim(1, 2.45)
a.set_xticks([20, 50, 100, 200, 400], ["20", "50", "100", "200", "400"]); a.minorticks_off()
a.set_yticks([1, 1.25, 1.5, 1.75, 2]); a.legend(ncol=3, loc="upper center", fontsize=9.5)

a = panel([X1, Y2, W, H], "Forced average curvature", "genus g", "mean of |A|²")
lo, up = [curv_floor(g, 1) for g in G], [curv_floor(g, 2) for g in G]
a.fill_between(G, lo, up, color=C[4], alpha=.3, label="λ₁ < 2 forced")
a.plot(G, lo, color=C[0], label="floor, any surface")
a.plot(G, up, color=C[4], label="floor if Yau")
a.scatter([r["genus"] for r in q], [r["mean_A2"] for r in q], s=20, color=C[3], zorder=5, label="Lawson")
a.set_yscale("log"); a.set_ylim(2, 150); a.set_xlim(2, 40)
a.set_yticks([2, 5, 10, 20, 50], ["2", "5", "10", "20", "50"]); a.minorticks_off()
a.legend(loc="upper left", fontsize=9.5, ncol=2, columnspacing=1.2)

a = panel([X2, Y2, W, H], "Morse index", "genus g", "index")
fl = [index_floor(g) for g in G]
a.fill_between(G, 0, fl, color=C[0], alpha=.28); a.plot(G, fl, color=C[0], label="proved floor")
a.plot(G, [2 * g + 3 for g in G], color=C[2], label="2g + 3")
qq = [r for r in q if r["index"]]
a.scatter([r["genus"] for r in qq], [r["index"] for r in qq], s=20, color=C[3], zorder=5, label="Lawson")
a.set_ylim(0, 110); a.set_xlim(2, 40); a.legend(loc="upper left", fontsize=9.5)
st.save(fig, HERE / "figure.png")
