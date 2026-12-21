"""Error control for the xi_{m,1} sector-gap data using the coordinate sector as a gauge.

Choe-Soret: the coordinate eigenvalue of every Lawson surface is exactly 2. In each run the
sector containing coordinates (chi=[1,1,-1], lowest eigenvalue ~2) therefore measures the
total error (FEM + unconverged Plateau solve) at the same mesh. We report
  raw    = (m+1)(lam_triv - 2)
  gauged = (m+1)(lam_triv - lam_coord)   (first-order error cancellation, heuristic)
and compare with the matched-asymptotics prediction 3 ln 2 + 1.366/(m+1).
"""
import json, math, os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
rows = []
for fn, tag in [("yau_sector_gap.jsonl", "fixed n"), ("yau_sector_gap_refined.jsonl", "n~m")]:
    for line in open(os.path.join(ROOT, "benchmarks", fn)):
        r = json.loads(line)
        m, k = map(int, r["surface"][3:].split(","))
        if k != 1 or m < 4 or len(r["sectors"][0]["chi"]) != 3:
            continue
        sec = {tuple(s["chi"]): s["lam_min"] for s in r["sectors"]}
        lt, lc = sec[(1, 1, 1)], sec[(1, 1, -1)]
        pred = 3 * math.log(2) + 1.366 / (m + 1)
        rows.append(dict(m=m, n=r["n"], run=tag, lam_triv=lt, lam_coord=lc,
                         coord_err=lc - 2, raw=(m + 1) * (lt - 2),
                         gauged=(m + 1) * (lt - lc), pred=pred))
print(f"{'m':>3}{'n':>4} {'run':8}{'coord-2':>9}{'raw':>7}{'gauged':>8}{'pred':>7}")
for o in rows:
    print(f"{o['m']:>3}{o['n']:>4} {o['run']:8}{o['coord_err']:+9.4f}{o['raw']:7.3f}"
          f"{o['gauged']:8.3f}{o['pred']:7.3f}")
json.dump(rows, open(os.path.join(ROOT, "results_lawson", "sector_error_control.json"), "w"),
          indent=1)
plt.figure(figsize=(6, 4.5))
for tag, mk in [("fixed n", "o"), ("n~m", "s")]:
    sel = [o for o in rows if o["run"] == tag]
    plt.scatter([o["m"] + 0.1 * (o["n"] % 7) for o in sel], [o["raw"] for o in sel],
                marker=mk, facecolors="none", edgecolors="C0", label=f"raw, {tag}")
    plt.scatter([o["m"] + 0.1 * (o["n"] % 7) for o in sel], [o["gauged"] for o in sel],
                marker=mk, color="C1", label=f"coord-gauged, {tag}")
ms = list(range(4, 13))
plt.plot(ms, [3 * math.log(2) + 1.366 / (m + 1) for m in ms], "k-",
         label="3 ln2 + 1.366/(m+1)")
plt.xlabel("m (Lawson xi_{m,1})"); plt.ylabel("(m+1)(lambda - 2)")
plt.legend(fontsize=7); plt.title("Sector gap: raw vs coordinate-sector-gauged")
plt.tight_layout()
plt.savefig(os.path.join(ROOT, "visuals_lawson", "sector_error_control.png"), dpi=120)
