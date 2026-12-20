"""README overview figures: effort by Lean area, and commit timeline with milestones.

Run from anywhere: python3 numerics/make_readme_figures.py
"""
import collections, pathlib, re, subprocess
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = ROOT / "docs" / "figures"
plt.rcParams.update({"font.size": 11, "axes.spines.top": False, "axes.spines.right": False})
INK, ACC, MUTED = "#1f2937", "#2563eb", "#94a3b8"

# ---- effort by area -------------------------------------------------------
lines, thms = collections.Counter(), collections.Counter()
for f in (ROOT / "YauFirstEigenvalue").rglob("*.lean"):
    rel = f.relative_to(ROOT / "YauFirstEigenvalue")
    area = rel.parts[0] if len(rel.parts) > 1 else "Core"
    area = area.removesuffix(".lean")
    txt = f.read_text()
    lines[area] += txt.count("\n")
    thms[area] += len(re.findall(r"^\s*(?:private\s+)?(?:theorem|lemma)\s", txt, re.M))
top = lines.most_common(14)
fig, ax = plt.subplots(figsize=(10, 5.2))
names = [a for a, _ in top][::-1]
ax.barh(names, [lines[a] for a in names], color=ACC)
for i, a in enumerate(names):
    ax.text(lines[a] + 60, i, f"{thms[a]} thms", va="center", color=INK, fontsize=9)
ax.set_xlabel("lines of machine-checked Lean")
ax.set_title(f"Where the work went: {sum(lines.values()):,} Lean lines, "
             f"{sum(thms.values()):,} theorems, 0 sorry", loc="left", color=INK)
fig.tight_layout(); fig.savefig(OUT / "effort_by_area.png", dpi=160); plt.close(fig)

# ---- commit timeline ------------------------------------------------------
log = subprocess.run(["git", "-C", str(ROOT), "log", "--reverse", "--format=%ad", "--date=short"],
                     capture_output=True, text=True).stdout.split()
days = collections.Counter(log)
d = sorted(days); cum, s = [], 0
for x in d:
    s += days[x]; cum.append(s)
fig, ax = plt.subplots(figsize=(10, 4.2))
idx = range(len(d))
ax.bar(idx, [days[x] for x in d], color=MUTED, label="commits per day")
ax2 = ax.twinx(); ax2.plot(idx, cum, color=ACC, lw=2.5, marker="o", label="cumulative")
ax2.spines["top"].set_visible(False)
ax.set_xticks(list(idx), [x[5:] for x in d])
ax.set_ylabel("commits / day"); ax2.set_ylabel("cumulative commits", color=ACC)
ax.set_title(f"{len(log)} commits in {len(d)} active days", loc="left", color=INK)
fig.tight_layout(); fig.savefig(OUT / "commit_timeline.png", dpi=160); plt.close(fig)
print("wrote effort_by_area.png, commit_timeline.png")
