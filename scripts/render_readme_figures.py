"""Render the README figures into docs/readme/.

status_ladder.png  what is known about lambda_1 / n, by class of hypersurface
library_growth.png core Lean lines and commits over time (from git history)
agent_loop.png     AIDE2 outer-loop generations: meta-score, accepted vs rejected
effort_by_area.png core Lean lines and theorems by area

Run from anywhere: python3 scripts/render_readme_figures.py
"""
import collections, datetime, json, pathlib, re, subprocess
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = ROOT / "docs" / "readme"
OUT.mkdir(parents=True, exist_ok=True)
plt.rcParams.update({"font.size": 11, "axes.spines.top": False, "axes.spines.right": False})
INK, MUTED = "#1f2937", "#94a3b8"
PROVED, COND, NUM = "#2563eb", "#f59e0b", "#10b981"


def git(*a):
    return subprocess.run(["git", "-C", str(ROOT), *a], capture_output=True, text=True).stdout


# ---- status ladder --------------------------------------------------------
rows = [  # label, fraction of n, kind, note
    ("Every closed embedded minimal Σⁿ ⊂ Sⁿ⁺¹\n(Choi–Wang; Reilly as a named field)", 0.5, COND,
     "λ₁ ≥ n/2"),
    ("Isoparametric, g ∈ {1,2,3,4,6}\n(Tang–Yan bound as a hypothesis)", 1.0, COND, "λ₁ = n"),
    ("Clifford Sᵏ × Sⁿ⁻ᵏ, every k, n\n(full spectrum minimized)", 1.0, PROVED, "λ₁ = n"),
    ("52 Lawson / KPS meshes in S³\n(discrete Laplacian)", 0.9985, NUM, "λ₁ ≈ n (±0.15%)"),
]
fig, ax = plt.subplots(figsize=(10, 5.0))
for i, (lab, v, c, note) in enumerate(rows[::-1]):
    ax.barh(i, v, color=c, height=0.6)
    ax.text(v + 0.01, i, note, va="center", color=INK, fontsize=10)
ax.set_yticks(range(len(rows)), [r[0] for r in rows[::-1]], fontsize=9.5)
ax.axvline(1.0, color=INK, ls="--", lw=1)
ax.set_xlim(0, 1.32); ax.set_xlabel("known lower bound for λ₁ / n   (dashed: conjectured λ₁ = n; λ₁ ≤ n is proved)")
from matplotlib.patches import Patch
ax.legend(handles=[Patch(color=PROVED, label="kernel-checked, unconditional"),
                   Patch(color=COND, label="kernel-checked, named hypotheses"),
                   Patch(color=NUM, label="numerical evidence")],
          loc="upper center", bbox_to_anchor=(0.45, -0.16), ncol=3, fontsize=9,
          frameon=False)
ax.set_title("Yau's conjecture: what is known, by class of minimal hypersurface", loc="left",
             color=INK)
fig.tight_layout(); fig.savefig(OUT / "status_ladder.png", dpi=160); plt.close(fig)

# ---- library growth ------------------------------------------------------
lines, dates, cur = [], [], 0
for block in git("log", "--reverse", "--no-renames", "--format=@%ad", "--date=short", "--numstat").split("@")[1:]:
    head, *rest = block.strip().split("\n")
    for r in rest:
        p = r.split("\t")
        if len(p) == 3 and p[0] != "-" and p[2].endswith(".lean") and (
                p[2].startswith("YauFirstEigenvalue")):
            cur += int(p[0]) - int(p[1])
    lines.append(cur); dates.append(head)
fig, ax = plt.subplots(figsize=(10, 3.8))
ax.plot(range(len(lines)), lines, color=PROVED, lw=2)
ax.fill_between(range(len(lines)), lines, color=PROVED, alpha=0.12)
ax.set_xlabel(f"commit # ({dates[0]} → {dates[-1]})"); ax.set_ylabel("core Lean lines")
ax.set_title(f"Library growth: {len(lines)} commits; the final drop is the archive of "
             "speculative modules", loc="left", color=INK, fontsize=11)
fig.tight_layout(); fig.savefig(OUT / "library_growth.png", dpi=160); plt.close(fig)

# ---- agent loop ----------------------------------------------------------
tree = json.loads((ROOT / "plans" / "agents" / "outer_tree.json").read_text())
fig, ax = plt.subplots(figsize=(10, 3.8))
labels = []
for i, e in enumerate(tree):
    ms = float(e["meta_score"]); acc = str(e["accepted"]) == "True"
    infra = "UNAVAILABLE" in str(e.get("rejection_reason", ""))
    col = MUTED if infra else (PROVED if acc else "#ef4444")
    ax.bar(i, max(ms, 0), color=col)
    ax.text(i, max(ms, 0) + 8, f"valid {float(e['valid_rate']):.0%}", ha="center", fontsize=8)
    rid = e.get('run_id', 'rayleigh_yau')
    labels.append(f"{rid.rsplit('_', 1)[0][:12]}\n{rid.rsplit('_', 1)[-1][-4:]} g{e['gen_id']}")
ax.set_xticks(range(len(tree)), labels, fontsize=7.5)
ax.set_ylabel("benchmark meta-score")
ax.legend(handles=[Patch(color=PROVED, label="accepted"), Patch(color="#ef4444", label="rejected"),
                   Patch(color=MUTED, label="infra failure (API 503)")], fontsize=9,
          frameon=False)
ax.set_title("AIDE² outer loop: every strategy proposal, as logged", loc="left", color=INK)
fig.tight_layout(); fig.savefig(OUT / "agent_loop.png", dpi=160); plt.close(fig)

# ---- effort by area ------------------------------------------------------
lc, tc = collections.Counter(), collections.Counter()
for f in (ROOT / "YauFirstEigenvalue").rglob("*.lean"):
    rel = f.relative_to(ROOT / "YauFirstEigenvalue")
    area = rel.parts[0].removesuffix(".lean") if len(rel.parts) > 1 else "Core"
    txt = f.read_text(); lc[area] += txt.count("\n")
    tc[area] += len(re.findall(r"^\s*(?:public\s+)?(?:private\s+)?(?:theorem|lemma)\s", txt, re.M))
names = [a for a, _ in lc.most_common()][::-1]
fig, ax = plt.subplots(figsize=(10, 3.8))
ax.barh(names, [lc[a] for a in names], color=PROVED)
for i, a in enumerate(names):
    ax.text(lc[a] + 40, i, f"{tc[a]} thms", va="center", fontsize=9, color=INK)
ax.set_xlabel("core Lean lines")
ax.set_title(f"Core library: {sum(lc.values()):,} lines, {sum(tc.values())} theorems, 0 sorry",
             loc="left", color=INK)
fig.tight_layout(); fig.savefig(OUT / "effort_by_area.png", dpi=160); plt.close(fig)
print("wrote", *sorted(p.name for p in OUT.glob("*.png")))
