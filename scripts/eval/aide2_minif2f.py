"""AIDE² vs. no-LLM heuristic baseline on a 50-problem slice of miniF2F-test.

Single command (from repo root):
    .venv/bin/python scripts/eval/aide2_minif2f.py all

Stages: `prepare` (fetch + port statements to this repo's Lean/Mathlib pin),
`baseline` (heuristic_prover tactic cascade), `aide2` (n=8 inner-loop runs per problem),
`report` (pass@k table + chart). The Lean kernel (src/verifier.check_lean) is the only judge.
"""
import argparse, json, os, random, re, subprocess, sys, tempfile, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "src"))
from verifier import check_lean  # noqa: E402
from heuristic_prover import TACTIC_CASCADE  # noqa: E402
from inner_agent import InnerConfig, run_inner_loop, extract_lean_block  # noqa: E402

MINIF2F_REPO = "https://github.com/yangky11/miniF2F-lean4"
MINIF2F_COMMIT = "5746b7d6c47855ce1294bed87329618ff7f1bc31"
SLICE_SEED, SLICE_N = 0, 50
PROB_DIR = ROOT / "benchmarks" / "minif2f_test50"
OUT = ROOT / "benchmarks" / "aide2_minif2f.jsonl"
BASE_OUT = ROOT / "benchmarks" / "heuristic_minif2f.jsonl"
CACHE = ROOT / ".lake" / "minif2f_src"
HEADER = "import Mathlib\n\nset_option maxHeartbeats 400000\n\nopen BigOperators Real Nat Topology Rat\n\n"
TIMEOUT = 300


def lean_ok(code: str) -> dict:
    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=ROOT, delete=False) as tf:
        tf.write(code)
    try:
        return check_lean(tf.name, timeout=TIMEOUT)
    finally:
        Path(tf.name).unlink(missing_ok=True)


def statement(code: str) -> str:
    """Theorem text up to the final `:= by sorry` (what a proof must keep verbatim)."""
    m = re.search(r"(theorem\s.*?):=\s*by\s+sorry\s*$", code, re.S)
    return m.group(1).strip()


def solves(code: str, stmt: str) -> dict:
    norm = lambda s: " ".join(s.split())
    if norm(stmt) not in norm(code):
        return {"valid": False, "errors": ["target statement altered or missing"]}
    return lean_ok(code)


# ---------------------------------------------------------------- prepare
def prepare(_a):
    if not CACHE.exists():
        subprocess.run(["git", "clone", "-q", MINIF2F_REPO, str(CACHE)], check=True)
    subprocess.run(["git", "-C", str(CACHE), "checkout", "-q", MINIF2F_COMMIT], check=True)
    files = sorted((CACHE / "MiniF2F" / "Test").glob("*.lean"))
    picked = random.Random(SLICE_SEED).sample(files, SLICE_N)
    PROB_DIR.mkdir(parents=True, exist_ok=True)
    code, spans = HEADER, []
    for f in sorted(picked):
        stmt = statement(f.read_text())
        (PROB_DIR / f.name).write_text(HEADER + stmt + " := by\n  sorry\n")
        start = code.count("\n") + 1
        code += stmt + " := by\n  sorry\n\n"
        spans.append((f.stem, start, code.count("\n")))
    r = subprocess.run(["lake", "env", "lean", "--stdin"], input=code, cwd=ROOT,
                       capture_output=True, text=True, timeout=3600)
    bad = {int(m) for m in re.findall(r":(\d+):\d+: error", r.stdout + r.stderr)}
    manifest = [{"name": n, "elaborates": not any(s <= ln <= e for ln in bad)} for n, s, e in spans]
    print(f"{sum(m['elaborates'] for m in manifest)}/{len(manifest)} statements elaborate", flush=True)
    (PROB_DIR / "manifest.json").write_text(json.dumps(
        {"source": MINIF2F_REPO, "commit": MINIF2F_COMMIT, "split": "test",
         "sample_seed": SLICE_SEED, "problems": manifest}, indent=1))


def problems():
    man = json.loads((PROB_DIR / "manifest.json").read_text())
    return [(p["name"], (PROB_DIR / f"{p['name']}.lean").read_text())
            for p in man["problems"] if p["elaborates"]]


# ---------------------------------------------------------------- baseline
def baseline(a):
    """Batched: one Lean file per cascade tactic holding every still-unsolved problem
    (Lean reports errors per declaration, so one Mathlib load scores all of them)."""
    probs, solved, t0 = dict(problems()), {}, time.monotonic()
    for tac in TACTIC_CASCADE:
        body = tac[3:] if tac.startswith("by ") else tac
        todo = [n for n in probs if n not in solved]
        if not todo:
            break
        code, spans = HEADER, []
        for n in todo:
            start = code.count("\n") + 1
            code += statement(probs[n]) + f" := by\n  {body}\n\n"
            spans.append((n, start, code.count("\n")))
        with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=ROOT, delete=False) as tf:
            tf.write(code)
        try:
            r = subprocess.run(["lake", "env", "lean", tf.name], cwd=ROOT, capture_output=True,
                               text=True, timeout=3600)
        finally:
            Path(tf.name).unlink(missing_ok=True)
        bad = {int(m) for m in re.findall(r":(\d+):\d+: error", r.stdout + r.stderr)}
        for n, s, e in spans:
            if not any(s <= ln <= e for ln in bad):
                solved[n] = body
        print(f"{tac}: cumulative {len(solved)}/{len(probs)}", flush=True)
    rows = [{"name": n, "solved": n in solved, "proof": solved.get(n)} for n in probs]
    BASE_OUT.write_text("".join(json.dumps(r) + "\n" for r in rows))
    print(f"heuristic baseline: {len(solved)}/{len(probs)} in {time.monotonic() - t0:.0f}s")


def baseline_unbatched(a):
    def one(item):
        name, code = item
        stmt, t0 = statement(code), time.monotonic()
        for tac in TACTIC_CASCADE:
            body = tac[3:] if tac.startswith("by ") else tac
            cand = HEADER + stmt + f" := by\n  {body}\n"
            if solves(cand, stmt).get("valid"):
                return {"name": name, "solved": True, "proof": body,
                        "wall_sec": round(time.monotonic() - t0, 1)}
        return {"name": name, "solved": False, "wall_sec": round(time.monotonic() - t0, 1)}
    with ThreadPoolExecutor(a.workers) as ex:
        rows = list(ex.map(one, problems()))
    BASE_OUT.write_text("".join(json.dumps(r) + "\n" for r in rows))
    print(f"heuristic baseline: {sum(r['solved'] for r in rows)}/{len(rows)}")


# ---------------------------------------------------------------- AIDE²
def make_llm(model: str, usage: dict, solved_flag: dict):
    from google import genai
    from google.genai import types
    client = genai.Client(api_key=os.environ["GEMINI_API_KEY"])

    def call(prompt: str, **_kw) -> str:
        if solved_flag.get("code"):          # stop spending tokens once the kernel accepted a proof
            return solved_flag["code"]
        for _ in range(6):
            try:
                res = client.models.generate_content(
                    model=model, contents=prompt,
                    config=types.GenerateContentConfig(
                        thinking_config=types.ThinkingConfig(thinking_level="high")))
                break
            except Exception as exc:  # transient quota/availability errors: back off
                if any(c in str(exc) for c in ("503", "429", "UNAVAILABLE", "RESOURCE_EXHAUSTED")):
                    time.sleep(20); continue
                raise
        else:
            raise RuntimeError("LLM unavailable after retries")
        um = res.usage_metadata
        usage["calls"] += 1
        usage["prompt_tokens"] += um.prompt_token_count or 0
        usage["output_tokens"] += (um.candidates_token_count or 0) + (um.thoughts_token_count or 0)
        return extract_lean_block(res.text or "")
    return call


def aide2(a):
    done = set()
    if OUT.exists():
        done = {(r["name"], r["attempt"]) for r in map(json.loads, OUT.read_text().splitlines())}
    jobs = [(n, c, k) for n, c in problems() for k in range(a.n) if (n, k) not in done]

    def one(job):
        name, code, k = job
        stmt, usage, flag = statement(code), {"calls": 0, "prompt_tokens": 0, "output_tokens": 0}, {}
        t0 = time.monotonic()

        def check_fn(path, _baseline=None):
            c = Path(path).read_text()
            r = solves(c, stmt)
            if r.get("valid"):
                flag["code"] = c
            r.setdefault("score", 10.0 if r.get("valid") else -1.0)
            r.setdefault("theorems", 1)
            return r

        goal = (f"Prove the competition problem `{name}` in Lean 4 + Mathlib. Replace `sorry` with a "
                "complete proof. Do NOT change the theorem statement; helper lemmas are allowed.")
        cfg = InnerConfig(steps=a.steps, model=a.model, seed=1000 * k + 7)
        with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as wd:
            try:
                run_inner_loop(code, name, goal, check_fn, make_llm(a.model, usage, flag), cfg, wd)
                err = None
            except Exception as exc:
                err = str(exc)[:200]
        row = {"name": name, "attempt": k, "solved": bool(flag.get("code")), "model": a.model,
               "inner_steps": a.steps, **usage, "wall_sec": round(time.monotonic() - t0, 1),
               "error": err, "proof": flag.get("code")}
        with OUT.open("a") as f:
            f.write(json.dumps(row) + "\n")
        print(f"{name}#{k}: {'SOLVED' if row['solved'] else 'fail'} calls={usage['calls']}", flush=True)
    with ThreadPoolExecutor(a.workers) as ex:
        list(ex.map(one, jobs))


# ---------------------------------------------------------------- report
def report(a):
    names = [n for n, _ in problems()]
    base = {r["name"]: r for r in map(json.loads, BASE_OUT.read_text().splitlines())}
    rows = [r for r in map(json.loads, OUT.read_text().splitlines()) if r["error"] is None]
    by = {n: [r for r in rows if r["name"] == n][: a.n] for n in names}
    complete = [n for n in names if len(by[n]) == a.n]
    p1 = sum(sum(r["solved"] for r in by[n]) / a.n for n in complete) / max(1, len(complete))
    p8 = sum(any(r["solved"] for r in by[n]) for n in complete) / max(1, len(complete))
    hb = sum(base[n]["solved"] for n in complete) / max(1, len(complete))
    used = [r for n in complete for r in by[n]]
    summ = {
        "problems": len(complete), "attempts_per_problem": a.n, "model": used[0]["model"] if used else None,
        "inner_steps_budget": used[0]["inner_steps"] if used else None,
        "aide2_pass@1": round(p1, 4), f"aide2_pass@{a.n}": round(p8, 4), "heuristic_pass": round(hb, 4),
        "llm_calls": sum(r["calls"] for r in used),
        "prompt_tokens": sum(r["prompt_tokens"] for r in used),
        "output_tokens_incl_thinking": sum(r["output_tokens"] for r in used),
        "aide2_wall_hours_summed": round(sum(r["wall_sec"] for r in used) / 3600, 2),
        "excluded_attempts_api_error": sum(1 for r in map(json.loads, OUT.read_text().splitlines()) if r["error"]),
    }
    (ROOT / "benchmarks" / "aide2_minif2f_summary.json").write_text(json.dumps(summ, indent=1))
    print(json.dumps(summ, indent=1))

    import matplotlib; matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    fig, ax = plt.subplots(figsize=(6, 3.6))
    labels = ["heuristic\n(no LLM)", "AIDE²\npass@1", f"AIDE²\npass@{a.n}"]
    vals = [hb * 100, p1 * 100, p8 * 100]
    bars = ax.bar(labels, vals, color=["#9aa0a6", "#4c78a8", "#1f4e79"], width=0.6)
    for b, v in zip(bars, vals):
        ax.text(b.get_x() + b.get_width() / 2, v + 1, f"{v:.1f}%", ha="center", fontsize=10)
    ax.set_ylabel("problems solved (%)")
    ax.set_ylim(0, max(100, max(vals) + 10) if max(vals) > 60 else max(vals) + 15)
    ax.set_title(f"miniF2F-test slice (n={len(complete)}), Lean v4.36.0 / Mathlib pin", fontsize=10)
    ax.spines[["top", "right"]].set_visible(False)
    fig.tight_layout()
    fig.savefig(ROOT / "docs" / "figures" / "aide2_minif2f.png", dpi=150)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("stage", choices=["prepare", "baseline", "aide2", "report", "all"])
    ap.add_argument("--n", type=int, default=8, help="attempts per problem (pass@n)")
    ap.add_argument("--steps", type=int, default=4, help="inner-loop LLM steps per attempt")
    ap.add_argument("--model", default="gemini-4-hydrogen")
    ap.add_argument("--workers", type=int, default=6)
    a = ap.parse_args()
    stages = ["prepare", "baseline", "aide2", "report"] if a.stage == "all" else [a.stage]
    for s in stages:
        globals()[s](a)
