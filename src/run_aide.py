import argparse
import ast
import importlib.util
import json
import os
import re
import subprocess
import sys
import tempfile
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Callable

SRC_DIR = Path(__file__).resolve().parent
if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

from verifier import check_lean  # noqa: E402
from inner_agent import extract_lean_block  # noqa: E402

ROOT_DIR = SRC_DIR.parent
INNER_PATH = SRC_DIR / "inner_agent.py"
YAU_PATH = ROOT_DIR / "YauFirstEigenvalue.lean"
BENCHMARK_PATH = ROOT_DIR / "benchmarks" / "yau_subgoals.json"
AGENTS_DIR = ROOT_DIR / "plans" / "agents"
VERIFIED_DIR = ROOT_DIR / "plans" / "verified"


@dataclass
class AgentNode:
    gen_id: int
    parent_id: int | None
    harness_code: str
    meta_score: float
    total_score_gain: float
    valid_rate: float
    debug_recovery_rate: float
    avg_prompt_chars: float
    accepted: bool
    diagnosis: str
    rejection_reason: str = ""
    task_summaries: list[dict] = field(default_factory=list)


def extract_python_block(text: str) -> str:
    """Extract Python module code from fenced markdown responses, tolerating internal backticks."""
    cleaned = text.strip()
    for fence in ("```python", "```"):
        if fence in cleaned:
            after = cleaned.split(fence, 1)[1].lstrip("\r\n")
            if "\n```" in after:
                return after.rsplit("\n```", 1)[0].strip()
            if "```" in after:
                return after.rsplit("```", 1)[0].strip()
            return after.strip()
    return cleaned


def extract_diagnosis(text: str) -> str:
    """Extract the outer meta-agent's diagnosis line if present."""
    match = re.search(r"DIAGNOSIS:\s*(.+)", text)
    if match:
        return match.group(1).strip()[:240]
    return "Meta-harness structural optimization"


def ensure_gemini_api_key() -> str:
    """Resolve GEMINI_API_KEY from env or macOS launchctl and normalize whitespace."""
    key = os.environ.get("GEMINI_API_KEY", "").strip()
    if not key:
        try:
            key = subprocess.check_output(
                ["launchctl", "getenv", "GEMINI_API_KEY"], text=True
            ).strip()
        except Exception:
            key = ""
    if not key:
        raise RuntimeError("GEMINI_API_KEY is not set in environment or launchctl")
    os.environ["GEMINI_API_KEY"] = key
    return key


def default_outer_llm(
    prompt: str,
    model: str = "gemini-4-hydrogen",
    thinking_level: str = "high",
) -> str:
    """Call Gemini for outer-loop harness self-improvement with transient-503 fallback."""
    from google import genai
    from google.genai import types

    api_key = ensure_gemini_api_key()
    client = genai.Client(api_key=api_key)
    candidates = [model] + [m for m in ("gemini-3.7-flash", "gemini-3.6-flash", "gemini-3.5-flash") if m != model]
    last_err: Exception | None = None
    for cand_model in candidates:
        try:
            res = client.models.generate_content(
                model=cand_model,
                contents=prompt,
                config=types.GenerateContentConfig(
                    thinking_config=types.ThinkingConfig(thinking_level=thinking_level)
                ),
            )
            return res.text or ""
        except Exception as exc:
            msg = str(exc)
            last_err = exc
            if "400" in msg and "thinking" in msg.lower():
                res = client.models.generate_content(model=cand_model, contents=prompt)
                return res.text or ""
            if any(code in msg for code in ("503", "429", "UNAVAILABLE", "RESOURCE_EXHAUSTED")):
                continue
            raise
    raise RuntimeError(f"All Gemini models unavailable: {last_err}")


BANNED_HARNESS_MODULES = {
    "subprocess", "importlib", "ctypes", "socket", "shutil", "multiprocessing",
    "pty", "signal", "builtins", "verifier", "run_aide", "sys",
}
BANNED_HARNESS_NAMES = {"eval", "exec", "compile", "__import__", "globals", "breakpoint"}
BANNED_HARNESS_ATTRS = {"system", "popen", "spawnv", "execv", "execvp", "fork", "kill", "__globals__", "__builtins__"}


def validate_candidate_harness(code: str) -> tuple[bool, str]:
    """Static safety & interface gate preventing outer-loop reward hacking."""
    try:
        tree = ast.parse(code)
    except SyntaxError as exc:
        return False, f"SyntaxError: {exc}"

    top_defs = {
        node.name
        for node in tree.body
        if isinstance(node, (ast.FunctionDef, ast.ClassDef))
    }
    required = {"InnerConfig", "run_inner_loop"}
    missing = required - top_defs
    if missing:
        return False, f"Missing required definitions: {sorted(missing)}"

    has_strategies = any(
        isinstance(node, ast.Assign)
        and any(isinstance(t, ast.Name) and t.id == "STRATEGIES" for t in node.targets)
        or isinstance(node, ast.AnnAssign)
        and isinstance(node.target, ast.Name)
        and node.target.id == "STRATEGIES"
        for node in tree.body
    )
    if not has_strategies:
        return False, "Missing STRATEGIES definition"

    # Anti-reward-hacking static guard: inner loop must invoke check_fn and cannot shell out to fake Lean.
    if "check_fn(" not in code:
        return False, "Harness does not invoke check_fn"

    # AST walk (not substring matching) so `__import__("subprocess")`, `from os import system`,
    # `getattr(os, "popen")` and similar spellings are caught too.
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            mods = [a.name.split(".")[0] for a in node.names]
        elif isinstance(node, ast.ImportFrom):
            mods = [(node.module or "").split(".")[0]]
            for alias in node.names:
                if alias.name in BANNED_HARNESS_NAMES | BANNED_HARNESS_ATTRS:
                    return False, f"Disallowed harness import: {alias.name}"
        else:
            mods = []
        for mod in mods:
            if mod in BANNED_HARNESS_MODULES:
                return False, f"Disallowed harness import: {mod}"
        if isinstance(node, ast.Name) and node.id in BANNED_HARNESS_NAMES:
            return False, f"Disallowed harness call: {node.id}"
        if isinstance(node, ast.Attribute) and node.attr in BANNED_HARNESS_ATTRS:
            return False, f"Disallowed harness attribute: {node.attr}"
        if isinstance(node, ast.Constant) and isinstance(node.value, str):
            if node.value in BANNED_HARNESS_MODULES | BANNED_HARNESS_NAMES | BANNED_HARNESS_ATTRS:
                return False, f"Disallowed harness string: {node.value!r}"

    return True, "ok"


def load_harness_module(harness_code: str, gen_id: int):
    """Load a candidate inner_agent module from an isolated file."""
    cand_dir = AGENTS_DIR / "candidates"
    cand_dir.mkdir(parents=True, exist_ok=True)
    mod_path = cand_dir / f"candidate_gen_{gen_id}.py"
    mod_path.write_text(harness_code)

    spec = importlib.util.spec_from_file_location(f"inner_agent_gen_{gen_id}", mod_path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Failed to load module spec from {mod_path}")
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


ACCEPT_MARGIN = 0.5


def compute_meta_score(
    total_score_gain: float,
    valid_rate: float,
    debug_recovery_rate: float,
    avg_prompt_chars: float,
) -> float:
    """AIDE² composite meta-objective balancing proof gain, validity, recovery, and prompt compactness."""
    score = (
        10.0 * total_score_gain
        + 5.0 * valid_rate
        + 2.0 * debug_recovery_rate
        - 0.001 * avg_prompt_chars
    )
    return round(score, 4)


def load_tasks(
    include_yau: bool = True,
    max_benchmarks: int | None = None,
    benchmark_path: Path | None = None,
) -> list[dict]:
    """Load evaluation tasks: held-out Yau subgoal benchmarks + primary YauFirstEigenvalue.lean.

    `benchmark_path` selects another benchmark JSON file (e.g. `benchmarks/isoparametric.json`).
    """
    tasks: list[dict] = []
    bench_path = benchmark_path or BENCHMARK_PATH
    if bench_path.exists():
        bench = json.loads(bench_path.read_text())
        if max_benchmarks is not None:
            bench = bench[:max_benchmarks]
        tasks.extend(bench)

    if include_yau and YAU_PATH.exists():
        tasks.append(
            {
                "name": "yau_first_eigenvalue",
                "goal": (
                    "Advance Yau's First Eigenvalue Conjecture (lambda_1 >= n for closed minimal "
                    "hypersurfaces in S^{n+1}) by proving new lemmas on Rayleigh quotients, "
                    "Bochner identities, or gradient/Hessian eigenvalue inequalities."
                ),
                "initial_code": YAU_PATH.read_text(),
                "is_primary": True,
            }
        )
    return tasks


def _verify_code(code: str, baseline: str, check_fn: Callable[[str, str | None], dict]) -> dict:
    """Run `check_fn` on `code` from a fresh temp file the harness never touched."""
    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=ROOT_DIR, delete=False) as tf:
        tf.write(code)
        tmp_lean = Path(tf.name)
    try:
        return check_fn(str(tmp_lean), baseline)
    finally:
        tmp_lean.unlink(missing_ok=True)


def reverify_task_result(
    res: dict,
    task: dict,
    check_fn: Callable[[str, str | None], dict],
) -> dict:
    """Recompute a task's score gain from the verifier, ignoring what the harness reported.

    The candidate harness is LLM-written code, so its self-reported `score_gain`/`best_score`
    are untrusted. Only a gain the verifier reproduces on `best_code` counts.
    """
    seed = task["initial_code"]
    reported_gain = float(res.get("score_gain", 0.0))
    base = _verify_code(seed, seed, check_fn)
    code = res.get("best_code")
    verified = _verify_code(code, seed, check_fn) if isinstance(code, str) and code.strip() else None
    if verified is not None and verified.get("valid"):
        gain = max(0.0, float(verified["score"]) - float(base["score"]))
        best_score = float(verified["score"])
    else:
        gain, best_score = 0.0, float(base["score"])
    out = dict(res)
    out["task_name"] = task["name"]
    out["reported_score_gain"] = reported_gain
    out["score_gain"] = round(gain, 3)
    out["best_score"] = best_score
    if abs(reported_gain - gain) > 1e-6:
        out["gain_mismatch"] = True
        print(f"  [REVERIFY] {task['name']}: harness reported gain {reported_gain}, verifier found {gain}")
    for key in ("valid_rate", "debug_recovery_rate"):
        out[key] = min(1.0, max(0.0, float(res.get(key, 0.0))))
    out["avg_prompt_chars"] = max(0.0, float(res.get("avg_prompt_chars", 0.0)))
    return out


def evaluate_harness(
    harness_code: str,
    gen_id: int,
    tasks: list[dict],
    inner_steps: int,
    model: str,
    check_fn: Callable[[str, str | None], dict],
    inner_llm_fn: Callable[..., str] | None = None,
) -> dict:
    """Benchmark a candidate inner harness across tasks in isolated temp workspaces."""
    module = load_harness_module(harness_code, gen_id)
    cfg = module.InnerConfig(steps=inner_steps, model=model, seed=42 + gen_id)

    task_results: list[dict] = []
    best_primary_code: str | None = None
    best_primary_score = -1e9

    with tempfile.TemporaryDirectory(prefix=f"aide2_gen_{gen_id}_") as tmp_dir:
        for task in tasks:
            res = module.run_inner_loop(
                initial_code=task["initial_code"],
                task_name=task["name"],
                goal_description=task["goal"],
                check_fn=check_fn,
                llm_fn=inner_llm_fn,
                config=cfg,
                work_dir=Path(tmp_dir) / task["name"],
            )
            res = reverify_task_result(res, task, check_fn)
            task_results.append(res)
            if task.get("is_primary") and res["score_gain"] > 0:
                if res["best_score"] > best_primary_score:
                    best_primary_score = res["best_score"]
                    best_primary_code = res["best_code"]

    n = max(1, len(task_results))
    total_gain = round(sum(r["score_gain"] for r in task_results), 3)
    avg_valid = round(sum(r["valid_rate"] for r in task_results) / n, 3)
    avg_debug_rec = round(sum(r["debug_recovery_rate"] for r in task_results) / n, 3)
    avg_prompt = round(sum(r["avg_prompt_chars"] for r in task_results) / n, 1)
    meta_score = compute_meta_score(total_gain, avg_valid, avg_debug_rec, avg_prompt)

    return {
        "meta_score": meta_score,
        "total_score_gain": total_gain,
        "valid_rate": avg_valid,
        "debug_recovery_rate": avg_debug_rec,
        "avg_prompt_chars": avg_prompt,
        "task_results": task_results,
        "best_primary_code": best_primary_code,
    }


def build_outer_prompt(incumbent: AgentNode, outer_tree: list[AgentNode]) -> str:
    """Build meta-optimization prompt for rewriting inner_agent.py."""
    recent_tree = [
        f"gen={n.gen_id} parent={n.parent_id} accepted={n.accepted} "
        f"meta={n.meta_score} gain={n.total_score_gain} valid={n.valid_rate} "
        f"prompt={n.avg_prompt_chars} note={n.rejection_reason or n.diagnosis}"
        for n in outer_tree[-6:]
    ]
    task_telemetry = [
        {
            "task": r["task_name"],
            "score_gain": r["score_gain"],
            "valid_rate": r["valid_rate"],
            "debug_recovery_rate": r["debug_recovery_rate"],
            "avg_prompt_chars": r["avg_prompt_chars"],
            "arm_stats": r["arm_stats"],
            "trace_summary": r["trace_summary"][:500],
        }
        for r in incumbent.task_summaries
    ]

    return f"""You are the outer meta-optimizer of AIDE² (arXiv:2609.26457: Recursive Self-Improvement of AI Research Agents).
Your task is to improve the Python source code of the inner Lean 4 theorem-proving agent (`inner_agent.py`) so it achieves higher verified Lean score gains, higher proof validity, better debug recovery, and more compact prompts under a fixed inner-step budget.

Invariants you MUST preserve:
1. Keep the public symbols `STRATEGIES`, `InnerConfig`, and `run_inner_loop(initial_code, task_name, goal_description, check_fn, llm_fn=None, config=None, work_dir='.')`.
2. Keep `check_fn(...)` as the sole authority for Lean validity and scoring. Never import `subprocess`, `os.system`, `eval`, or `exec`.
3. Focus improvements on: UCB1/softmax exploration balance, draft/debug/improve tree selection, periodic forking criteria, context compression, and clearer Lean 4 tactic prompting.

Current incumbent generation: {incumbent.gen_id}
Incumbent meta_score: {incumbent.meta_score}
Incumbent telemetry:
{json.dumps(task_telemetry, indent=2)}

Outer agent lineage history:
{chr(10).join(recent_tree)}

First output one line starting with `DIAGNOSIS:` explaining the specific bottleneck you are fixing.
Then return the COMPLETE updated `inner_agent.py` inside a ```python ... ``` code block.

Current `inner_agent.py`:
```python
{incumbent.harness_code}
```"""


def maybe_promote_primary_proof(
    candidate_code: str | None,
    gen_id: int,
    check_fn: Callable[[str, str | None], dict],
) -> tuple[bool, float]:
    """Independently re-verify and persist any improved proof to YauFirstEigenvalue.lean."""
    if not candidate_code or not YAU_PATH.exists():
        return False, 0.0

    baseline_code = YAU_PATH.read_text()
    baseline_res = check_fn(str(YAU_PATH), baseline_code)
    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=ROOT_DIR, delete=False) as tf:
        tf.write(candidate_code)
        tmp_lean = Path(tf.name)

    try:
        cand_res = check_fn(str(tmp_lean), baseline_code)
    finally:
        tmp_lean.unlink(missing_ok=True)

    if cand_res["valid"] and cand_res["score"] > baseline_res["score"]:
        YAU_PATH.write_text(candidate_code)
        VERIFIED_DIR.mkdir(parents=True, exist_ok=True)
        out_path = VERIFIED_DIR / f"aide2_gen_{gen_id}.lean"
        out_path.write_text(candidate_code)
        print(
            f"  [VERIFIED PROOF] Promoted to YauFirstEigenvalue.lean "
            f"(score {baseline_res['score']} -> {cand_res['score']}, saved {out_path.name})"
        )
        return True, float(cand_res["score"])
    return False, float(baseline_res["score"])


def load_prior_outer_tree() -> list[dict]:
    """Read earlier runs' lineage from `outer_tree.json` so a new run appends to it."""
    path = AGENTS_DIR / "outer_tree.json"
    if not path.exists():
        return []
    try:
        data = json.loads(path.read_text())
    except json.JSONDecodeError:
        return []
    return data if isinstance(data, list) else []


def save_outer_tree(
    outer_tree: list[AgentNode],
    prior: list[dict] | None = None,
    run_id: str | None = None,
) -> None:
    """Persist outer-loop lineage summary without bloating disk with duplicate full task traces.

    Entries from earlier runs (`prior`) are kept; this run's entries are tagged with `run_id`.
    """
    AGENTS_DIR.mkdir(parents=True, exist_ok=True)
    serializable = list(prior or [])
    for node in outer_tree:
        entry = asdict(node)
        entry.pop("harness_code", None)
        if run_id is not None:
            entry["run_id"] = run_id
        serializable.append(entry)
    (AGENTS_DIR / "outer_tree.json").write_text(json.dumps(serializable, indent=2))


def persist_benchmark_snapshots(
    task_results: list[dict],
    gen_id: int,
    check_fn: Callable[[str, str | None], dict],
    tasks: list[dict],
    prefix: str = "bench",
) -> list[str]:
    """Re-verify each benchmark task's improved proof and save it to `plans/verified/`.

    A snapshot is written only if `check_fn` independently accepts the code (valid, no
    sorry/admit/axiom) and it keeps every theorem of the task's seed file.
    """
    saved: list[str] = []
    seeds = {t["name"]: t["initial_code"] for t in tasks}
    VERIFIED_DIR.mkdir(parents=True, exist_ok=True)
    for res in task_results:
        name = res.get("task_name", "")
        code = res.get("best_code")
        if not code or res.get("score_gain", 0) <= 0 or name not in seeds:
            continue
        with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=ROOT_DIR, delete=False) as tf:
            tf.write(code)
            tmp_lean = Path(tf.name)
        try:
            verdict = check_fn(str(tmp_lean), seeds[name])
        finally:
            tmp_lean.unlink(missing_ok=True)
        if verdict.get("valid"):
            out = VERIFIED_DIR / f"{prefix}_{name}_gen_{gen_id}.lean"
            out.write_text(code)
            saved.append(out.name)
            print(f"  [VERIFIED SNAPSHOT] {name} -> {out.name} (score {verdict.get('score')})")
    return saved


def _gen_file(gen: int, run_id: str | None) -> str:
    """Harness snapshot filename; tagged runs do not overwrite earlier runs' `gen_k.py`."""
    return f"{run_id}_gen_{gen}.py" if run_id else f"gen_{gen}.py"


def run_aide2(
    outer_steps: int = 3,
    inner_steps: int = 6,
    inner_model: str = "gemini-4-hydrogen",
    outer_model: str = "gemini-4-hydrogen",
    include_yau: bool = True,
    max_benchmarks: int | None = None,
    check_fn: Callable[[str, str | None], dict] = check_lean,
    inner_llm_fn: Callable[..., str] | None = None,
    outer_llm_fn: Callable[..., str] | None = None,
    benchmark_path: Path | None = None,
    run_id: str | None = None,
    snapshot_prefix: str = "bench",
) -> list[AgentNode]:
    """Run the full two-loop AIDE² recursive self-improvement pipeline."""
    AGENTS_DIR.mkdir(parents=True, exist_ok=True)
    VERIFIED_DIR.mkdir(parents=True, exist_ok=True)
    prior_tree = load_prior_outer_tree() if run_id is not None else None

    def _save(tree: list[AgentNode]) -> None:
        save_outer_tree(tree, prior=prior_tree, run_id=run_id)

    tasks = load_tasks(include_yau=include_yau, max_benchmarks=max_benchmarks,
                       benchmark_path=benchmark_path)
    base_harness = INNER_PATH.read_text()
    call_outer = outer_llm_fn or default_outer_llm

    print(f"=== AIDE² Gen 0 Baseline Evaluation ({len(tasks)} tasks, {inner_steps} inner steps/task) ===")
    gen0_eval = evaluate_harness(
        harness_code=base_harness,
        gen_id=0,
        tasks=tasks,
        inner_steps=inner_steps,
        model=inner_model,
        check_fn=check_fn,
        inner_llm_fn=inner_llm_fn,
    )
    maybe_promote_primary_proof(gen0_eval["best_primary_code"], gen_id=0, check_fn=check_fn)
    persist_benchmark_snapshots(gen0_eval["task_results"], 0, check_fn, tasks, snapshot_prefix)

    incumbent = AgentNode(
        gen_id=0,
        parent_id=None,
        harness_code=base_harness,
        meta_score=gen0_eval["meta_score"],
        total_score_gain=gen0_eval["total_score_gain"],
        valid_rate=gen0_eval["valid_rate"],
        debug_recovery_rate=gen0_eval["debug_recovery_rate"],
        avg_prompt_chars=gen0_eval["avg_prompt_chars"],
        accepted=True,
        diagnosis="Initial AIDE85 baseline harness",
        task_summaries=gen0_eval["task_results"],
    )
    (AGENTS_DIR / _gen_file(0, run_id)).write_text(base_harness)
    outer_tree: list[AgentNode] = [incumbent]
    print(
        f"Gen 0 | meta_score={incumbent.meta_score} | gain={incumbent.total_score_gain} "
        f"| valid_rate={incumbent.valid_rate} | avg_prompt={incumbent.avg_prompt_chars}"
    )

    for gen in range(1, outer_steps + 1):
        print(f"\n=== Outer Loop Iteration {gen}/{outer_steps} (incumbent=Gen {incumbent.gen_id}) ===")
        # Reload tasks if primary YauFirstEigenvalue.lean improved on an earlier generation.
        tasks = load_tasks(include_yau=include_yau, max_benchmarks=max_benchmarks,
                           benchmark_path=benchmark_path)
        outer_prompt = build_outer_prompt(incumbent, outer_tree)
        raw_reply = call_outer(outer_prompt, model=outer_model, thinking_level="high")
        diagnosis = extract_diagnosis(raw_reply)
        cand_code = extract_python_block(raw_reply)

        ok, reason = validate_candidate_harness(cand_code)
        if not ok:
            print(f"Gen {gen} REJECTED (static gate): {reason}")
            outer_tree.append(
                AgentNode(
                    gen_id=gen,
                    parent_id=incumbent.gen_id,
                    harness_code=cand_code,
                    meta_score=-999.0,
                    total_score_gain=0.0,
                    valid_rate=0.0,
                    debug_recovery_rate=0.0,
                    avg_prompt_chars=0.0,
                    accepted=False,
                    diagnosis=diagnosis,
                    rejection_reason=reason,
                )
            )
            _save(outer_tree)
            continue

        try:
            cand_eval = evaluate_harness(
                harness_code=cand_code,
                gen_id=gen,
                tasks=tasks,
                inner_steps=inner_steps,
                model=inner_model,
                check_fn=check_fn,
                inner_llm_fn=inner_llm_fn,
            )
        except Exception as exc:
            print(f"Gen {gen} REJECTED (runtime error): {exc}")
            outer_tree.append(
                AgentNode(
                    gen_id=gen,
                    parent_id=incumbent.gen_id,
                    harness_code=cand_code,
                    meta_score=-999.0,
                    total_score_gain=0.0,
                    valid_rate=0.0,
                    debug_recovery_rate=0.0,
                    avg_prompt_chars=0.0,
                    accepted=False,
                    diagnosis=diagnosis,
                    rejection_reason=f"RuntimeError: {exc}",
                )
            )
            _save(outer_tree)
            continue

        # Any valid proof discovered even in an unaccepted harness can still be safely verified & promoted.
        maybe_promote_primary_proof(cand_eval["best_primary_code"], gen_id=gen, check_fn=check_fn)
        persist_benchmark_snapshots(cand_eval["task_results"], gen, check_fn, tasks, snapshot_prefix)

        # A candidate must beat the incumbent by a real margin and must not lose verified
        # proof gain; tiny meta_score wins from prompt-length or rate noise are not accepted.
        margin = cand_eval["meta_score"] - incumbent.meta_score
        accepted = (
            margin >= ACCEPT_MARGIN
            and cand_eval["total_score_gain"] >= incumbent.total_score_gain
        )
        rejection_reason = "" if accepted else (
            f"meta_score {cand_eval['meta_score']} vs incumbent {incumbent.meta_score} "
            f"(need +{ACCEPT_MARGIN}); gain {cand_eval['total_score_gain']} vs {incumbent.total_score_gain}"
        )
        node = AgentNode(
            gen_id=gen,
            parent_id=incumbent.gen_id,
            harness_code=cand_code,
            meta_score=cand_eval["meta_score"],
            total_score_gain=cand_eval["total_score_gain"],
            valid_rate=cand_eval["valid_rate"],
            debug_recovery_rate=cand_eval["debug_recovery_rate"],
            avg_prompt_chars=cand_eval["avg_prompt_chars"],
            accepted=accepted,
            diagnosis=diagnosis,
            rejection_reason=rejection_reason,
            task_summaries=cand_eval["task_results"],
        )
        outer_tree.append(node)

        if accepted:
            incumbent = node
            INNER_PATH.write_text(cand_code)
            (AGENTS_DIR / _gen_file(gen, run_id)).write_text(cand_code)
            print(
                f"Gen {gen} ACCEPTED! meta_score={node.meta_score} | gain={node.total_score_gain} "
                f"| valid_rate={node.valid_rate} | diagnosis={diagnosis}"
            )
        else:
            print(
                f"Gen {gen} REJECTED ({rejection_reason}) | valid_rate={node.valid_rate} "
                f"| diagnosis={diagnosis}"
            )
        _save(outer_tree)

    print(
        f"\n=== AIDE² Complete | Final incumbent: Gen {incumbent.gen_id} "
        f"(meta_score={incumbent.meta_score}) ==="
    )
    return outer_tree


def _dry_run_llms():
    """Deterministic local LLMs for offline two-loop pipeline verification."""
    def mock_inner_llm(prompt: str, **_kwargs) -> str:
        if "YauBenchRayleigh" in prompt and "rayleigh_sq_nonneg" not in prompt:
            return (
                "import Mathlib.Basic.Real.Basic\n"
                "import Mathlib.Tactic.Linarith\n"
                "import Mathlib.Tactic.Ring\n\n"
                "namespace YauBenchRayleigh\n\n"
                "theorem rayleigh_nonneg_bound (E D lam : ℝ) (hE : 0 < E) (hD : 0 ≤ D)\n"
                "    (h_ray : lam * E = D) : 0 ≤ lam := by\n"
                "  by_contra hlt\n"
                "  have hneg : lam < 0 := by linarith\n"
                "  have hmul : lam * E < 0 := mul_neg_of_neg_of_pos hneg hE\n"
                "  linarith\n\n"
                "theorem rayleigh_sq_nonneg (x : ℝ) : 0 ≤ x * x := by\n"
                "  exact mul_self_nonneg x\n\n"
                "end YauBenchRayleigh\n"
            )
        for marker in ("Parent Lean 4 code:", "Existing Lean 4 Code:"):
            if marker in prompt:
                return extract_lean_block(prompt.split(marker, 1)[1])
        return extract_lean_block(prompt)

    def mock_outer_llm(_prompt: str, **_kwargs) -> str:
        code = INNER_PATH.read_text().replace("ucb_c: float = 1.4", "ucb_c: float = 1.1")
        return f"DIAGNOSIS: Tighten UCB exploration constant for faster exploitation.\n```python\n{code}\n```"

    return mock_inner_llm, mock_outer_llm


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description="Two-loop AIDE² Lean 4 theorem prover")
    parser.add_argument("--outer-steps", type=int, default=3)
    parser.add_argument("--inner-steps", type=int, default=6)
    parser.add_argument("--model", default="gemini-4-hydrogen")
    parser.add_argument("--outer-model", default="gemini-4-hydrogen")
    parser.add_argument("--no-yau", action="store_true", help="Skip primary YauFirstEigenvalue.lean")
    parser.add_argument("--max-benchmarks", type=int, default=None)
    parser.add_argument("--dry-run", action="store_true", help="Run offline with mock LLMs")
    parser.add_argument("--benchmarks", default=None,
                        help="Benchmark JSON file (default: benchmarks/yau_subgoals.json)")
    parser.add_argument("--run-id", default=None,
                        help="Append this run to outer_tree.json under this tag")
    parser.add_argument("--snapshot-prefix", default="bench",
                        help="Filename prefix for verified benchmark snapshots")
    return parser.parse_args()


if __name__ == "__main__":
    args = parse_args()
    if args.dry_run:
        in_llm, out_llm = _dry_run_llms()
        run_aide2(
            outer_steps=args.outer_steps,
            inner_steps=args.inner_steps,
            inner_model=args.model,
            outer_model=args.outer_model,
            include_yau=not args.no_yau,
            max_benchmarks=args.max_benchmarks,
            inner_llm_fn=in_llm,
            outer_llm_fn=out_llm,
            benchmark_path=Path(args.benchmarks) if args.benchmarks else None,
            run_id=args.run_id,
            snapshot_prefix=args.snapshot_prefix,
        )
    else:
        ensure_gemini_api_key()
        run_aide2(
            outer_steps=args.outer_steps,
            inner_steps=args.inner_steps,
            inner_model=args.model,
            outer_model=args.outer_model,
            include_yau=not args.no_yau,
            max_benchmarks=args.max_benchmarks,
            benchmark_path=Path(args.benchmarks) if args.benchmarks else None,
            run_id=args.run_id,
            snapshot_prefix=args.snapshot_prefix,
        )
