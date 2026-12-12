import math
import os
import random
from dataclasses import dataclass, field
from pathlib import Path
from typing import Callable

STRATEGIES: dict[str, str] = {
    "conservative": "Add one small, self-contained helper lemma or corollary at the end of the file using standard tactics (ring, linarith, positivity). Use a unique name.",
    "aggressive_rewrite": "Add a new key structural lemma or algebraic identity at the end of the file using step-by-step `have` deductions.",
    "ensemble": "Combine existing proved theorems into a new cumulative target theorem at the end of the file.",
    "tuned_specialist": "Apply specialized domain tactics (nlinarith, positivity, gcongr, field_simp, ring) to prove a new inequality or identity lemma.",
    "robust_simple": "Add an elementary lemma using short `have` steps with explicit type signatures to guarantee fast kernel verification.",
}


@dataclass
class InnerConfig:
    steps: int = 8
    model: str = "gemini-4-hydrogen"
    thinking_level: str = "high"
    ucb_c: float = 1.4
    softmax_temp: float = 0.7
    fork_patience: int = 3
    max_context_chars: int = 1600
    max_debug_depth: int = 2
    draft_branches: int = 2
    seed: int = 42


@dataclass
class SolutionNode:
    node_id: int
    parent_id: int | None
    code: str
    stage: str
    strategy: str
    valid: bool
    score: float
    theorems: int
    theorem_names: list[str] = field(default_factory=list)
    errors: list[str] = field(default_factory=list)
    summary: str = ""
    debug_depth: int = 0
    visits: int = 0


class StrategyBandit:
    """UCB1 + softmax multi-armed bandit over AIDE85 proof strategies."""

    def __init__(self, arms: list[str], ucb_c: float = 1.4, temp: float = 0.7, seed: int = 42):
        self.arms = list(arms)
        self.ucb_c = ucb_c
        self.temp = max(0.05, temp)
        self.rng = random.Random(seed)
        self.pulls: dict[str, int] = {a: 0 for a in self.arms}
        self.rewards: dict[str, float] = {a: 0.0 for a in self.arms}
        self.total_pulls = 0

    def select(self, prefer_unexplored: bool = False) -> str:
        if prefer_unexplored:
            min_pulls = min(self.pulls.values())
            candidates = [a for a in self.arms if self.pulls[a] == min_pulls]
            return self.rng.choice(candidates)

        scores: dict[str, float] = {}
        log_n = math.log(max(1, self.total_pulls + 1))
        for arm in self.arms:
            if self.pulls[arm] == 0:
                mean = 1.0
                pull_cnt = 1
            else:
                mean = self.rewards[arm] / self.pulls[arm]
                pull_cnt = self.pulls[arm]
            bonus = self.ucb_c * math.sqrt(log_n / pull_cnt)
            scores[arm] = mean + bonus

        max_s = max(scores.values())
        weights = [math.exp((scores[a] - max_s) / self.temp) for a in self.arms]
        total_w = sum(weights)
        if total_w <= 0:
            return self.rng.choice(self.arms)
        probs = [w / total_w for w in weights]
        return self.rng.choices(self.arms, weights=probs, k=1)[0]

    def update(self, arm: str, reward: float) -> None:
        self.pulls[arm] += 1
        self.rewards[arm] += reward
        self.total_pulls += 1

    def stats(self) -> dict[str, dict[str, float]]:
        return {
            arm: {
                "pulls": self.pulls[arm],
                "mean_reward": round(self.rewards[arm] / self.pulls[arm], 3)
                if self.pulls[arm] > 0
                else 0.0,
            }
            for arm in self.arms
        }


def default_llm_call(prompt: str, model: str = "gemini-4-hydrogen", thinking_level: str = "high") -> str:
    """Call Gemini via google-genai with transient-503 fallback and extract Lean 4 code."""
    from google import genai
    from google.genai import types

    api_key = os.environ.get("GEMINI_API_KEY", "").strip()
    if not api_key:
        raise RuntimeError("GEMINI_API_KEY is not set in environment")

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
            return extract_lean_block(res.text or "")
        except Exception as exc:
            msg = str(exc)
            last_err = exc
            if "400" in msg and "thinking" in msg.lower():
                res = client.models.generate_content(model=cand_model, contents=prompt)
                return extract_lean_block(res.text or "")
            if any(code in msg for code in ("503", "429", "UNAVAILABLE", "RESOURCE_EXHAUSTED")):
                continue
            raise
    raise RuntimeError(f"All Gemini models unavailable: {last_err}")


def extract_lean_block(text: str) -> str:
    """Extract Lean code from fenced markdown responses."""
    cleaned = text.strip()
    if "```lean" in cleaned:
        code = cleaned.split("```lean", 1)[1]
        if "```" in code:
            code = code.split("```", 1)[0]
        return code.strip()
    if "```" in cleaned:
        parts = cleaned.split("```")
        if len(parts) >= 3:
            return parts[1].strip()
        code = parts[1] if len(parts) > 1 else cleaned
        return code.strip()
    return cleaned


def summarize_node(node: SolutionNode) -> str:
    """Create a compact one-line reflection summary for bounded context memory."""
    if node.valid:
        return (
            f"#{node.node_id}[{node.stage}/{node.strategy}] "
            f"VALID score={node.score} thms={node.theorems}"
        )
    err = node.errors[0][:90] if node.errors else "unknown error"
    return f"#{node.node_id}[{node.stage}/{node.strategy}] FAIL({err})"


def compress_context(
    nodes: list[SolutionNode],
    best_node: SolutionNode,
    bandit: StrategyBandit,
    max_chars: int,
) -> str:
    """Compress tree search history into a bounded summary (anti-bloat memory)."""
    recent_lines = [summarize_node(n) for n in nodes[-4:]]
    failed_patterns: list[str] = []
    for n in reversed(nodes):
        if not n.valid and n.errors:
            msg = n.errors[0].strip().replace("\n", " ")
            if msg not in failed_patterns:
                failed_patterns.append(msg[:100])
        if len(failed_patterns) >= 2:
            break

    top_arms = sorted(
        bandit.stats().items(),
        key=lambda kv: kv[1]["mean_reward"],
        reverse=True,
    )[:3]
    arm_str = ", ".join(f"{k}:{v['mean_reward']}({v['pulls']})" for k, v in top_arms)
    proved_str = ", ".join(best_node.theorem_names[-6:]) or "none"

    parts = [
        f"Best node #{best_node.node_id}: score={best_node.score}, theorems={best_node.theorems}",
        f"Existing theorems (MUST keep intact): {proved_str}",
        f"Top strategy arms: {arm_str}",
        "Recent steps: " + " | ".join(recent_lines),
    ]
    if failed_patterns:
        parts.append("Recent errors to avoid: " + " ; ".join(failed_patterns))

    summary = "\n".join(parts)
    if len(summary) > max_chars:
        return summary[: max_chars - 3] + "..."
    return summary


def select_action_and_parent(
    nodes: list[SolutionNode],
    best_node: SolutionNode,
    stagnant_steps: int,
    config: InnerConfig,
) -> tuple[str, SolutionNode, bool]:
    """Choose (stage, parent_node, is_fork) using AIDE85 tree search policy."""
    last_node = nodes[-1]

    # Priority 1: Immediate debug recovery for failing candidate nodes
    if not last_node.valid and last_node.debug_depth < config.max_debug_depth:
        return "debug", last_node, False

    step_idx = len(nodes) - 1  # excludes root node

    # Priority 2: Initial draft branches from best node
    if step_idx < config.draft_branches:
        return "draft", best_node, False

    # Priority 3: Periodic forking when search stagnates
    if stagnant_steps >= config.fork_patience:
        return "draft", best_node, True

    # Priority 4: Exploitation/Improvement on current best node
    return "improve", best_node, False


def build_prompt(
    stage: str,
    strategy_key: str,
    parent_node: SolutionNode,
    compressed_ctx: str,
    goal_description: str,
) -> str:
    """Construct bounded prompt for draft, debug, or improve action."""
    strategy_desc = STRATEGIES.get(strategy_key, "")

    if stage == "debug":
        err_block = "\n".join(parent_node.errors[:3]) if parent_node.errors else "Unknown compilation failure"
        action = (
            f"Fix Lean 4 errors in the code below.\n"
            f"ERRORS:\n{err_block}\n\n"
            "REQUIREMENTS:\n"
            "- Fix syntax/tactic errors so the file compiles with 0 errors.\n"
            "- Keep all existing proved theorems intact.\n"
            "- Do NOT use `sorry`, `admit`, `axiom`, `unsafe`, or `opaque`."
        )
    elif stage == "draft":
        action = (
            "Extend the Lean 4 code with ONE new proved theorem advancing the goal.\n"
            "REQUIREMENTS:\n"
            "- Keep ALL existing theorems unchanged.\n"
            "- Append ONE new theorem with a unique descriptive name at the end.\n"
            "- Prove completely using valid tactics (`by ...`) without `sorry`/`admit`."
        )
    else:
        action = (
            "Improve the Lean 4 proof by adding ONE new proved mathematical theorem or lemma.\n"
            "REQUIREMENTS:\n"
            "- Keep ALL existing theorems intact.\n"
            "- Append ONE new non-trivial proved theorem at the end with a unique name.\n"
            "- Prove completely without `sorry`/`admit` using robust tactics (linarith, ring, positivity, gcongr, exact)."
        )

    return (
        f"Goal: {goal_description}\n"
        f"Mode: {stage.upper()} | Strategy [{strategy_key}]: {strategy_desc}\n"
        f"{action}\n\n"
        f"Context:\n{compressed_ctx}\n\n"
        f"Existing Lean 4 Code:\n```lean\n{parent_node.code}\n```\n\n"
        f"Return ONLY the complete, updated Lean 4 code in ```lean ... ``` block."
    )


def run_inner_loop(
    initial_code: str,
    task_name: str,
    goal_description: str,
    check_fn: Callable[[str, str | None], dict],
    llm_fn: Callable[..., str] | None = None,
    config: InnerConfig | None = None,
    work_dir: str | Path = ".",
) -> dict:
    """Execute the AIDE85 inner tree-search loop and return telemetry + best Lean code."""
    cfg = config or InnerConfig()
    call_llm = llm_fn or default_llm_call
    work_path = Path(work_dir)
    work_path.mkdir(parents=True, exist_ok=True)
    candidate_path = work_path / f"{task_name}_candidate.lean"
    candidate_path.write_text(initial_code)

    base_res = check_fn(str(candidate_path), initial_code)
    root = SolutionNode(
        node_id=0,
        parent_id=None,
        code=initial_code,
        stage="root",
        strategy="baseline",
        valid=bool(base_res["valid"]),
        score=float(base_res["score"]),
        theorems=int(base_res.get("theorems", 0)),
        theorem_names=list(base_res.get("theorem_names", [])),
        errors=list(base_res.get("errors", [])),
    )
    root.summary = summarize_node(root)

    nodes: list[SolutionNode] = [root]
    best_node = root
    bandit = StrategyBandit(
        list(STRATEGIES.keys()),
        ucb_c=cfg.ucb_c,
        temp=cfg.softmax_temp,
        seed=cfg.seed,
    )

    stagnant_steps = 0
    valid_count = 0
    debug_attempts = 0
    debug_recoveries = 0
    prompt_chars_log: list[int] = []
    history: list[dict] = []

    for step in range(1, cfg.steps + 1):
        stage, parent, is_fork = select_action_and_parent(nodes, best_node, stagnant_steps, cfg)
        if is_fork:
            stagnant_steps = 0
        strategy_key = bandit.select(prefer_unexplored=is_fork)
        parent.visits += 1

        ctx = compress_context(nodes, best_node, bandit, cfg.max_context_chars)
        prompt = build_prompt(stage, strategy_key, parent, ctx, goal_description)
        prompt_chars_log.append(len(prompt))

        candidate_code = call_llm(prompt, model=cfg.model, thinking_level=cfg.thinking_level)
        candidate_path.write_text(candidate_code)
        res = check_fn(str(candidate_path), initial_code)

        if stage == "debug":
            debug_attempts += 1
            if res["valid"]:
                debug_recoveries += 1

        node = SolutionNode(
            node_id=step,
            parent_id=parent.node_id,
            code=candidate_code,
            stage=stage,
            strategy=strategy_key,
            valid=bool(res["valid"]),
            score=float(res["score"]),
            theorems=int(res.get("theorems", 0)),
            theorem_names=list(res.get("theorem_names", [])),
            errors=list(res.get("errors", [])),
            debug_depth=(parent.debug_depth + 1) if stage == "debug" else 0,
        )
        node.summary = summarize_node(node)
        nodes.append(node)

        if node.valid:
            valid_count += 1

        score_delta = node.score - best_node.score
        if node.valid and node.score > best_node.score:
            reward = 1.0 + min(2.0, score_delta / 10.0)
            best_node = node
            stagnant_steps = 0
        elif node.valid:
            reward = 0.5 if stage == "debug" else 0.25
            stagnant_steps += 1
        else:
            reward = -0.3
            stagnant_steps += 1

        bandit.update(strategy_key, reward)
        history.append(
            {
                "step": step,
                "stage": stage,
                "strategy": strategy_key,
                "parent_id": parent.node_id,
                "forked": is_fork,
                "valid": node.valid,
                "score": node.score,
                "theorems": node.theorems,
                "errors": node.errors[:2],
            }
        )

    score_gain = round(best_node.score - root.score, 3)
    valid_rate = round(valid_count / max(1, cfg.steps), 3)
    debug_recovery_rate = round(debug_recoveries / max(1, debug_attempts), 3)
    avg_prompt_chars = round(sum(prompt_chars_log) / max(1, len(prompt_chars_log)), 1)

    return {
        "task_name": task_name,
        "start_score": root.score,
        "best_score": best_node.score,
        "score_gain": score_gain,
        "best_code": best_node.code,
        "best_theorems": best_node.theorems,
        "valid_rate": valid_rate,
        "debug_attempts": debug_attempts,
        "debug_recoveries": debug_recoveries,
        "debug_recovery_rate": debug_recovery_rate,
        "avg_prompt_chars": avg_prompt_chars,
        "arm_stats": bandit.stats(),
        "history": history,
        "trace_summary": compress_context(nodes, best_node, bandit, cfg.max_context_chars),
    }