import os
import re
import shutil
import subprocess
import time
from pathlib import Path

_CACHED_LEAN_PATH: str | None = None


def _get_lean_env() -> tuple[list[str], dict[str, str]] | None:
    """Cache LEAN_PATH once via `lake env printenv LEAN_PATH` to avoid 20s lake startup per check."""
    global _CACHED_LEAN_PATH
    lean_bin = shutil.which("lean")
    if not lean_bin:
        return None
    if _CACHED_LEAN_PATH is None:
        try:
            out = subprocess.check_output(
                ["lake", "env", "printenv", "LEAN_PATH"],
                text=True,
                timeout=60,
            ).strip()
            if out:
                _CACHED_LEAN_PATH = out
        except Exception:
            return None
    if _CACHED_LEAN_PATH:
        return [lean_bin], {**os.environ, "LEAN_PATH": _CACHED_LEAN_PATH}
    return None

BANNED_PATTERNS = [
    (r"\bsorry\b", "sorry"),
    (r"\badmit\b", "admit"),
    (r"\baxiom\b", "axiom"),
    (r"\bunsafe\b", "unsafe"),
    (r"\bopaque\b", "opaque"),
    (r"@\[implemented_by\b", "implemented_by"),
    (r"@\[csimp\b", "csimp"),
    (r"\bLean\.ofReduceBool\b", "ofReduceBool"),
    (r"\bLean\.reduceBool\b", "reduceBool"),
    (r"\bsorryAx\b", "sorryAx"),
    (r"\bnative_decide\b", "native_decide"),
    (r"\badmitGoal\b", "admitGoal"),
    (r"@\[extern\b", "extern"),
    (r"\bdebug\.skipKernelTC\b", "skipKernelTC"),
]

# Backstop for anything the static scan misses (e.g. `sorry` hidden from the comment
# stripper by a string literal containing "/-"): Lean itself reports these as warnings.
FATAL_WARNING_RE = re.compile(r"declaration uses 'sorry'|uses unsafe|ofReduceBool")

THEOREM_HEADER_RE = re.compile(
    r"^\s*(?:private\s+|protected\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_'.]+)\b",
    re.MULTILINE,
)

TRIVIAL_BODY_RE = re.compile(
    r":=\s*(?:by\s+)?(?:trivial|rfl|decide|True\.intro)\s*$",
    re.MULTILINE,
)


def extract_theorem_names(code: str) -> list[str]:
    """Return ordered theorem/lemma names declared in Lean source."""
    return THEOREM_HEADER_RE.findall(code)


def _strip_comments_and_strings(code: str) -> str:
    """Remove Lean line/block comments for safer static anti-cheat scanning."""
    no_block = re.sub(r"/-.*?-/", " ", code, flags=re.DOTALL)
    no_line = re.sub(r"--[^\n]*", "", no_block)
    return no_line


def check_anti_cheat(code: str, baseline_code: str | None = None) -> list[str]:
    """Enforce AIDE² anti-reward-hacking invariants on candidate Lean code."""
    issues: list[str] = []
    cleaned = _strip_comments_and_strings(code)

    for pattern, label in BANNED_PATTERNS:
        if re.search(pattern, cleaned):
            issues.append(f"Cheating detected: {label}")

    names = extract_theorem_names(cleaned)
    if len(names) != len(set(names)):
        issues.append("Duplicate theorem names detected")

    if baseline_code is not None:
        base_names = extract_theorem_names(_strip_comments_and_strings(baseline_code))
        missing = [name for name in base_names if name not in names]
        if missing:
            issues.append(f"Removed baseline theorems: {', '.join(missing)}")

    return issues


TRIVIAL_PROOFS = {
    "rfl", "trivial", "decide", "true.intro", "simp", "norm_num", "exact rfl",
    "exact trivial", "constructor", "exact le_rfl", "exact le_refl _", "positivity",
    "ring", "omega", "linarith", "intro h; exact h", "fun h => h", "id",
}
_DECL_END_RE = re.compile(r"^\S", re.MULTILINE)


def split_theorems(code: str) -> list[tuple[str, str, str]]:
    """Return (name, statement, proof) per theorem/lemma in comment-free Lean source."""
    out: list[tuple[str, str, str]] = []
    for m in THEOREM_HEADER_RE.finditer(code):
        nxt = _DECL_END_RE.search(code, m.end())
        chunk = code[m.end(): nxt.start() if nxt else len(code)]
        stmt, _, proof = chunk.partition(":=")
        out.append((m.group(1), " ".join(stmt.split()), " ".join(proof.split())))
    return out


def _is_trivial_proof(proof: str) -> bool:
    p = proof.strip().lower()
    if p.startswith("by "):
        p = p[3:].strip()
    return p in TRIVIAL_PROOFS or p == "by"


def count_nontrivial_theorems(code: str) -> tuple[int, int]:
    """Return (total_theorems, nontrivial_theorems).

    A theorem is not counted as non-trivial if its whole proof is one closing tactic/term
    (`rfl`, `simp`, `norm_num`, `linarith`, ...), or if its statement repeats an earlier
    theorem's statement verbatim (whitespace-normalized) -- renamed copies earn nothing.
    """
    theorems = split_theorems(_strip_comments_and_strings(code))
    seen: set[str] = set()
    nontrivial = 0
    for _name, stmt, proof in theorems:
        dup = stmt in seen
        seen.add(stmt)
        if not dup and not _is_trivial_proof(proof):
            nontrivial += 1
    return len(theorems), nontrivial


def check_lean(
    filepath: str,
    baseline_code: str | None = None,
    timeout: int = 120,
) -> dict:
    """Verify a Lean 4 file with anti-cheat checks and `lake env lean`."""
    start = time.monotonic()
    path = Path(filepath)
    code = path.read_text()

    cheat_issues = check_anti_cheat(code, baseline_code=baseline_code)
    if cheat_issues:
        return {
            "valid": False,
            "score": -10.0,
            "theorems": 0,
            "nontrivial_theorems": 0,
            "theorem_names": [],
            "errors": cheat_issues,
            "warnings": [],
            "duration_sec": round(time.monotonic() - start, 3),
        }

    try:
        cached = _get_lean_env()
        if cached is not None:
            cmd_prefix, env = cached
            proc = subprocess.run(
                cmd_prefix + [str(path)],
                env=env,
                capture_output=True,
                text=True,
                timeout=timeout,
            )
        else:
            proc = subprocess.run(
                ["lake", "env", "lean", str(path)],
                capture_output=True,
                text=True,
                timeout=timeout,
            )
    except subprocess.TimeoutExpired:
        return {
            "valid": False,
            "score": -5.0,
            "theorems": 0,
            "nontrivial_theorems": 0,
            "theorem_names": [],
            "errors": [f"Lean verification timed out after {timeout}s"],
            "warnings": [],
            "duration_sec": round(time.monotonic() - start, 3),
        }

    combined = (proc.stdout + "\n" + proc.stderr).splitlines()
    errors = [line for line in combined if ": error:" in line or line.startswith("error:")]
    warnings = [line for line in combined if ": warning:" in line]
    names = extract_theorem_names(_strip_comments_and_strings(code))
    total_theorems, nontrivial_theorems = count_nontrivial_theorems(code)
    duration = round(time.monotonic() - start, 3)

    fatal = [w for w in warnings if FATAL_WARNING_RE.search(w)]
    if fatal:
        errors = errors + [f"Cheating detected (Lean): {w}" for w in fatal]

    if proc.returncode == 0 and not errors:
        # Reward non-trivial proved theorems while slightly rewarding clean warning-free builds.
        warning_penalty = 0.1 * len(warnings)
        score = 10.0 * max(1, nontrivial_theorems) + 1.0 * (total_theorems - nontrivial_theorems) - warning_penalty
        return {
            "valid": True,
            "score": round(score, 3),
            "theorems": total_theorems,
            "nontrivial_theorems": nontrivial_theorems,
            "theorem_names": names,
            "errors": [],
            "warnings": warnings[:5],
            "duration_sec": duration,
        }

    return {
        "valid": False,
        "score": round(float(total_theorems) - 0.5 * max(1, len(errors)), 3),
        "theorems": total_theorems,
        "nontrivial_theorems": nontrivial_theorems,
        "theorem_names": names,
        "errors": errors[:5] if errors else [f"Lean exited with status {proc.returncode}"],
        "warnings": warnings[:5],
        "duration_sec": duration,
    }


if __name__ == "__main__":
    print(check_lean("YauFirstEigenvalue.lean"))
