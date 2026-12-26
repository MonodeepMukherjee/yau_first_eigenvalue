#!/usr/bin/env python3
"""Frozen lemma benchmark: the prover fills one tactic block, and nothing else.

`benchmarks/lemma_bench/problems.json` holds the statements. Its hash is fixed below, so a result
always refers to the same problems. A prover sees a statement and returns tactics. It cannot change a
statement, add declarations or choose what to prove, so scores measure tactic synthesis only.

A proof counts if Lean accepts it, no banned word occurs, and `#print axioms` lists only the three
standard axioms.

Provers
  --prover baseline            fixed tactic list, no LLM; a problem is solved if one entry works
  --prover reference           the human-checked proofs in references.jsonl (sanity check: must be all)
  --prover file --answers F    any other prover: JSON lines {"id": ..., "tactics": ...}, in order;
                               several lines per id are several attempts

`--export F` writes the prompts, without the reference proofs, for an LLM run. Do not give the prover
references.jsonl.
"""
import argparse
import concurrent.futures as cf
import hashlib
import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "src"))
from verifier import BANNED_PATTERNS  # noqa: E402

BENCH = ROOT / "benchmarks" / "lemma_bench"
SHA256 = "8f11800441e94ca61ae8f87a907f3036cadae3ea02b03ef92ef1a17d0c6296de"
BASELINE = ["linarith", "nlinarith", "positivity", "simp", "norm_num", "ring_nf; linarith",
            "ring_nf; nlinarith", "field_simp; nlinarith", "aesop", "grind"]
# a tactic block must not open a new command or switch off a check
BANNED = [p for p, _ in BANNED_PATTERNS] + [
    r"^\S*\s*(theorem|lemma|def|abbrev|instance|example|macro|macro_rules|syntax|notation|elab|"
    r"elab_rules|local|open|namespace|section|end|import|attribute|variable|initialize)\b",
    r"\brun_tac\b", r"\brun_cmd\b", r"\bset_option\b", r"#\w+", r"\bstop\b", r"/-", r"--"]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def load():
    raw = (BENCH / "problems.json").read_bytes()
    if hashlib.sha256(raw).hexdigest() != SHA256:
        raise SystemExit("[FAIL] problems.json differs from the frozen version")
    return {p["id"]: p for p in json.loads(raw)["problems"]}


def banned(tactics):
    return next((p for p in BANNED if re.search(p, tactics, re.M)), None)


def source(p, tactics):
    body = "\n".join("  " + line for line in tactics.splitlines())
    return ("\n".join(f"import {i}" for i in p["imports"])
            + f"\n\n{p['statement']} := by\n{body}\n\n#print axioms {p['id']}\n")


def check(p, tactics, env, timeout=60):
    """(solved, message)"""
    bad = banned(tactics)
    if bad:
        return False, f"banned: {bad}"
    with tempfile.TemporaryDirectory() as d:
        f = pathlib.Path(d) / "Candidate.lean"
        f.write_text(source(p, tactics))
        try:
            r = subprocess.run(["lean", str(f)], env=env, cwd=ROOT, capture_output=True, text=True,
                               timeout=timeout)
        except subprocess.TimeoutExpired:
            return False, "timeout"
    out = r.stdout + r.stderr
    if r.returncode or "error" in out or "sorry" in out:
        return False, next((x for x in out.splitlines() if "error" in x), "error")[-160:]
    m = re.search(rf"'{p['id']}' depends on axioms: \[(.*?)\]", out, re.S)
    if not m and "does not depend on any axioms" not in out:
        return False, "no axiom report"
    extra = {a.strip() for a in m[1].split(",")} - AXIOMS if m else set()
    return (not extra), f"axioms: {sorted(extra)}" if extra else "ok"


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    ap.add_argument("--prover", choices=["baseline", "reference", "file"], default="baseline")
    ap.add_argument("--answers", type=pathlib.Path)
    ap.add_argument("--export", type=pathlib.Path)
    ap.add_argument("--jobs", type=int, default=min(4, os.cpu_count() or 1))
    ap.add_argument("--out", type=pathlib.Path)
    a = ap.parse_args()
    probs = load()
    if a.export:
        a.export.write_text("".join(json.dumps(
            {"id": k, "topic": p["topic"], "prompt": "Reply with the tactic block that replaces ?.\n"
             + source(p, "?").split("\n\n#print")[0]}, ensure_ascii=False) + "\n"
            for k, p in probs.items()))
        return 0
    if a.prover == "baseline":
        tries = [(k, t) for k in probs for t in ["intros; " + t for t in BASELINE]]
    else:
        path = BENCH / "references.jsonl" if a.prover == "reference" else a.answers
        rows = [json.loads(x) for x in path.read_text().splitlines() if x.strip()]
        tries = [(r["id"], r["tactics"]) for r in rows if r["id"] in probs]
    lp = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True)
    env = {**os.environ, "LEAN_PATH": lp.strip()}
    t0 = time.time()
    with cf.ThreadPoolExecutor(a.jobs) as ex:
        res = list(ex.map(lambda x: check(probs[x[0]], x[1], env), tries))
    rec = []
    for k, p in probs.items():
        mine = [(t, r) for (i, t), r in zip(tries, res) if i == k]
        win = next((n for n, (_, r) in enumerate(mine) if r[0]), None)
        rec.append({"id": k, "topic": p["topic"], "solved": win is not None, "attempts": len(mine),
                    "first_success": None if win is None else win + 1,
                    "tactics": None if win is None else mine[win][0],
                    "last_message": mine[-1][1][1] if mine else "no answer"})
        print(f"[{'PASS' if win is not None else 'FAIL'}] {k:30s} {p['topic']:20s} "
              + (mine[win][0].splitlines()[0] if win is not None and a.prover == 'baseline' else ""))
    n = sum(r["solved"] for r in rec)
    print(f"{a.prover}: {n}/{len(rec)} solved, {len(tries)} attempts, {time.time() - t0:.0f} s")
    if a.out:
        a.out.write_text(json.dumps({"prover": a.prover, "problems_sha256": SHA256, "solved": n,
                                     "total": len(rec), "results": rec}, indent=1,
                                    ensure_ascii=False) + "\n")
    return 0 if a.prover != "reference" or n == len(rec) else 1


if __name__ == "__main__":
    raise SystemExit(main())
