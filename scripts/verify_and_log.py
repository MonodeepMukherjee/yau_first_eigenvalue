"""Build one Lean module, report PASS/FAIL, and append the result to benchmarks/results.jsonl.

Usage: python3 scripts/verify_and_log.py <Module.Name> <path/to/File.lean> <agent-tag>
PASS requires a clean build and no `sorry` warning. The first error is logged, not the tail.
"""
import datetime, json, pathlib, subprocess, sys, time

ROOT = pathlib.Path(__file__).resolve().parent.parent
LOG = ROOT / "benchmarks" / "results.jsonl"


def main() -> int:
    if len(sys.argv) != 4:
        print(__doc__); return 2
    module, path, agent = sys.argv[1:]
    t0 = time.time()
    proc = subprocess.run(["lake", "build", module], cwd=ROOT, capture_output=True, text=True)
    out = proc.stdout + proc.stderr
    has_sorry = "declaration uses 'sorry'" in out
    ok = proc.returncode == 0 and not has_sorry
    first_err = next((l for l in out.splitlines() if "error" in l.lower()), "")
    rec = {"time": datetime.datetime.now().isoformat(timespec="seconds"), "module": module,
           "file": path, "agent": agent, "status": "PASS" if ok else "FAIL",
           "sorry": has_sorry, "seconds": round(time.time() - t0, 1), "first_error": first_err}
    LOG.parent.mkdir(exist_ok=True)
    with LOG.open("a") as f:
        f.write(json.dumps(rec) + "\n")
    print(f"[{rec['status']}] {module} ({rec['seconds']}s)")
    if not ok:
        print(first_err or out[-2000:])
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
