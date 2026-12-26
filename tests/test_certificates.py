"""Checks of scripts/rayleigh_certificate.py and of the frozen lemma benchmark."""
import json
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts" / "eval"))
import lemma_bench as B  # noqa: E402


def test_certificates_on_disk_are_reproduced():
    """The Lean file is what the interval arithmetic gives; nobody edited a bound by hand."""
    r = subprocess.run([sys.executable, "scripts/rayleigh_certificate.py", "--check"], cwd=ROOT,
                       capture_output=True, text=True, timeout=300)
    assert r.returncode == 0, r.stdout + r.stderr


def test_benchmark_is_frozen_and_has_one_reference_per_problem():
    probs = B.load()                       # fails if the hash changed
    refs = [json.loads(x) for x in (B.BENCH / "references.jsonl").read_text().splitlines()]
    assert sorted(r["id"] for r in refs) == sorted(probs)
    assert all(B.banned(r["tactics"]) is None for r in refs)


def test_prover_cannot_leave_the_tactic_block():
    for bad in ["sorry", "exact foo\naxiom foo : False", "simp\ntheorem x : True := trivial",
                "set_option maxHeartbeats 0 in simp", "simp -- done", "admit"]:
        assert B.banned(bad), bad
