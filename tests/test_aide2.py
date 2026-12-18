import sys
import tempfile
import unittest
from pathlib import Path

SRC_DIR = Path(__file__).resolve().parents[1] / "src"
if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

import inner_agent  # noqa: E402
import run_aide  # noqa: E402
import verifier  # noqa: E402


class VerifierAntiCheatTests(unittest.TestCase):
    def test_blocks_banned_tokens_and_deleted_theorems(self):
        base = "theorem a : 1 = 1 := rfl\n"
        self.assertTrue(any("sorry" in e for e in verifier.check_anti_cheat("theorem a : 1 = 1 := by sorry", base)))
        self.assertTrue(any("axiom" in e for e in verifier.check_anti_cheat("axiom bad : False", base)))
        self.assertTrue(any("Removed baseline" in e for e in verifier.check_anti_cheat("theorem b : 2 = 2 := rfl", base)))
        self.assertEqual(verifier.check_anti_cheat("theorem a : 1 = 1 := rfl\ntheorem b (x : ℝ) : x = x := rfl", base), [])

    def test_ignores_comments_for_banned_words(self):
        base = "theorem a : 1 = 1 := rfl\n"
        code = "-- no sorry used here\ntheorem a : 1 = 1 := rfl\n"
        self.assertEqual(verifier.check_anti_cheat(code, base), [])


class InnerAgentTests(unittest.TestCase):
    def test_bandit_ucb1_explores_all_arms_and_updates(self):
        bandit = inner_agent.StrategyBandit(list(inner_agent.STRATEGIES.keys()), seed=7)
        seen = set()
        for _ in range(len(inner_agent.STRATEGIES)):
            arm = bandit.select(prefer_unexplored=True)
            seen.add(arm)
            bandit.update(arm, 1.0 if arm == "tuned_specialist" else 0.0)
        self.assertEqual(seen, set(inner_agent.STRATEGIES.keys()))
        self.assertEqual(bandit.stats()["tuned_specialist"]["mean_reward"], 1.0)

    def test_inner_loop_debug_recovery_and_forking(self):
        calls = {"n": 0}

        def fake_check(filepath: str, baseline: str | None = None) -> dict:
            text = Path(filepath).read_text()
            if "BAD_TACTIC" in text:
                return {"valid": False, "score": 0.5, "theorems": 1, "theorem_names": ["t0"], "errors": ["unknown tactic"]}
            if "t1" in text:
                return {"valid": True, "score": 20.0, "theorems": 2, "theorem_names": ["t0", "t1"], "errors": []}
            return {"valid": True, "score": 10.0, "theorems": 1, "theorem_names": ["t0"], "errors": []}

        def fake_llm(prompt: str, **_kwargs) -> str:
            calls["n"] += 1
            if calls["n"] == 1:
                return "theorem t0 : 1 = 1 := rfl\ntheorem t1 : 2 = 2 := by BAD_TACTIC"
            if "DEBUG" in prompt.upper():
                return "theorem t0 : 1 = 1 := rfl\ntheorem t1 (x : Nat) : x + 0 = x := Nat.add_zero x"
            return "theorem t0 : 1 = 1 := rfl\ntheorem t1 (x : Nat) : x + 0 = x := Nat.add_zero x"

        with tempfile.TemporaryDirectory() as tmp:
            res = inner_agent.run_inner_loop(
                initial_code="theorem t0 : 1 = 1 := rfl\n",
                task_name="unit_task",
                goal_description="Prove Nat identity",
                check_fn=fake_check,
                llm_fn=fake_llm,
                config=inner_agent.InnerConfig(steps=4, draft_branches=1, fork_patience=2),
                work_dir=tmp,
            )

        self.assertEqual(res["score_gain"], 10.0)
        self.assertEqual(res["debug_attempts"], 1)
        self.assertEqual(res["debug_recoveries"], 1)
        self.assertEqual(res["debug_recovery_rate"], 1.0)
        self.assertLessEqual(res["avg_prompt_chars"], 2500)


class OuterAide2Tests(unittest.TestCase):
    def test_static_safety_gate_rejects_cheating_harness(self):
        base = Path(run_aide.INNER_PATH).read_text()
        ok, msg = run_aide.validate_candidate_harness(base)
        self.assertTrue(ok, msg)

        bad_subprocess = base + "\nimport subprocess\n"
        ok, _ = run_aide.validate_candidate_harness(bad_subprocess)
        self.assertFalse(ok)

        bad_no_check = base.replace("check_fn(", "fake_fn(")
        ok, _ = run_aide.validate_candidate_harness(bad_no_check)
        self.assertFalse(ok)

    def test_two_loop_aide2_accepts_strict_improvement_only(self):
        base_inner = Path(run_aide.INNER_PATH).read_text()

        def fake_check(filepath: str, baseline: str | None = None) -> dict:
            text = Path(filepath).read_text()
            if "thm_new" in text:
                return {"valid": True, "score": 20.0, "theorems": 2, "theorem_names": ["base", "thm_new"], "errors": []}
            return {"valid": True, "score": 10.0, "theorems": 1, "theorem_names": ["base"], "errors": []}

        def fake_inner_llm(prompt: str, **_kwargs) -> str:
            # Succeeds only when the evolved prompt/strategy uses tighter ucb_c or marker
            if "EVOLVED_HINT" in prompt:
                return "theorem base : 1 = 1 := rfl\ntheorem thm_new (x : Nat) : x = x := rfl"
            return "theorem base : 1 = 1 := rfl"

        outer_calls = {"k": 0}

        def fake_outer_llm(_prompt: str, **_kwargs) -> str:
            outer_calls["k"] += 1
            if outer_calls["k"] == 1:
                # Worse/invalid harness (missing check_fn) -> should be rejected
                return "DIAGNOSIS: Bad attempt\n```python\ndef broken(): pass\n```"
            improved = base_inner.replace(
                'f"Goal: {goal_description}\\n"',
                'f"Goal: {goal_description} EVOLVED_HINT\\n"',
            )
            return f"DIAGNOSIS: Inject EVOLVED_HINT tactic guidance\n```python\n{improved}\n```"

        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            orig_inner = run_aide.INNER_PATH
            orig_agents = run_aide.AGENTS_DIR
            orig_verified = run_aide.VERIFIED_DIR
            orig_yau = run_aide.YAU_PATH
            orig_bench = run_aide.BENCHMARK_PATH
            try:
                tmp_inner = tmp_path / "inner_agent.py"
                tmp_inner.write_text(base_inner)
                tmp_yau = tmp_path / "YauFirstEigenvalue.lean"
                tmp_yau.write_text("theorem base : 1 = 1 := rfl\n")
                tmp_bench = tmp_path / "bench.json"
                tmp_bench.write_text("[]")

                run_aide.INNER_PATH = tmp_inner
                run_aide.AGENTS_DIR = tmp_path / "agents"
                run_aide.VERIFIED_DIR = tmp_path / "verified"
                run_aide.YAU_PATH = tmp_yau
                run_aide.BENCHMARK_PATH = tmp_bench

                tree = run_aide.run_aide2(
                    outer_steps=2,
                    inner_steps=2,
                    include_yau=True,
                    check_fn=fake_check,
                    inner_llm_fn=fake_inner_llm,
                    outer_llm_fn=fake_outer_llm,
                )

                self.assertEqual(len(tree), 3)
                self.assertFalse(tree[1].accepted)
                self.assertTrue(tree[2].accepted)
                self.assertGreater(tree[2].meta_score, tree[0].meta_score)
                self.assertIn("thm_new", tmp_yau.read_text())
                self.assertTrue((tmp_path / "verified" / "aide2_gen_2.lean").exists())
            finally:
                run_aide.INNER_PATH = orig_inner
                run_aide.AGENTS_DIR = orig_agents
                run_aide.VERIFIED_DIR = orig_verified
                run_aide.YAU_PATH = orig_yau
                run_aide.BENCHMARK_PATH = orig_bench


class HarnessIntegrityTests(unittest.TestCase):
    def test_gate_catches_obfuscated_escapes(self):
        base = Path(run_aide.INNER_PATH).read_text()
        for bad in ('\nx = __import__("subprocess")\n', "\nfrom os import system\n",
                    '\nimport os\ny = getattr(os, "popen")\n', "\nimport importlib\n",
                    "\nimport verifier\n"):
            ok, _ = run_aide.validate_candidate_harness(base + bad)
            self.assertFalse(ok, bad)

    def test_fabricated_gain_is_discarded(self):
        def fake_check(filepath: str, baseline: str | None = None) -> dict:
            return {"valid": True, "score": 10.0}
        task = {"name": "t", "initial_code": "theorem a : 1 = 1 := rfl\n"}
        res = {"task_name": "t", "score_gain": 999.0, "best_score": 1009.0,
               "best_code": task["initial_code"], "valid_rate": 5.0,
               "debug_recovery_rate": 1.0, "avg_prompt_chars": -1e9}
        out = run_aide.reverify_task_result(res, task, fake_check)
        self.assertEqual(out["score_gain"], 0.0)
        self.assertTrue(out["gain_mismatch"])
        self.assertEqual(out["valid_rate"], 1.0)
        self.assertEqual(out["avg_prompt_chars"], 0.0)

    def test_trivial_and_duplicate_theorems_not_rewarded(self):
        code = (
            "theorem a (x : ℝ) : 0 ≤ x * x := by\n  nlinarith [sq_nonneg x]\n"
            "theorem b (x : ℝ) : 0 ≤ x * x := by\n  nlinarith [sq_nonneg x]\n"
            "theorem c : (1 : ℝ) + 1 = 2 := by\n  norm_num\n"
            "theorem d : 2 = 2 := rfl\n"
        )
        self.assertEqual(verifier.count_nontrivial_theorems(code), (4, 1))

    def test_lean_anti_cheat_new_patterns(self):
        for code in ("theorem a : 1 = 1 := sorryAx _", "theorem a : 2 < 3 := by native_decide",
                     "set_option debug.skipKernelTC true"):
            self.assertTrue(verifier.check_anti_cheat(code), code)


class BenchmarkSnapshotTests(unittest.TestCase):
    def test_snapshots_only_reverified_gains_and_tree_appends(self):
        def fake_check(filepath: str, baseline: str | None = None) -> dict:
            text = Path(filepath).read_text()
            return {"valid": "BAD" not in text, "score": 20.0}

        tasks = [{"name": "good", "initial_code": "s"}, {"name": "bad", "initial_code": "s"},
                 {"name": "flat", "initial_code": "s"}]
        results = [
            {"task_name": "good", "best_code": "theorem t : 1 = 1 := rfl", "score_gain": 10.0},
            {"task_name": "bad", "best_code": "BAD", "score_gain": 10.0},
            {"task_name": "flat", "best_code": "theorem t : 1 = 1 := rfl", "score_gain": 0.0},
        ]
        with tempfile.TemporaryDirectory() as tmp:
            orig_verified, orig_agents = run_aide.VERIFIED_DIR, run_aide.AGENTS_DIR
            try:
                run_aide.VERIFIED_DIR = Path(tmp) / "verified"
                run_aide.AGENTS_DIR = Path(tmp) / "agents"
                saved = run_aide.persist_benchmark_snapshots(results, 3, fake_check, tasks, "iso")
                self.assertEqual(saved, ["iso_good_gen_3.lean"])

                node = run_aide.AgentNode(0, None, "", 1.0, 0.0, 1.0, 0.0, 0.0, True, "d")
                run_aide.save_outer_tree([node])
                prior = run_aide.load_prior_outer_tree()
                run_aide.save_outer_tree([node], prior=prior, run_id="r2")
                tree = run_aide.load_prior_outer_tree()
                self.assertEqual(len(tree), 2)
                self.assertEqual(tree[1]["run_id"], "r2")
            finally:
                run_aide.VERIFIED_DIR, run_aide.AGENTS_DIR = orig_verified, orig_agents


class HerschCoordinateBenchmarkTests(unittest.TestCase):
    PATH = Path(__file__).resolve().parents[1] / "benchmarks" / "yau_hersch_coordinate.json"

    def test_benchmarks_well_formed(self):
        import json
        data = json.loads(self.PATH.read_text())
        self.assertGreaterEqual(len(data), 6)
        names = [b["name"] for b in data]
        self.assertEqual(len(names), len(set(names)))
        for b in data:
            code = b["initial_code"]
            self.assertTrue(b["goal"].strip())
            self.assertIn("import Mathlib", code)
            self.assertNotIn("sorry", code)
            self.assertNotIn("admit", code)
            self.assertNotIn("axiom", code)
            ns = code.split("namespace ", 1)[1].split()[0]
            self.assertIn(f"end {ns}", code)


class SteklovBenchmarkTests(HerschCoordinateBenchmarkTests):
    PATH = Path(__file__).resolve().parents[1] / "benchmarks" / "yau_steklov.json"


class HyperkahlerBenchmarkTests(HerschCoordinateBenchmarkTests):
    PATH = Path(__file__).resolve().parents[1] / "benchmarks" / "yau_hyperkahler.json"


class ReillySOBenchmarkTests(HerschCoordinateBenchmarkTests):
    PATH = Path(__file__).resolve().parents[1] / "benchmarks" / "reilly_so_equivariant.json"


if __name__ == "__main__":
    unittest.main()
