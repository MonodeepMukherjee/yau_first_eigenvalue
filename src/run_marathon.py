import os, time, subprocess
from pathlib import Path
from google import genai
from google.genai import types
from google.genai.errors import APIError
from verifier import check_lean

client = genai.Client(api_key=os.environ["GEMINI_API_KEY"])

def ask_hydrogen(prompt: str, thinking: str = "medium", max_retries: int = 6) -> str:
    for attempt in range(1, max_retries + 1):
        try:
            res = client.models.generate_content(
                model="gemini-4-hydrogen",
                contents=prompt,
                config=types.GenerateContentConfig(
                    thinking_config=types.ThinkingConfig(thinking_level=thinking),
                    temperature=0.7,
                ),
            )
            text = res.text.strip()
            if "```lean" in text:
                text = text.split("```lean")[1].split("```")[0].strip()
            elif "```" in text:
                text = text.split("```")[1].split("```")[0].strip()
            return text
        except APIError as e:
            if e.code in (429, 500, 502, 503, 504) and attempt < max_retries:
                time.sleep(min(90, 5 * (2 ** (attempt - 1))))
            else:
                raise

def git_sync(step: int, score: float):
    subprocess.run(["git", "add", "YauFirstEigenvalue.lean", "plans/verified/"], check=False)
    subprocess.run(["git", "commit", "-m", f"Marathon step {step}: verified score {score}"], check=False)
    subprocess.run(["git", "push", "origin", "main"], check=False)

def run_marathon(hours: float = 20.0, max_calls: int = 1000, sleep_sec: int = 45):
    end_time = time.time() + hours * 3600
    best_code = Path("YauFirstEigenvalue.lean").read_text()
    best_score = check_lean("YauFirstEigenvalue.lean")["score"]
    recent_errors = []

    print(f"Starting {hours}h marathon | Max calls: {max_calls} | Start score: {best_score}")

    for step in range(1, max_calls + 1):
        if time.time() >= end_time:
            print("20-hour window reached. Stopping cleanly.")
            break

        # Use 'high' thinking only every 5th step to conserve quota
        thinking = "high" if step % 5 == 0 else "medium"
        err_note = f"\nAvoid these recent Lean errors:\n- " + "\n- ".join(recent_errors) if recent_errors else ""

        prompt = f"""You are a Lean 4 prover advancing Yau's Conjecture (λ₁(Σ) = n for minimal hypersurfaces Σ^n ⊂ S^(n+1)).
Keep all existing proved theorems intact and add ONE new proved theorem (Rayleigh quotient, Bochner identity, or Clifford torus bound).
No sorry, admit, or axiom. Output ONLY valid Lean 4 code.{err_note}

Current Lean 4 file:
{best_code}"""

        candidate = ask_hydrogen(prompt, thinking=thinking)
        Path("candidate.lean").write_text(candidate)
        result = check_lean("candidate.lean")

        print(f"[{time.strftime('%H:%M:%S')}] Step {step}/{max_calls} ({thinking}) | Valid: {result['valid']} | Score: {result['score']}")
        if result["valid"] and result["score"] > best_score:
            best_code = candidate
            best_score = result["score"]
            Path("YauFirstEigenvalue.lean").write_text(best_code)
            Path(f"plans/verified/step_{step}_score_{int(best_score)}.lean").write_text(best_code)
            git_sync(step, best_score)
            print(f"  --> NEW BEST ({best_score}) committed & pushed!")
        else:
            recent_errors = (result["errors"] + recent_errors)[:3]

        time.sleep(sleep_sec)

if __name__ == "__main__":
    run_marathon(hours=20.0, max_calls=1000, sleep_sec=45)
