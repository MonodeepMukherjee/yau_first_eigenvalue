# Neuro-Symbolic Prover Protocol (Yau's First Eigenvalue Conjecture)

## Mandatory Compiler-in-the-Loop Rule
After EVERY edit to any `.lean` file, you MUST run:
`python3 scripts/verify_and_log.py <ModuleName> <FilePath> claude-app`
(For example: `python3 scripts/verify_and_log.py YauFirstEigenvalue.CliffordSpectrum YauFirstEigenvalue/CliffordSpectrum.lean claude-app`)

Do NOT stop until the script prints `[PASS]` with zero errors and zero `sorry` warnings.

## Strict Formalization Rules
1. Keep the `module` keyword at the top and wrap declarations in `@[expose] public section`.
2. NEVER introduce `axiom` or `admit`. Unproved classical inputs (Reilly, Stokes, Frankel, …)
   are named hypotheses or structure fields, so every theorem shows what it depends on.
3. Keep every line under 100 characters to pass Mathlib style linters.
4. Decompose hard differential-geometry steps into small, reusable helper lemmas.
5. A headline result goes into `verify/Headline.lean`, restated with all hypotheses, and
   `bash scripts/verify_headline.sh` must print `[PASS]`.

## Scope
- `YauFirstEigenvalue/` is the core library, built in CI. Speculative routes belong in
  `experimental/` (not built) until they discharge a hypothesis rather than restate the gap.
- In Lean scratch files import specific Mathlib modules, never `import Mathlib`.
