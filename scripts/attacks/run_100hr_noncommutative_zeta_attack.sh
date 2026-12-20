#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 MKL_NUM_THREADS=2 VECLIB_MAXIMUM_THREADS=4

END_TIME=$(( $(date +%s) + 360000 ))
ITERATION=1
mkdir -p logs

while [ "$(date +%s)" -lt "$END_TIME" ]; do
  echo "=== [$(date)] Iteration $ITERATION ===" | tee -a logs/zeta_attack.log

  claude -p --dangerously-skip-permissions "
You are executing Iteration $ITERATION of a long autonomous research, Lean 4 formalization, numerics
and visualization sprint on the repo https://github.com/MonodeepMukherjee/yau_first_eigenvalue
(Yau's First Eigenvalue Conjecture: lambda_1(Sigma) = n for closed embedded minimal hypersurfaces
Sigma^n in S^{n+1}). The conjecture is OPEN: never claim to prove it. Any 'gap-closing' theorem must
state the needed analytic input as an explicit hypothesis, and README text must say so.

### CURRENT STATE CHECK
Inspect git log -n 5, git status, YauFirstEigenvalue.lean, and YauFirstEigenvalue/, numerics/,
benchmarks/, visuals/. If the ZetaNoncommutative modules, numerics, and figures below already exist
and build, do NOT rewrite them: extend with a genuinely new lemma, test case, or refinement instead.

### MATH: SPECTRAL ZETA DETERMINANTS & CONNES DIRAC TRIPLE ON [n/2, n]
1. YauFirstEigenvalue/ZetaNoncommutative/SpectralZetaDeterminant.lean: spectral zeta
   zeta(s)=sum lambda_k^{-s}, Mellin-heat identity (as hypothesis), excess
   delta(s)=lambda_1^{-s}-n^{-s}>0 for lambda_1<n, log det' shift log(n/lambda_1);
   conditional rigidity zeta_determinant_yau_rigidity under explicit bounds.
2. YauFirstEigenvalue/ZetaNoncommutative/ConnesDiracTriple.lean: algebraic spectral triple,
   [D,x_a]=c(grad x_a), sum_a |grad^T x_a|^2 = n, Lichnerowicz D^2=nabla*nabla+R/4,
   Gauss R=n(n-1)-|A|^2; conditional connes_commutator_closes_yau_gap. Do not duplicate
   BarHijaziSpincDirac.lean.
3. ZERO sorry/axiom/admit; analytic facts are structure fields or hypotheses. Lines <= 100 chars.
   Run lake build after each edit.

### NUMERICS (<= 2 workers)
numerics/spectral_zeta_noncommutative_attack.py: truncated+asymptotic zeta(s), s in
{0.5,1,1.5,2,3}, log det', commutator norms for Clifford S^k x S^{n-k} (n=2..10), Lawson xi_{m,k}
(g=1..15), Cartan-Munzner (g=3,4,6) where spectra are available; clearly mark approximations.
Outputs: benchmarks/spectral_zeta_noncommutative_results.jsonl,
benchmarks/spectral_zeta_aide2_tasks.json, results/spectral_zeta_noncommutative_summary.md.

### 4K FIGURES (3840x2160, 300 DPI)
numerics/plot_spectral_zeta_noncommutative_4k.py ->
visuals/spectral_zeta_determinant_landscape_4k.png (4 panels: zeta curves, log det' vs genus,
commutator energy vs lambda_k, heat remainder/anomaly) and
visuals/connes_dirac_torsion_minimal_3d_4k.png; copy to docs/figures/.

### CHECKPOINT (NO PUSH)
1. YauFirstEigenvalue.lean imports new modules; lake build passes, 0 sorry/axiom.
2. README: concise factual summary separating proved Lean theorems, hypotheses, and numerics.
3. python3 -m unittest tests.test_aide2
4. Only if build and tests pass: git add the specific files you changed (not git add .) and
   git commit -m \"feat(zeta-ncg): iteration $ITERATION spectral zeta and Connes Dirac\".
   Do NOT git push. If build/tests fail, leave changes uncommitted and describe the failure.
" 2>&1 | tee -a logs/zeta_attack.log || true

  ITERATION=$((ITERATION + 1))
  sleep 10
done
