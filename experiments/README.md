# Experiments

Numerical attacks on Yau's conjecture (`run_*.py`, `*_attack.py`, sweeps) and long-run drivers
(`*.sh`). Run them **from the repository root**, e.g.

```bash
python3 experiments/run_lawson_dec_attack.py
```

Outputs land in `results/` and `benchmarks/`; figures land in `visuals/`. The core numerics
behind the README milestones (meshes, SDP, figure generation) live in [`numerics/`](../numerics).
