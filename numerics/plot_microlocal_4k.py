"""4K figure for the Clifford-torus microlocal covariance ratio."""
import json
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

rows = [json.loads(x) for x in open("benchmarks/microlocal_quantum_chaos_results.jsonl")]
lam = [r["lam"] for r in rows]
fig, ax = plt.subplots(1, 2, figsize=(12.8, 7.2), dpi=300)
ax[0].plot(lam, [r["pos"] for r in rows], "o", label="Σ⟨u, xₐ²u⟩")
ax[0].plot(lam, [r["grad_over_lam"] for r in rows], "s", label="(1/λ)Σ⟨∇xₐ·∇u⟩²")
ax[0].plot(lam, [r["R_micro"] for r in rows], "^", label="R_micro")
ax[0].axvline(2, ls="--", c="gray")
ax[0].set(xlabel="λ_k", ylabel="value", title="A. R_micro ≡ 2 (no transition at λ = n = 2)")
ax[0].legend()
ax[1].plot(lam, [abs(r["qe_dev"]) for r in rows], "o")
ax[1].set(xlabel="λ_k", ylabel="|⟨cos²θ₁ u,u⟩ − mean|",
          title="B. QE deviation, Clifford torus (integrable)")
fig.tight_layout()
for out in ("visuals/microlocal_phase_space_scarring_4k.png",
            "docs/figures/microlocal_phase_space_scarring_4k.png"):
    fig.savefig(out)
