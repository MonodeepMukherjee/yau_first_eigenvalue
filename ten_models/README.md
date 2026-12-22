# Ten geometric models for Yau's first eigenvalue conjecture

Yau's conjecture says λ₁(Σ) = n for every closed embedded minimal hypersurface Σⁿ ⊂ Sⁿ⁺¹.
Each model here replaces the full problem by a geometric setting that can be solved or computed,
and asks one question: *what stops an eigenvalue from falling below n?*

**None of this proves the conjecture.** Each section says what is proved on paper, what is only
numerical, and where the model stops. Paper proofs here are short and complete up to the standard
facts they cite, but they are not kernel-checked and not refereed.

Run any model from this folder with `python3 mXX_name.py` (add `--plot` to redraw from the stored
data). Data is in [`data/`](data), figures in [`figures/`](figures). Tests:
`python3 -m pytest tests/test_ten_models.py`.

## 1 · Polytope nets: Yau's bound is the Alexandrov–Fenchel inequality

![Polytope nets](figures/m01_polytope_nets.png)

**Model.** Replace Σ by a *polyhedral* minimal hypersurface X ⊂ Sⁿ⁺¹: finitely many totally
geodesic convex pieces Xᵢ with weights wᵢ > 0, balanced along every codimension-one face. For
n = 1 these are weighted geodesic nets on S²; for n = 2 they include the soap-film skeleta of the
regular 4-polytopes. Functions are continuous across the junctions.

**Theorem.** λ₁(X) = n.

*Proof.* The cone over X is a balanced codimension-one fan with positive weights, so it is the
codimension-one skeleton of the normal fan of a convex polytope P ⊂ Rⁿ⁺², and wᵢ is the length of
the edge of P dual to Xᵢ. Hence ∇²h_P + h_P g = Σ wᵢ νᵢ⊗νᵢ dXᵢ on Sⁿ⁺¹. For f ∈ C²(Sⁿ⁺¹) the mixed
volume with n−1 copies of the unit ball B is then
V(f, f, B[n−1], P) = c Σ wᵢ ∫_{Xᵢ} f (Δf + n f), with c > 0. Integrate by parts on each piece. The
boundary terms add up to f⟨∇f, Σ wᵢηᵢ⟩, which vanishes by balancing, so
V(f, f, B[n−1], P) = −c Q(f), where Q(f) = Σ wᵢ ∫ |∇f|² − n f². If Σ wᵢ ∫ f = 0 then
V(f, B, B[n−1], P) = 0, and the Alexandrov–Fenchel inequality
V(f, B, …)² ≥ V(f, f, …) V(B, B, …) gives Q(f) ≥ 0. Linear functions give equality. ∎

**Numbers.** For n = 1, all 2,000 random nets have λ₁ = 1 to within 10⁻¹⁴, with exactly one
eigenvalue below 1. Scrambling the weights of the same graphs breaks the balance, and λ₁ drops below 1
in all 2,000 cases. For n = 2, finite elements give λ₁ = 2 with multiplicity 4 on the skeleta of
all six regular 4-polytopes, and λ₁ within 0.013 of 2 on 40 random ones.

**What it says about Yau.** The sharp constant n already holds in the singular, piecewise flat
world, for a convexity reason. What is missing for a smooth Σ is curvature: Alexandrov–Fenchel only
reaches stress tensors (tr H)g − H with H = ∇²h + hg for a single function h, and H = ν⊗ν dΣ has
that form only when Σ is a great sphere.

**Related work.** The n = 1 vertex matrix is of the type Izmestiev builds from the Hessian of the
volume ([arXiv:0704.0349](https://arxiv.org/abs/0704.0349)). I did not find the spectral statement
above in a short search, which is not evidence that it is new.
