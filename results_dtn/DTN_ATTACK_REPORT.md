# Dirichlet-to-Neumann attack on Yau's first eigenvalue conjecture

**Status: the conjecture is not proved here.** The attack yields a sharp inequality in the ambient
sphere that is the exact analogue of the conjecture for a Dirichlet-to-Neumann (DtN) operator. The
step from there back to λ₁(Σ) is open.

## 1. The operator

Σⁿ ⊂ Sⁿ⁺¹ closed, embedded, minimal, not a great sphere. For u on Σ solve −Δf = (n+1)f on both
sides with f = u on Σ, and let Mu be the sum of the outward normal derivatives. Both Dirichlet
problems are uniquely solvable because Reilly (1977) gives first Dirichlet eigenvalue > n+1. Then

    ⟨Mu, u⟩ = min { E(F) : F = u on Σ },   E(F) = ∫|∇F|² − (n+1)∫F²  over Sⁿ⁺¹.

* The coordinates extend smoothly, so M xᵢ = 0, and these are the whole kernel.
* E has one negative direction on the sphere (constants), so M has exactly one.

Yau's conjecture, with multiplicity n+2, says the same two things about −Δ_Σ − n.

## 2. The bulk inequality

> If ∫_Σ F = 0 then ∫|∇F|² ≥ (n+1) ∫F² on Sⁿ⁺¹. Equivalently, M ≥ 0 on mean-zero functions.

Proof.
1. Since ∫_Σ xᵢ = 0, there is f with −Δf − (n+1)f = δ_Σ (unit normal jump), so E(f, v) = ∫_Σ v.
2. Add Reilly's formula on both sides: the A-terms cancel, H = 0, and the mixed term is
   ∫_Σ 1·Δu = 0. What is left is **n E(f,f) = −∫|∇²f + f g|² ≤ 0**.
3. Integrating the equation, (n+1)∫f = −|Σ| ≠ 0. E is nonnegative on functions with mean zero over
   the sphere. If ∫_Σ v = 0 then E(f,v) = 0, and E(v,v) < 0 would give a function
   (∫v) f − (∫f) v of mean zero over the sphere with E < 0, a contradiction.

I have not found this inequality in the literature, but I did not search systematically.

**Lean** (`YauFirstEigenvalue/Inequalities/ResonantDtN.lean`, standard axioms only):
`unit_jump_energy_nonpos` (step 2), `nonneg_on_ker` (step 3), `bulk_poincare` (the inequality) and
`le_eigenvalue_of_bulk_comparison`. Named hypotheses: the sphere's first eigenvalue, existence of f
and its two-sided Reilly formula. The kernel and index statements of §1 are argued here, not in Lean.

## 3. From the bulk to Σ

* **Equivalent form.** Let c* = inf (∫|∇u|² − n∫u²)/⟨Mu,u⟩ over mean-zero u orthogonal to the xᵢ.
  Then c* > 0 is equivalent to λ₁ = n with only coordinate eigenfunctions. This restates the
  conjecture; its use is that any extension F of u bounds ⟨Mu,u⟩ from above.
* **Tried and failed:** −Δ_Σ − n ≥ c M on *all* functions, constants included. A valid c exists only
  on the Clifford torus (0.46 ≤ c ≤ 0.73) among the 24 surfaces where M is defined.

## 4. Numerics (n = 2)

| Surface | ⟨M⁻¹1,1⟩/∣Σ∣ layer | same, harmonics | neg. eig. of M | bulk min | c* |
| :-- | --: | --: | :-: | --: | --: |
| ξ₁,₁ Clifford | −0.228 | −0.226 | 1 | 3.000 | 0.732 |
| ξ₁,₂ | −0.260 | −0.259 | 1 | 3.000 | 0.379 |
| ξ₂,₂ | −0.381 | −0.380 | 1 | 3.000 | 0.757 |
| ξ₃,₃ | −0.520 | −0.517 | 1 | 3.000 | 0.709 |
| ξ₁,₉ | −0.255 | −0.242 | 1 | 3.000 | 0.088 |
| ξ₁,₁₉ | −0.250 | −0.231 | 1 | 3.000 | 0.048 |
| τ₃,₁ immersed | −0.565 | −0.564 | 1 | 3.000 | **−0.135** |
| τ₅,₃ immersed | −1.220 | −1.219 | 1 | 3.000 | **−0.162** |

"Bulk min" is min ∫|∇F|²/∫F² under ∫_Σ F = 0, computed from spherical harmonics alone. The great
sphere is the borderline case (exact value of the first column is 0; computed bulk min 2.993).

1. The inequality is numerically sharp on every minimal surface. Non-minimal round spheres violate
   it (radius 1.05: 1.96), so minimality is really used.
2. **It cannot prove Yau's conjecture by itself.** It also holds numerically on the immersed tori,
   where λ₁ < 2. Embeddedness has to enter in the comparison step, and there c* does change sign.
3. c* > 0 on all embedded surfaces, but it falls towards 0 along ξ₁,ₖ, so there is no positive
   constant that works for all Σ.

The two computations of the first quantity differ by about 1% where the mesh is well resolved and up
to 8% on the long ξ₁,ₖ, whose coarse meshes limit the harmonic sum. Nothing here has rigorous bounds.

![spectra](../visuals_dtn/dtn_spectra_and_criteria.png)
![modes](../visuals_dtn/dtn_modes_3d.png)
![potential](../visuals_dtn/unit_jump_potential.png)

## 5. Next step

For an eigenfunction u with λ < n, the bulk inequality bounds every extension F of u from below. An
extension built from the normal exponential map with E(F) ≤ C(λ − n)∫u², C > 0, would finish the
proof. The hard part is the cut locus of Σ, which is also where embeddedness enters.

## Reproduce

```bash
python3 numerics/hessian_resonance.py
```
```bash
python3 numerics/resonant_dtn.py && python3 numerics/plot_resonant_dtn.py
```
