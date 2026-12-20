module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-!
# Tropical / Berkovich skeleta of degenerating minimal surfaces

We model the Berkovich skeleton of a degenerating family `Σ_t` as a finite metric graph
`Γ = (V, E, ℓ)` whose edges carry positive lengths, positive weights `w_e` and primitive
directions `u_e` in a real vector space `W`, subject to tropical zero-tension balancing

`∑_{e out of v} w_e • u_e - ∑_{e into v} w_e • u_e = 0` at every vertex `v`.

## What is proved here (unconditionally)

* `cut_flux_zero`: balancing propagates from vertices to every vertex set `S`: the weighted
  directions of the edges crossing the boundary of `S` sum to zero.
* `no_single_edge_neck`: hence a balanced graph never has a cut consisting of one edge. A
  dumbbell (two blobs joined by a single thin neck) is not balanced.
* `two_level_energy`: for a test function equal to `a` on `S` and `b` off `S`, the Kirchhoff
  energy is `(a - b)² · (cut weight)`. With a single neck of weight `w`, this tends to `0`
  as `w → 0`: the Cheeger neck-collapse mechanism that balancing rules out.
* `kbip_quantum_lambda1`: on an equilateral quantum graph with edge length `ℓ`, the
  von Below transfer of the normalised combinatorial eigenvalue `μ = 1` (the first
  nonzero one for `K_{2,m+1}`) is `π² / (4 ℓ²)`.
* `tropical_scale_locks_n`: that eigenvalue equals `n` exactly when `ℓ = π / (2 √n)`.

## What is assumed (explicit structure fields, not proved)

`TropicalDegeneration` records, as hypotheses, (i) the von Below / Kirchhoff transfer
for the skeleton, (ii) spectral convergence `λ₁(Σ_t) → λ₁(Γ)` under the degeneration, and
(iii) the Choi–Wang lower bound and the coordinate-function upper bound. The theorem
`tropical_skeleton_closes_yau_gap` is therefore **conditional**: it shows the conclusion
`lim λ₁(Σ_t) = n` follows from those inputs. It does not prove Yau's conjecture, which
remains open.
-/

@[expose] public section

namespace YauFirstEigenvalue.Tropical

open Finset

/-- A finite metric graph with weighted, directed edges valued in a real vector space `W`. -/
structure MetricGraph (W : Type*) [AddCommGroup W] [Module ℝ W] where
  nV : ℕ
  nE : ℕ
  src : Fin nE → Fin nV
  tgt : Fin nE → Fin nV
  len : Fin nE → ℝ
  weight : Fin nE → ℝ
  dir : Fin nE → W
  len_pos : ∀ e, 0 < len e
  weight_pos : ∀ e, 0 < weight e
  dir_ne : ∀ e, dir e ≠ 0

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- Net weighted direction leaving vertex `v` (outgoing minus incoming). -/
def MetricGraph.tension (G : MetricGraph W) (v : Fin G.nV) : W :=
  ∑ e, ((if G.src e = v then G.weight e • G.dir e else 0) -
        (if G.tgt e = v then G.weight e • G.dir e else 0))

/-- Tropical zero-tension balancing at every vertex. -/
def MetricGraph.Balanced (G : MetricGraph W) : Prop :=
  ∀ v, G.tension v = 0

/-- Signed crossing indicator of edge `e` for the vertex set `S`. -/
def MetricGraph.crossing (G : MetricGraph W) (S : Finset (Fin G.nV)) (e : Fin G.nE) : W :=
  (if G.src e ∈ S then G.weight e • G.dir e else 0) -
    (if G.tgt e ∈ S then G.weight e • G.dir e else 0)

/-- Summing vertex tensions over `S` leaves only the edges crossing `∂S`. -/
theorem sum_tension_eq (G : MetricGraph W) (S : Finset (Fin G.nV)) :
    ∑ v ∈ S, G.tension v = ∑ e, G.crossing S e := by
  unfold MetricGraph.tension MetricGraph.crossing
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]

/-- An edge with both ends in `S` or both ends outside `S` does not cross. -/
theorem crossing_eq_zero_of_not_cut (G : MetricGraph W) (S : Finset (Fin G.nV))
    (e : Fin G.nE) (h : (G.src e ∈ S ↔ G.tgt e ∈ S)) : G.crossing S e = 0 := by
  unfold MetricGraph.crossing
  by_cases hs : G.src e ∈ S
  · simp [hs, h.mp hs]
  · have ht : G.tgt e ∉ S := fun ht => hs (h.mpr ht)
    simp [hs, ht]

/-- **Cut flux.** In a balanced graph the crossing fluxes of every vertex set cancel. -/
theorem cut_flux_zero (G : MetricGraph W) (hG : G.Balanced) (S : Finset (Fin G.nV)) :
    ∑ e, G.crossing S e = 0 := by
  rw [← sum_tension_eq]
  exact Finset.sum_eq_zero fun v _ => hG v

/-- **No single-edge neck.** A balanced graph has no vertex set whose boundary is a single
edge: a dumbbell with one neck edge cannot be a tropical skeleton. -/
theorem no_single_edge_neck (G : MetricGraph W) (hG : G.Balanced) (S : Finset (Fin G.nV))
    (e₀ : Fin G.nE) (hcut : ¬ (G.src e₀ ∈ S ↔ G.tgt e₀ ∈ S))
    (honly : ∀ e, e ≠ e₀ → (G.src e ∈ S ↔ G.tgt e ∈ S)) : False := by
  have hsum := cut_flux_zero G hG S
  rw [Finset.sum_eq_single e₀ (fun e _ he => crossing_eq_zero_of_not_cut G S e (honly e he))
    (fun h => absurd (Finset.mem_univ e₀) h)] at hsum
  have hw := G.weight_pos e₀
  have hne : G.weight e₀ • G.dir e₀ ≠ 0 := smul_ne_zero hw.ne' (G.dir_ne e₀)
  unfold MetricGraph.crossing at hsum
  by_cases hs : G.src e₀ ∈ S
  · have ht : G.tgt e₀ ∉ S := fun ht => hcut ⟨fun _ => ht, fun _ => hs⟩
    simp only [hs, ht, ite_true, ite_false, sub_zero] at hsum
    exact hne hsum
  · have ht : G.tgt e₀ ∈ S := by
      by_contra ht
      exact hcut ⟨fun h => absurd h hs, fun h => absurd h ht⟩
    simp only [hs, ht, ite_true, ite_false, zero_sub, neg_eq_zero] at hsum
    exact hne hsum

/-- Kirchhoff energy `∑_e w_e (f(src e) - f(tgt e))²` of a vertex function. -/
def MetricGraph.energy (G : MetricGraph W) (f : Fin G.nV → ℝ) : ℝ :=
  ∑ e, G.weight e * (f (G.src e) - f (G.tgt e)) ^ 2

/-- Total weight of the edges crossing `∂S`. -/
noncomputable def MetricGraph.cutWeight (G : MetricGraph W) (S : Finset (Fin G.nV)) : ℝ :=
  ∑ e, if (G.src e ∈ S ↔ G.tgt e ∈ S) then 0 else G.weight e

/-- **Two-level energy.** A test function equal to `a` on `S` and `b` off `S` has energy
`(a - b)² · cutWeight S`: the Rayleigh numerator only sees the neck. -/
theorem two_level_energy (G : MetricGraph W) (S : Finset (Fin G.nV)) (a b : ℝ) :
    G.energy (fun v => if v ∈ S then a else b) = (a - b) ^ 2 * G.cutWeight S := by
  unfold MetricGraph.energy MetricGraph.cutWeight
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hs : G.src e ∈ S <;> by_cases ht : G.tgt e ∈ S <;> simp [hs, ht] <;> ring

/-- Single-neck dumbbell: if only `e₀` crosses `∂S`, the two-level energy is
`(a - b)² w_{e₀}`, which tends to `0` with the neck weight (Cheeger collapse). -/
theorem dumbbell_energy (G : MetricGraph W) (S : Finset (Fin G.nV)) (a b : ℝ)
    (e₀ : Fin G.nE) (hcut : ¬ (G.src e₀ ∈ S ↔ G.tgt e₀ ∈ S))
    (honly : ∀ e, e ≠ e₀ → (G.src e ∈ S ↔ G.tgt e ∈ S)) :
    G.energy (fun v => if v ∈ S then a else b) = (a - b) ^ 2 * G.weight e₀ := by
  rw [two_level_energy]
  congr 1
  unfold MetricGraph.cutWeight
  rw [Finset.sum_eq_single e₀ (fun e _ he => by simp [honly e he])
    (fun h => absurd (Finset.mem_univ e₀) h)]
  simp [hcut]

/-- von Below transfer: a normalised combinatorial eigenvalue `μ ∈ [0, 2]` of an
equilateral graph with edge length `ℓ` gives the quantum-graph eigenvalue
`(arccos (1 - μ))² / ℓ²` (non-Dirichlet branch). -/
noncomputable def quantumEigenvalue (ℓ μ : ℝ) : ℝ :=
  Real.arccos (1 - μ) ^ 2 / ℓ ^ 2

/-- For `K_{2,m+1}` the first nonzero normalised eigenvalue is `μ = 1`, giving
`λ₁(Γ) = π² / (4 ℓ²)`. -/
theorem kbip_quantum_lambda1 (ℓ : ℝ) :
    quantumEigenvalue ℓ 1 = Real.pi ^ 2 / (4 * ℓ ^ 2) := by
  unfold quantumEigenvalue
  rw [sub_self, Real.arccos_zero]
  ring

/-- **Scale locking.** The bipartite skeleton eigenvalue is `n` iff the common edge length is
`π / (2 √n)`. The value of `λ₁(Γ)` is a normalisation of `ℓ`, not a free spectral fact. -/
theorem tropical_scale_locks_n (n : ℝ) (hn : 0 < n) :
    quantumEigenvalue (Real.pi / (2 * Real.sqrt n)) 1 = n := by
  rw [kbip_quantum_lambda1]
  have hs : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn.le
  have hsp : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [div_pow, mul_pow, hs]
  field_simp
  ring

/-- A degenerating family of minimal surfaces `Σ_t → Γ` in `S^{n+1}`, recording the
analytic inputs as hypotheses. -/
structure TropicalDegeneration where
  n : ℝ
  n_pos : 0 < n
  /-- `λ₁(Σ_t)` along the degeneration parameter. -/
  lam : ℕ → ℝ
  /-- First nonzero eigenvalue of the (rescaled) skeleton. -/
  lamGraph : ℝ
  /-- Hypothesis: spectral convergence of `Σ_t` to its Berkovich skeleton. -/
  converges : Filter.Tendsto lam Filter.atTop (nhds lamGraph)
  /-- Hypothesis: Choi–Wang lower bound along the family. -/
  choi_wang : ∀ t, n / 2 ≤ lam t
  /-- Coordinate functions: the upper bound `λ₁ ≤ n` along the family. -/
  coord_upper : ∀ t, lam t ≤ n

/-- The limit of the family stays inside the Choi–Wang/coordinate sandwich `[n/2, n]`. -/
theorem limit_in_sandwich (D : TropicalDegeneration) :
    D.n / 2 ≤ D.lamGraph ∧ D.lamGraph ≤ D.n :=
  ⟨ge_of_tendsto D.converges (Filter.Eventually.of_forall D.choi_wang),
   le_of_tendsto D.converges (Filter.Eventually.of_forall D.coord_upper)⟩

/-- **Tropical cable-graph sandwich (conditional).** If the skeleton is the balanced
equilateral bipartite graph at the scale `π / (2 √n)`, then `λ₁(Σ_t) → n`.
The spectral convergence is a hypothesis of `TropicalDegeneration`. -/
theorem tropical_skeleton_closes_yau_gap (D : TropicalDegeneration)
    (hskel : D.lamGraph = quantumEigenvalue (Real.pi / (2 * Real.sqrt D.n)) 1) :
    Filter.Tendsto D.lam Filter.atTop (nhds D.n) := by
  have h := D.converges
  rwa [hskel, tropical_scale_locks_n D.n D.n_pos] at h

end YauFirstEigenvalue.Tropical

end
