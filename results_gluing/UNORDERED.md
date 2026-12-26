# Sheets out of order: immersed minimal surfaces that break the bound

**Status.** This is not a counterexample to Yau's conjecture: these surfaces cross themselves, and the conjecture is about embedded ones.
Immersed minimal surfaces with λ₁ < 2 were known before, for example most of Lawson's tori τ<sub>m,k</sub>. The point here is a
controlled experiment: the same ingredients as in the embedded stacks, only the order of the sheets is lost. Everything
about the surfaces is **[numerics]**: computed, not certified, and their existence is not proved.

![Surface](../visuals_gluing/previews/13_unordered_surface.jpg)

## Construction

[STACKS.md](STACKS.md) shows in a limit model that ordered balanced sheets keep λ₁ = 2, and that heights 1, −2, 1 allow the
eigenvalue 4/3. Here is a surface behind that example.

* Sheets A and B lie on one side of the Clifford torus, sheet C on the other.
* A is joined to C by k<sub>a</sub> × k<sub>b</sub> necks. B is joined to C by as many, placed half-way between them.
* A reflection of S³ exchanges A and B. So they have the same height, and they cross. C carries twice as many necks, so
  balance puts it twice as far from the torus, on the other side.

By symmetry, one piece with a quarter of a neck suffices. It meets six great spheres at right angles. Newton's method solves the
minimal surface equation on it, and reflections close it up. The genus is 2k<sub>a</sub>k<sub>b</sub> + 1.

## Result

![Eigenvalues](../visuals_gluing/previews/12_unordered.jpg)

| k<sub>a</sub> × k<sub>b</sub> | genus | median heights A, C | λ₁ computed | λ₁ from matching alone |
| :-: | :-: | :-: | :-: | :-: |
| 3 × 4 | 25 | 0.128, −0.285 | **0.900** | 1.153 |
| 3 × 5 | 31 | 0.093, −0.219 | **0.940** | 1.114 |
| 3 × 6 | 37 | 0.067, −0.173 | **0.970** | 1.102 |
| 4 × 6 | 49 | 0.038, −0.090 | **1.146** | 1.193 |
| 4 × 8 | 65 | 0.016, −0.042 | **1.163** | 1.182 |
| 5 × 8 | 81 | 0.007, −0.017 | **1.228** | 1.234 |
| 5 × 10 | 101 | 0.002, −0.006 | **1.232** | 1.230 |

* **The first eigenfunction is the predicted one**: its averages on A, C, B are proportional to 1, 0, −1.
* **An independent check.** The last column does not use the surface. It solves the matching condition at the necks with Green's
  function of the torus. It must fail for few, thick necks and does agree for many, thin ones. It tends to 4/3 like
  1/(k<sub>a</sub>k<sub>b</sub>), so 4/3 is still some way off at genus 101.
* **Mesh.** For 3 × 5, λ₁ is 0.9399, 0.9399, 0.9400, 0.9400 on four meshes, from 14 to 56 rays per right angle. The coordinates
  give 2.0001 – 2.0002 on the finest. Fine meshes need the coarse solution as a start; without it Newton's method can fail.
  2 × 4 and 2 × 5 did not converge at all.

## What it shows

| | ordered, embedded | out of order, immersed |
| :-- | :-: | :-: |
| closed minimal surface near the Clifford torus | yes | yes |
| force balance, κ = 2 + \|A\|² = 4 | yes | yes |
| lowest mode that tells sheets apart, limit | 4 | 4/3 |
| λ₁ | 2 | 0.90 – 1.23 |

Minimality and balance alone do not protect the bound. In this family the order of the sheets does, and only embeddedness
guarantees it. A proof of Yau's conjecture has to use embeddedness in a way that excludes this construction.

**What stays open:** a proof that these surfaces exist, which would need a gluing theorem or interval arithmetic, and a version
of "order" for embedded surfaces that are not near a stack of sheets. [ORDER.md](ORDER.md) rules out two candidates.

```bash
python3 numerics/unordered_yau.py
```

Figures: `python3 numerics/unordered_figures.py`. Lean, for the model: `unordered_stack` in
[`StackGap`](../YauFirstEigenvalue/Inequalities/StackGap.lean).
