# Regge-calculus attack on Yau's conjecture

**Verdict: this does not prove the conjecture.** It gives one exact discrete identity, a
numerical check on five embedded surfaces, and a clear reason why the route stalls: the
local Regge equations hold equally for an immersed minimal torus with $\lambda_1 < 2$.

![Deficit angles](figures/regge_deficit_surfaces.png)

## Setup

Replace a closed minimal surface $\Sigma\subset S^3$ by flat triangles with squared edge
lengths $q_e=\ell_e^2$. The $q_e$ are the only metric variables; curvature is the deficit
angle $\delta_v = 2\pi-\sum\theta$ at each vertex. In dimension 2 the Regge action
$\sum_v\delta_v = 2\pi\chi$ is topological, so it gives no field equation. The useful
functional is $\Lambda(q)=\lambda_1(q)\,A(q)$, whose gradient in the edge lengths is explicit:

$$\frac{\partial\lambda}{\partial q_e}=u^\top\Big(\frac{\partial K}{\partial q_e}
-\lambda\frac{\partial M}{\partial q_e}\Big)u,\qquad u^\top M u=1 \quad(\lambda\text{ simple}).$$

## An exact identity

**Lemma.** For any triangulated surface with vertices $x$ in $\mathbb R^N$ and
$q_e=|x_i-x_j|^2$, freezing the coordinates and varying $q$ gives
$\sum_c x_c^\top(\partial K/\partial q_e)\,x_c=0$ for every edge.

*Proof.* On one triangle with edge Gram matrix $G$ and metric $g$, the sum of the Dirichlet
energies is $\tfrac12\sqrt{\det g}\,\mathrm{tr}(g^{-1}G)$. Its derivative at $g=G$ in direction
$h$ is $\tfrac12\sqrt{\det G}\,\big(\tfrac12\mathrm{tr}(G^{-1}h)\cdot 2-\mathrm{tr}(G^{-1}h)\big)=0$.
Sum over triangles. $\square$

If the vertices lie on the unit sphere, the mass term on a triangle $T$ is exactly
$A_T\,(1-\tfrac1{12}\sum_{e\in T}\ell_e^2)$, so the mass part of the stress equals
$\partial A/\partial q_e$ up to $O(h^2)$.

**This is why the route stalls.** Neither statement uses minimality, embeddedness, or the
position of the eigenvalue 2 in the spectrum. Minimality enters only through
$\Delta x=-2x$, which holds for immersed surfaces too.

## Results

![Attack summary](figures/regge_yau_attack.png)

| Surface | Genus | Embedded | $\lambda_1$ (extrapolated from two meshes) |
|---|:-:|:-:|:-:|
| equator | 0 | yes | 2.000 |
| Clifford torus | 1 | yes | 2.000 |
| $\xi_{2,1}$ | 2 | yes | 1.999 |
| $\xi_{3,1}$ | 3 | yes | 1.997 |
| $\xi_{2,2}$ | 4 | yes | 2.000 |
| $\tau_{3,1}$ (control) | 1 | **no** | **0.744** |

These embedded cases are already known theorems (Choe–Soret for the Lawson surfaces). The
shortfalls of 0.001 and 0.003 are treated as discretisation error, not measured to be so.

1. **Stress.** The Dirichlet part vanishes to rounding error and the mass part shrinks by
   about 4 when $h$ halves, for embedded surfaces and for $\tau_{3,1}$ alike.
2. **Conformal ascent does separate the cases.** If $\lambda_1=2$, a theorem of Li–Yau and
   El Soufi–Ilias says $\Lambda\le 2A$ throughout the conformal class. Ascent over vertex
   scalings ends at 39.46 on the Clifford torus ($4\pi^2=39.48$) and moves $\xi_{2,1}$ only
   from 43.43 to 43.76, but lifts $\tau_{3,1}$ from 32.2 to 42.4 (+32%). This detects
   $\lambda_1<2$; it does not explain why embeddedness should prevent it. The theorem
   runs one way: a metric that can be raised above $2A$ would violate $\lambda_1=2$. On
   $\tau_{3,1}$ the ascent stays far below $2A\approx84$; the signal is that its metric is
   not a conformal maximum.
3. **General ascent raises all three surfaces tried** (Clifford, $\xi_{2,1}$, $\tau_{3,1}$), so
   an embedded minimal metric need not be a local maximum among all metrics. The Clifford torus reaches 44.2 and $\tau_{3,1}$ 45.1, both below
   the sharp torus bound $8\pi^2/\sqrt3\approx45.59$ (Nadirashvili).

## Reliability

- Each ascent ends with a check on the *same* cone metric, refined twice and extrapolated
  (diamonds). This matters: the raw Clifford curve overshoots the torus bound (46.4 vs a
  refined 44.2). An earlier version without smoothing "improved" the Clifford torus by
  0.7 on the mesh, and refinement showed a loss.
- 60 random smooth conformal perturbations per surface never raised $\Lambda$, including for
  $\tau_{3,1}$. Random testing is therefore blind here; the directed ascent is needed.
- The ascents are local searches from one seed, on meshes of a few hundred vertices. The
  end values are lower bounds on what ascent can reach, not maxima.
- The repo's fixed-point Plateau solver drifts tangentially and does not converge to its
  tolerance, so the Lawson patches here are finished by area minimisation over normal graphs.

## What would be needed

An input that sees embeddedness. The natural Regge candidate is three-dimensional: an embedded
$\Sigma$ bounds two domains in $S^3$, and a discrete Reilly formula on a tetrahedralisation of
each would put the Choi–Wang argument ($\lambda_1\ge 1$) into edge-length form. That is untested
here, and Choi–Wang alone does not reach 2.

## Reproduce

```bash
python3 numerics/regge_yau_attack.py          # about 90 s, writes benchmarks/regge_yau.json
python3 scripts/regge_figures.py surfaces
python3 scripts/regge_figures.py attack
python3 -m pytest tests/test_regge_yau.py
```
