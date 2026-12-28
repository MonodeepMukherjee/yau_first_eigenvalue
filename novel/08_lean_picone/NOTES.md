# 08 Discrete Picone inequality for the mirror-odd sector

Lean file: `YauFirstEigenvalue/Spectral/PiconeOddSector.lean`; restated as item (9) of `verify/Headline.lean`.
This does not prove Yau's conjecture, and the Lean theorems are about finite graphs, not surfaces.

## Setup
Finite set `V`, symmetric weights `w`, masses `m > 0`, `Lf(x) = sum_y w(x,y)(f(x) - f(y))`,
`E(f) = (1/2) sum w(x,y)(f(x) - f(y))^2`. A mirror `s` is an involution preserving `w` and `m`.
`phi` is s-odd, vanishes only at fixed points of `s`, and `phi L phi >= c m phi^2` pointwise.
Domination: `w(x, s y) <= w(x, y)` for distinct `x, y` with `phi(x) phi(y) > 0`.

## Results
1. PROVED (Lean) `picone_dirichlet`: for `w >= 0`, if `phi >= 0`, `L phi >= c m phi` where `phi > 0`,
   and `f = 0` where `phi = 0`, then `E(f) >= c sum m f^2`.
2. PROVED (Lean) `odd_sector_energy`, `odd_eigenvalue_ge`: every s-odd `f` has `E(f) >= c sum m f^2`,
   so an odd eigenfunction has eigenvalue at least `c`. Edges may cross the mirror.
3. PROVED (Lean) `eigenfunction_even`, `eigenfunction_invariant_closure`: an eigenfunction with
   eigenvalue below `c` is invariant under each such mirror and under the group they generate.
4. PROVED (Lean) `eigenfunction_constant`: if that group is transitive on `V`, eigenfunctions below `c`
   are constant.
5. PROVED (Lean) `path_isMirrorGroundState`: the hypotheses hold for the path 0-1-2 with `c = 1`.
6. PROVED (by hand) Domination is sharp. Take points a, b, sa, sb with `w(a,b) = w(sa,sb) = 1`,
   `w(a,sb) = w(b,sa) = K`, `m = 1`. Then `phi = (1,1,-1,-1)` has `L phi = 2K phi`, and the odd
   `f = (1,-1,-1,1)` has `Lf = 2f`. The bound with `c = 2K` fails exactly when `K > 1`.

Key identity, with `a, b = f(x), f(y)` and `p, q = phi(x), phi(y)`: pair the edge (x,y) with (x, s y).
The Picone deficit of the pair is `(w(x,y) - w(x,sy)) (aq - bp)^2 / (pq)`. Domination makes it `>= 0`.

## Where positivity comes from
In the smooth mirror-symmetric case `phi = <x, nu>` is positive on `{<x, nu> > 0}` by definition, and an
odd `f` vanishes on the mirror, which is the zero set of `phi`. So the odd-sector bound needs neither
the two-piece property nor connected sides. This differs from the task brief, which placed the two-piece
property at this step. That property (connected sides) matters for other steps, such as nodal-domain
counts for eigenfunctions that are not odd. The Lean statement likewise assumes no connectedness.

## Numerical checks (run.py)
- NUMERICAL Clifford torus grid, N = 8 to 32: all hypotheses hold; the odd-sector minimum equals
  `c_h = (2 - 2 cos h)/(h^2/2)` to rounding; `c_h -> 2 = n` with observed order 1.997.
- NUMERICAL 400 random mirror graphs on S^3 with Gaussian weights and cross-mirror edges, 2400 tests:
  0 violations. Domination is automatic here, as `|x - s y|^2 - |x - y|^2 = 4 x1 y1 > 0`.
- NUMERICAL Summed edge deficits equal `E(f) - c sum m f^2` on the 48 x 48 torus (48.6495 both ways).
- NUMERICAL Dropping positivity: with the second Dirichlet eigenvector as `phi`, the bound fails on
  400 of 400 graphs. On the torus `phi = x1 x3` breaks only the zero-set hypothesis; it has c = 3.95,
  while the odd function `x1` has quotient 1.97.
- A first run reported the hypotheses as failing on 4 random graphs. The checker had treated values of
  `phi` below 1e-9 as zero, although those ground states were positive (down to 6e-13). It now uses
  exact signs and zeros. No inequality test failed in either run.

## Not established
- No passage from graphs to smooth surfaces is formalised.
- Nothing is shown about the sector even under all mirrors, which is where a counterexample would live.
- Surfaces without reflection symmetry are not covered.

## Prior art (from memory)
Barta (1937), Picone (1910), Allegretto-Huang (1998) for Picone identities; ground-state transforms on
graphs (Frank-Seiringer, Keller-Lenz and others); Choe-Soret (2009) for the reflection argument on
Lawson surfaces. The smooth argument is standard. I have not searched for the domination condition.
