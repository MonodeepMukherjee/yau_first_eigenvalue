# 05 Two-point (chordal) maximum principle

**Setup.** Sigma in S^3 closed embedded minimal, unit normal nu, Lap u = -lam u. For x != y: p=F(x), q=F(y), d=|p-q|,
w=(p-q)/d, R = reflection in w-perp (Rp=q). kappa = least number with |<q,nu(x)>| <= (kappa/2) d^2 for all x,y, i.e.
both touching balls of curvature kappa lie on their own side (two-sided Andrews constant). kappa >= max principal curvature.

**Identity (PROVED; finite differences agree, see results.json).** For Z = u(x)-u(y)-C psi(d), orthonormal frames e_i, f_i:
  sum_i (e_i+f_i)^2 Z = -lam(u(x)-u(y)) - C[ psi'' P + psi'(M/d - 2d) ],
  P = sum <w,e_i-f_i>^2,  M = sum |(e_i-f_i)^{perp w}|^2.
At a zero maximum (C>0 the least constant): **lam psi >= psi'(2d - M/d) - psi'' P**. Wrong-sign term: -psi' M/d, the mismatch
of R T_x and T_y. For non-minimal surfaces there is also -C psi' <w, H nu_x - H nu_y>.

**Best coupling.** Let N=R nu_x, theta its angle to nu_y, z=sin^2(theta/2), b the unit bisector of N, nu_y, and c the unit vector
along N-nu_y; X=<w,b>^2, Y=<w,c>^2. Couple by R, then rotate by theta about R T_x cap T_y. Then
M=4z(1-X), P=4(1-d^2/4-X-Yz), X+Y <= 1-d^2/4.

**Lemma 1 (PROVED).** z + X(1-z) <= (kappa d/2 - sqrt(zY))^2; so |R nu_x - nu_y| <= kappa d.
Proof. The geodesic balls {<.,nu_x+kappa p> > kappa} and {<.,-nu_y+kappa q> > kappa} lie on opposite sides of Sigma (this
uses embeddedness), so are disjoint; so are the two with normals reversed. Disjointness of equal balls gives
<nu_x+kappa p, kappa q-nu_y> <= kappa^2-1, and likewise reversed. With A=<w,nu_x>, B=<w,nu_y> these say
|nu_x-nu_y|^2 <= kappa^2 d^2 - 2 kappa d|A+B|. Now |N-nu_y|^2=|nu_x-nu_y|^2+4AB=|nu_x-nu_y|^2+(A+B)^2-(A-B)^2,
|A+B|=2sqrt(zY), (A-B)^2=4X(1-z). QED

**Theorem 2 (PROVED).** Let psi be C^1 on [0,2] and smooth on finitely many closed pieces, psi=d+O(d^3), psi'>0, 0 <= -d psi'' <= psi', and for each d in (0,2]
  L psi <= max{ (2-kappa^2)d psi' - (4-d^2)psi'' , (2d-2/d)psi' - (4-d^2)/2 psi'' }.   Then lambda_1 >= L.
Proof. Loss against M=0, P=4-d^2 is (psi'/d)4z(1-X)+|psi''|4(X+Yz) <= (4psi'/d)[z(1-X)+X+Yz]. With s=sqrt(zY), K=(kappa d/2)^2,
Lemma 1 bounds the bracket by (sqrt K-s)^2+s^2, and s <= sqrt z <= sqrt K - s gives <= K: first branch. Without Lemma 1, choose
the sign of nu_y with z<=1/2; the loss is multilinear, and its vertices give 2psi'/d+|psi''|(4-d^2)/2: second branch.
Diagonal case: if sup (u(x)-u(y))/psi is only reached as d->0, it is max|grad u|, at x0 say, direction e1. There u_11=u_12=0,
u_122<=0, so u_111 >= (K_G-lam)|grad u|; expanding the quotient along the e1-geodesic gives
u_111 <= -(1+h11^2-4psi'''(0))|grad u|, so with K_G=1-h11^2-h12^2, lam >= 2-h12^2-4psi'''(0), h12^2<=kappa^2:
the d->0 limit of the first branch. At a junction the smaller one-sided |psi''| bounds the second difference below. QED
With psi=d near the diagonal this is lambda_1 >= 2-kappa^2, never above 1 once genus>=1. Strict concavity of psi is what helps.

**Corollary 3 (PROVED, exact rational certificates: piecewise polynomial psi in results.json, Sturm root counts).**
  kappa^2<=1: lambda_1>=6/5;  <=8/5: >=27/25;  <=2: >=51/50;  <=11/5: >=1001/1000.
Optimal value of this ODE comparison (NUMERICAL): f(1)=1.22868 (stable to 4e-6, 500 to 4000 steps); f=1 at kappa_*^2=2.2297.
Genus floors for kappa^2 (Theorem 4): 1.555 (g=2), 2.014 (g=3), 2.421 (g=4), 2.794 (g=5), increasing after that (checked g<=8).
**Obstruction.** For every g>=4 the floor exceeds kappa_*^2 (at fixed kappa<=kappa_* the floor inequality is linear in g with negative slope),
so f(kappa) cannot beat Choi-Wang there; only g=2,3 stay open.

**Checks (NUMERICAL).** Identity error <= 4e-9 at 60 random pairs in each of 5 cases (Clifford lam=2,4,8; flat torus r=0.6, non-minimal;
Lawson tau_{3,1}, not embedded); coupling formulas 4e-15. Clifford: sampled kappa=1.000, max |R nu_x-nu_y|/d=1.000, so Lemma 1 is
sharp. At the off-diagonal maxima for lam=2,4 the bound is <= lam; for lam=8 the sup is on the diagonal (not tested there).
Controls: flat torus r=0.6 has lambda_1=1.5625; tau_{3,1} has lambda_1=0.744106 (N=24, 48 agree to 2e-9), and u_1 jumps by 1.73 max|u_1| across
a double point, so the quotient is unbounded and kappa=infinity: embeddedness is essential.

**Theorem 4: genus floor (PROVED; numbers are floating-point roots).** The normal tube of radius rho=arccot kappa is embedded, so
|Sigma| sin 2rho - 4pi(g-1)(rho - sin(2rho)/2) <= 2pi^2; Gauss-Bonnet gives kappa^2-1 >= 4pi(g-1)/|Sigma|. Together kappa^2 is at
least the floors listed above.

**NOT established.** Yau. No genus 2 or 3 surface is shown to satisfy kappa < kappa_*, so the improvement on Choi-Wang may be
vacuous beyond the sphere and Clifford torus (where lambda_1=2 is known). f(kappa) itself is a numerical ODE value; only the
certificates are exact. The bound treats each pair separately: Lemma 1 lets M=(kappa d)^2 at every d, and the first-order
conditions do not restrict nu; whether using them globally helps is open. Nothing here is Lean-checked.

**Prior art (from memory, not looked up).** Andrews (non-collapsing), Andrews-Clutterbuck (modulus of continuity), Brendle (Lawson
conjecture; genus 1 embedded = Clifford), Choi-Wang (lambda_1>=n/2), Duncan-Sire-Spruck (improvement over n/2 depending on max|A|).
Novelty of Theorem 2 was not searched.
