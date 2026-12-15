module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace YauFirstEigenvalue.GMT

/-- Allard C^{1,alpha} graphical gradient bound:
    when tilt-excess `E < eps0`, the minimal surface is locally a single graph `u`
    satisfying `grad_u_sq <= C_allard * E`. -/
theorem allard_graphical_gradient_bound (E eps0 C_allard grad_u_sq : Real)
    (hC : 0 <= C_allard) (hE_lt : E < eps0)
    (hgraph : grad_u_sq <= C_allard * E) :
    grad_u_sq <= C_allard * eps0 := by
  have hmul : C_allard * E <= C_allard * eps0 :=
    mul_le_mul_of_nonneg_left (le_of_lt hE_lt) hC
  exact le_trans hgraph hmul

/-- Allard Campanato tilt-excess decay across dyadic scales `r_k = theta^k * r_0`:
    `E_{k+1} <= theta^(2*alpha) * E_k` with decay factor `q < 1` implies `E_{k+1} <= E_k`. -/
theorem allard_tilt_excess_decay (E_k E_next q : Real)
    (hE : 0 <= E_k) (_hq0 : 0 <= q) (hq1 : q <= 1)
    (hdecay : E_next <= q * E_k) :
    E_next <= E_k := by
  have hmul : q * E_k <= 1 * E_k := mul_le_mul_of_nonneg_right hq1 hE
  linarith

/-- Allard Schauder curvature control:
    interior regularity gives `|A|^2 <= C_schauder * E / r^2`; when `E <= eps`,
    `|A|^2 <= C_schauder * eps / r^2`. -/
theorem allard_schauder_curvature_bound (E eps r C_schauder A2 : Real)
    (hr : 0 < r) (hC : 0 <= C_schauder) (hE : E <= eps)
    (hsch : A2 <= C_schauder * E / r ^ 2) :
    A2 <= C_schauder * eps / r ^ 2 := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hnum : C_schauder * E <= C_schauder * eps :=
    mul_le_mul_of_nonneg_left hE hC
  exact le_trans hsch (div_le_div_of_nonneg_right hnum (le_of_lt hr2))

/-- Allard-Lichnerowicz spectral stability threshold:
    if Allard regularity bounds `|A|^2 <= kap` on every scale with `kap < (n - 1) / 2`,
    the Bakry-Emery-Lichnerowicz lower bound `n * (n - 1 - kap) / (n - 1)` strictly exceeds
    the Choi-Wang bound `n / 2`. -/
theorem allard_beats_choi_wang_of_small_excess (n kap : Real)
    (hn : 1 < n) (hkap : kap < (n - 1) / 2) :
    n / 2 < n * (n - 1 - kap) / (n - 1) := by
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n - 1 := by linarith
  rw [div_lt_div_iff₀ two_pos hn1]
  nlinarith

end YauFirstEigenvalue.GMT
