"""Ten tests of possible routes to Yau's conjecture, evaluated on the Clifford torus (n = 2).

The torus has lambda_1 = n = 2, so a lower bound that is meant to prove the conjecture must
return 2 here. Closed forms except attack 10, which solves a radial ODE with RK4.
Standard library only.
"""
import json
import math
import pathlib

PI = math.pi
AREA = 2 * PI**2
OUT = pathlib.Path(__file__).resolve().parent.parent / "results_ten" / "ten_attacks.json"


def radial(m: int, l: int, mu: float, steps: int = 4000):
    """Solve -Δf = mu f on the solid torus r < pi/4 with f = g(r) x angular mode, g(pi/4) = 1.

    Returns (W, F, G): boundary flux, L2 norm and Dirichlet energy in r, weight sin r cos r.
    """
    end, start = PI / 4, 1e-6
    h = (end - start) / steps

    def rhs(r, y):
        g, dg = y[0], y[1]
        c, s = math.cos(r), math.sin(r)
        q = m * m / c**2 + l * l / s**2
        w = s * c
        return (dg, -(c / s - s / c) * dg + (q - mu) * g, g * g * w, (dg * dg + q * g * g) * w)

    y = [start**l, l * start ** (l - 1) if l else -(mu - m * m) * start / 2, 0.0, 0.0]
    r = start
    for _ in range(steps):
        k1 = rhs(r, y)
        k2 = rhs(r + h / 2, [a + h / 2 * b for a, b in zip(y, k1)])
        k3 = rhs(r + h / 2, [a + h / 2 * b for a, b in zip(y, k2)])
        k4 = rhs(r + h, [a + h * b for a, b in zip(y, k3)])
        y = [a + h / 6 * (b + 2 * c + 2 * d + e) for a, b, c, d, e in zip(y, k1, k2, k3, k4)]
        r += h
    g, dg, f, energy = y
    return dg / g * 0.5, f / g**2, energy / g**2


def tuned_bound(mu: float):
    """n/2 + n mu (1 - mu/(n+1)) F / (2W), summed over both sides, and the identity residuals."""
    (w1, f1, g1), (w2, f2, g2) = radial(1, 0, mu), radial(0, 1, mu)
    w, f, g = w1 + w2, f1 + f2, g1 + g2
    bound = 1 + mu * (1 - mu / 3) * f / w
    return bound, abs(w - (g - mu * f))


def main() -> None:
    grid = [i / 100 for i in range(0, 301)]
    values = [(tuned_bound(mu), mu) for mu in grid]
    (best, _), mu_best = max(values)
    residual = max(v[0][1] for v in values)
    other = {}
    for m, l in ((1, 1), (2, 0), (2, 1)):
        vals = []
        for i in range(0, 301, 5):
            mu = i / 100
            (w1, f1, _), (w2, f2, _) = radial(m, l, mu, 800), radial(l, m, mu, 800)
            vals.append(1 + mu * (1 - mu / 3) * (f1 + f2) / (w1 + w2))
        other[f"mode_{m}_{l}_lambda_{2 * (m * m + l * l)}"] = max(vals)
    half_cut = 2 * math.sqrt(2) * PI
    bounds = {
        "1_flat_ricci_metric": 2.0,
        "2_zhong_yang": (PI / PI) ** 2,
        "3_convex_boundary_min_curvature": -1.0,
        "4_sphere_profile_ratio": {"torus": half_cut / AREA, "sphere": 0.5},
        "5_brendle_sobolev": {"rhs": 2 * math.sqrt(PI) * PI, "curvature_term": 2 * AREA / 2},
        "6_bochner": 2 - 2,
        "7_gauss_map_upper": 2 * AREA / AREA,
        "8_yang_upper": 2.0,
        "9_cone_degree": 1.0,
        "10_tuned_reilly": {"bound": best, "mu": mu_best, "green_residual": residual},
        "10_non_coordinate_modes": other,
    }
    OUT.write_text(json.dumps(bounds, indent=2) + "\n")
    print(json.dumps(bounds, indent=2))


if __name__ == "__main__":
    main()
