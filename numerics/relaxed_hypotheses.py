"""Ten attacks that change one hypothesis of Yau's conjecture and compute lambda_1 exactly.

Attack 7 solves a radial ODE with RK4; the others are closed-form spectra. Standard library only.
"""
import itertools
import json
import math
import pathlib

OUT = pathlib.Path(__file__).resolve().parent.parent / "results_relaxed" / "relaxed.json"


def flat_torus(radius2: int = 25):
    """Torus in S^{2N-1} from the lattice points with |xi|^2 = radius2: (lambda_1, moment)."""
    r = math.isqrt(radius2)
    pts = [(a, b) for a, b in itertools.product(range(-r, r + 1), repeat=2)
           if a * a + b * b == radius2]
    moment = [[sum(p[i] * p[j] for p in pts) / len(pts) for j in range(2)] for i in range(2)]
    return 2 / radius2, moment, len(pts)


def cap_flux(theta: float, lam: float, steps: int = 2000) -> float:
    """g'(theta) for the angular mode 1 eigen-ODE on a geodesic cap of the great 2-sphere."""
    r, h = 1e-5, (theta - 1e-5) / steps
    y = (r, 1.0)

    def rhs(t, v):
        return (v[1], -v[1] / math.tan(t) + (1 / math.sin(t) ** 2 - lam) * v[0])

    for _ in range(steps):
        k1 = rhs(r, y)
        k2 = rhs(r + h / 2, [a + h / 2 * b for a, b in zip(y, k1)])
        k3 = rhs(r + h / 2, [a + h / 2 * b for a, b in zip(y, k2)])
        k4 = rhs(r + h, [a + h * b for a, b in zip(y, k3)])
        y = [a + h / 6 * (b + 2 * c + 2 * d + e) for a, b, c, d, e in zip(y, k1, k2, k3, k4)]
        r += h
    return y[1]


def cap_neumann(theta: float) -> float:
    lo, hi = 0.05, 4.0
    for _ in range(50):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if cap_flux(theta, mid) * cap_flux(theta, lo) > 0 else (lo, mid)
    return (lo + hi) / 2


def cp_sphere(m: int) -> float:
    """lambda_1 of the minimal geodesic sphere of CP^m (a Berger sphere, tan^2 r = 2m - 1)."""
    s2, c2 = (2 * m - 1) / (2 * m), 1 / (2 * m)
    return min((k * (k + 2 * m - 2) - q * q) / s2 + q * q / (s2 * c2)
               for k in range(1, 8) for q in range(-k, k + 1, 2))


def main() -> None:
    lam, moment, count = flat_torus()
    results = {
        "1_higher_codimension": {"lambda1": lam, "n": 2, "points": count, "moment": moment},
        "2_covering_immersion": {f"cover_{m}": 2 / m**2 for m in (2, 3, 5)},
        "3_not_minimal_torus": {f"a_{a}": 1 / max(a * a, 1 - a * a) for a in (0.3, 0.5, 0.9)},
        "4_cp_m_geodesic_sphere": {f"m_{m}": [cp_sphere(m), 2 * m + 2] for m in (2, 3, 6)},
        "5_einstein_product": {f"p_{p}": [float(p - 1), float(p - 1)] for p in (3, 4, 7)},
        "6_suspension": {f"n_{n}": float(n) for n in (3, 4)},
        "7_cap_neumann": {f"theta_{d}": cap_neumann(math.radians(d)) for d in (60, 90, 120, 150)},
        "8_self_shrinker_cylinders": 0.5,
        "9_minimal_product": "n exactly when every factor has lambda_1 = its dimension",
        "10_one_sided_rp2_in_rp3": 6.0,
    }
    OUT.write_text(json.dumps(results, indent=2) + "\n")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
