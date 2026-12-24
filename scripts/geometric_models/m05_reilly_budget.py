"""Model 5: an exact ledger for the Choi-Wang argument on tubes around great subspheres.

For Sigma^n minimal in S^{n+1} bounding Omega, u with Delta u = -lam u and its harmonic extension f,
Reilly's formula reads (D = int |grad f|^2, h = <grad nu, .> on Sigma)
     2 lam - n = (int_Omega |Hess f|^2) / D + (int_Sigma h(grad u, grad u)) / D.          (R)
Choi-Wang pick the side where the h-term is >= 0 and drop both terms: lam >= n/2.  Yau's conjecture
says that the two dropped terms always add up to at least n.  The ledger is computed for all Clifford
hypersurfaces S^k x S^l (k + l = n), where f = F(theta) Y_j(xi) Z_i(eta) solves an ODE on the tube
{theta < theta_0}, sin^2 theta_0 = k/n, p = (sin theta xi, cos theta eta).

Exact consequence for every minimal Sigma: summing (R) over the n+2 coordinates kills the h-term,
because sum_a h(grad x_a, grad x_a) = tr h = 0.  So the coordinate extensions satisfy
     sum_a int |Hess f_a|^2 = n sum_a int |grad f_a|^2   on each side of Sigma.
The whole missing factor 2 is Hessian energy, on average.  But not side by side: on the side Choi-Wang
use, S^1 x S^{n-1} has Hessian share c < 0.41, so a proof that keeps only a uniform Hessian lower bound
can reach at most (1 + c) n / 2 < n.  The curvature term has to be used as well.
"""
import numpy as np
from gm_common import BLUE, GREEN, GREY, ORANGE, RED, grid_tris, merge, plt, save, surf3d
from scipy.integrate import quad, solve_ivp


def ledger(k, l, j, i):
    """Terms of (R) for f = F Y_j Z_i on the tube around the great S^l (theta < theta_0)."""
    n, t0 = k + l, np.arctan2(np.sqrt(k), np.sqrt(l))
    a, b = j * (j + k - 1), i * (i + l - 1)

    def rhs(t, y):
        s, c = np.sin(t), np.cos(t)
        return [y[1], -(k * c / s - l * s / c) * y[1] + (a / s ** 2 + b / c ** 2) * y[0]]
    e = 1e-3                                   # Frobenius start F = t^j (1 + c2 t^2)
    c2 = (j * (k / 3 + l) + a / 3 + b) / ((j + 2) * (j + 1) + k * (j + 2) - a)
    y0 = [e ** j * (1 + c2 * e * e), j * e ** (j - 1) + (j + 2) * c2 * e ** (j + 1)] if j \
        else [1 + c2 * e * e, 2 * c2 * e]
    sol = solve_ivp(rhs, (e, t0), y0, rtol=1e-11, atol=1e-14, dense_output=True)
    F, G = sol.y[:, -1]
    s, c = np.sin(t0), np.cos(t0)
    lam = a / s ** 2 + b / c ** 2
    out = dict(lam=lam, h=F * F * (a / s ** 2 * c / s - b / c ** 2 * s / c) / (F * G), F=F, G=G)
    # direct quadrature of |Hess f|^2, not via (R)
    def q(t):
        f, g = sol.sol(t)
        s, c = np.sin(t), np.cos(t)
        f2 = rhs(t, [f, g])[1]
        ct, tn = c / s, s / c
        # radial-radial, radial-tangential, tangential blocks (Bochner on the unit spheres)
        v = f2 ** 2 + 2 * (a / s ** 2 * (g - ct * f) ** 2 + b / c ** 2 * (g + tn * f) ** 2)
        v += (a * (a - (k - 1)) / s ** 4 * f * f - 2 * a / s ** 2 * ct * f * g + k * ct ** 2 * g * g)
        v += (b * (b - (l - 1)) / c ** 4 * f * f + 2 * b / c ** 2 * tn * f * g + l * tn ** 2 * g * g)
        v += 2 * a * b * f * f / (s * c) ** 2
        return v * (s / np.sin(t0)) ** k * (c / np.cos(t0)) ** l
    core = q(e) * e / (k + 1)                  # 0 < theta < e, where the integrand is ~ theta^k
    out["hess"] = (core + quad(q, e, t0, limit=200, epsrel=1e-10)[0]) / (F * G)
    out["defect"] = out["hess"] + out["h"] - (2 * lam - n)
    out["sol"] = sol.sol
    return out


def main():
    rows, worst = [], 0
    for n in range(2, 13):
        for k in range(1, n):
            good, bad = ledger(k, n - k, 1, 0), ledger(k, n - k, 0, 1)
            worst = max(worst, abs(good["defect"]), abs(bad["defect"]),
                        abs(ledger(k, n - k, 1, 1)["defect"]), abs(ledger(k, n - k, 2, 1)["defect"]))
            # D_a of the coordinates: k+1 of type xi, l+1 of type eta, with <xi_a^2> = 1/(k+1)
            Dg, Db = k / n * good["G"] / good["F"], (n - k) / n * bad["G"] / bad["F"]
            tot = (good["hess"] * Dg + bad["hess"] * Db) / (Dg + Db)
            rows.append(dict(n=n, k=k, hess_good=good["hess"], h_good=good["h"], hess_bad=bad["hess"],
                             h_bad=bad["h"], coordinate_average=tot))
    avg = max(abs(r["coordinate_average"] - r["n"]) for r in rows)
    print("max defect of (R):", worst, " max |average - n|:", avg)
    fig = plt.figure(figsize=(15, 4.9))
    ax = fig.add_subplot(1, 3, 1, projection="3d")
    led, t0, parts = ledger(1, 1, 1, 0), np.pi / 4, []
    v0, v1 = 0.35 * np.pi, 1.9 * np.pi

    def pt(t, x, y):
        X = np.c_[np.cos(t) * np.cos(y), np.cos(t) * np.sin(y), np.sin(t) * np.cos(x),
                  np.sin(t) * np.sin(x)]
        return X[:, :3] / (1 - X[:, 3:])
    x, y = (g.ravel() for g in np.meshgrid(np.linspace(0, 2 * np.pi, 81), np.linspace(v0, v1, 81),
                                           indexing="ij"))
    parts.append((pt(t0 + 0 * x, x, y), grid_tris(81, 81), np.cos(x)))
    for v in (v0, v1):
        t, x = (g.ravel() for g in np.meshgrid(np.linspace(2e-3, t0, 25), np.linspace(0, 2 * np.pi, 81),
                                               indexing="ij"))
        parts.append((pt(t, x, v + 0 * x), grid_tris(25, 81), led["sol"](t)[0] / led["F"] * np.cos(x)))
    sm = surf3d(ax, *merge(parts), "coolwarm", -1, 1, cut=9)
    ax.view_init(35, 45)
    fig.colorbar(sm, ax=ax, shrink=0.6, label="harmonic extension f")
    ax.set_title("Solid Clifford torus with a wedge removed:\nf fills in the coordinate on Σ")
    ax = fig.add_subplot(1, 3, 2)
    R = [r for r in rows if r["n"] == 8]
    ks = [r["k"] for r in R]
    ax.bar(ks, [r["hess_good"] for r in R], color=BLUE, label="Hessian energy (dropped)")
    ax.bar(ks, [r["h_good"] for r in R], bottom=[r["hess_good"] for r in R], color=ORANGE,
           label="curvature term (dropped)")
    ax.axhline(8, color=RED, ls="--", label="total needed for Yau: n = 8")
    ax.set(xlabel="k in S^k × S^(8−k)", ylabel="term / Dirichlet energy", ylim=(0, 11),
           title="What Choi–Wang discard (good side, n = 8)")
    ax.legend(loc="upper center")
    ax = fig.add_subplot(1, 3, 3)
    ns = np.arange(2, 13)
    lo = [min(r["hess_good"] / r["n"] for r in rows if r["n"] == n) for n in ns]
    hi = [max(r["hess_bad"] / r["n"] for r in rows if r["n"] == n) for n in ns]
    ax.plot(ns, lo, "o-", color=BLUE, label="good side, smallest over k")
    ax.plot(ns, hi, "s-", color=GREEN, label="bad side, largest over k")
    ax.axhline(1, color=GREY, ls="--", label="average over coordinates (exact)")
    ax.set(xlabel="n", ylabel="Hessian energy / (n · Dirichlet energy)", ylim=(0, None),
           title="Hessian share varies; its average is exactly 1")
    ax.legend()
    fig.suptitle("Model 5. Reilly ledger: the factor 2 lost by Choi–Wang is Hessian energy plus a "
                 "curvature term", fontsize=13)
    fig.tight_layout()
    save("m05_reilly_budget", dict(rows=rows, reilly_identity_max_defect=worst,
         coordinate_average_max_error=avg,
         hessian_only_ceiling_lambda_over_n={int(n): (1 + c) / 2 for n, c in zip(ns, lo)}, status="exact identities on Clifford tubes, verified "
         "numerically; the averaged identity follows from Reilly + tr h = 0 for any minimal Sigma"), fig)


if __name__ == "__main__":
    main()
