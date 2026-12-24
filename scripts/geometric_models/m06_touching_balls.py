"""Model 6: touching balls (Andrews, Brendle).  How much embeddedness does a surface have to spare?

For embedded Sigma in S^3 and x on Sigma the largest ball touching Sigma at x from one side has
curvature cot(rho) = Phi(x) = sup_y 2|<nu(x), y>| / |x - y|^2 >= kappa(x), kappa = largest principal
curvature.  Brendle's proof of Lawson's conjecture shows Phi = kappa on embedded minimal tori.
Embeddedness is the only hypothesis separating Yau's conjecture from false statements, and Phi is its
quantitative form.  Known use: Duncan-Sire-Spruck prove lambda_1 >= n/2 + a/(Lambda^6 + b) with
Lambda = max |A|.  Here Phi and Lambda are measured on Lawson surfaces, to see what a bound through
curvature or ball size can still give when the genus grows.
"""
import numpy as np
from gm_common import (BLUE, GREEN, GREY, ORANGE, RED, closed_rot, far_pole, lawson, plt, rot_profile,
                    save, stereo, surf3d)
from scipy.optimize import brentq


def balls(X, T, skip=4.0):
    """Phi (far part combined with kappa), kappa = sqrt(1 - K), and the index of the touching point."""
    from lawson_spectrum import fem, vertex_normals
    F, nu = fem(X, T), vertex_normals(X, T)
    kap = np.sqrt(np.maximum(1 - F["Kgauss"], 0))
    h = np.sqrt(F["Alump"])
    far, arg = np.zeros(len(X)), np.zeros(len(X), int)
    for i in range(0, len(X), 500):
        d2 = 2 - 2 * X[i:i + 500] @ X.T
        q = 2 * np.abs(nu[i:i + 500] @ X.T) / np.maximum(d2, 1e-12)
        q[d2 < (skip * h[i:i + 500, None]) ** 2] = 0      # near the diagonal the sup is kappa
        arg[i:i + 500] = q.argmax(1)
        far[i:i + 500] = q.max(1)
    return np.maximum(far, kap), kap, arg, F


def main():
    rows, keep = [], {}
    for m, k in [(1, 1), (1, 2), (1, 3), (1, 5), (1, 8), (1, 12), (2, 2), (3, 3), (4, 4)]:
        X, T = lawson(m, k, 12)
        phi, kap, arg, F = balls(X, T)
        w = F["Alump"] / F["area"]
        rows.append(dict(m=m, k=k, genus=m * k, max_phi=phi.max(), max_kappa=kap.max(),
                         min_ball_radius=np.arctan(1 / phi.max()),
                         area_share_curvature_limited=float(w[phi <= 1.02 * kap].sum())))
        print({a: round(float(b), 3) for a, b in rows[-1].items()}, flush=True)
        keep[m, k] = (X, T, phi, kap, arg)
    r0 = brentq(lambda r: rot_profile(0, r)[1] - 4 * np.pi / 3, 0.05, np.pi / 4 - 0.02)
    ctrl = []
    for f in (1, 2):
        X, T = closed_rot(0, r0, 3, 20 * f + 1, 56 * f)
        phi, kap, _, _ = balls(X, T)
        ctrl.append(dict(vertices=len(X), max_phi=phi.max(), max_kappa=kap.max()))
    print("immersed Otsuki control", ctrl)
    fig = plt.figure(figsize=(15, 4.9))
    ax = fig.add_subplot(1, 3, 1, projection="3d")
    X, T, phi, kap, arg = keep[1, 5]
    p = far_pole(X)
    sm = surf3d(ax, stereo(X, p), T, np.log2(phi), "magma", cut=9)
    fig.colorbar(sm, ax=ax, shrink=0.6, label="log₂ Φ  (dark = roomy, bright = tight)")
    ax.set_title("ξ_(1,5): curvature Φ of the largest\ntouching ball at each point")
    ax = fig.add_subplot(1, 3, 2)
    for mk, col in zip([(1, 1), (1, 5), (3, 3)], [BLUE, ORANGE, GREEN]):
        ax.plot(keep[mk][3], keep[mk][2], ".", ms=2.5, color=col, label=f"ξ_({mk[0]},{mk[1]})")
    top = max(keep[mk][2].max() for mk in [(1, 5), (3, 3)])
    ax.plot([0, top], [0, top], color=GREY, lw=1, label="Φ = κ (curvature decides)")
    ax.set(xlabel="principal curvature κ", ylabel="ball curvature Φ",
           title="Above the line: the ball hits another sheet")
    ax.legend(markerscale=4)
    ax = fig.add_subplot(1, 3, 3)
    R = [r for r in rows if r["m"] == 1]
    K = np.array([r["k"] + 1 for r in R])
    ax.loglog(K, [r["max_phi"] for r in R], "o-", color=BLUE, label="max Φ")
    ax.loglog(K, [r["max_kappa"] for r in R], "s--", color=ORANGE, label="max κ")
    lam6 = np.array([(np.sqrt(2) * r["max_kappa"]) ** -6.0 for r in R])
    ax.loglog(K, lam6 / lam6[0], "^-", color=RED, label="Λ⁻⁶ (gain in known bound, scaled)")
    ax.axhline(1, color=GREY, ls=":", label="gain Yau needs: n/2 = 1, every genus")
    ax.set_xticks(K, [str(v) for v in K])
    ax.minorticks_off()
    ax.set(xlabel="k + 1 for ξ_(1,k)", title="Curvature-based gains vanish with genus")
    ax.legend(loc="lower left", fontsize=9)
    fig.suptitle("Model 6. Touching balls: embeddedness margin shrinks like 1/genus, "
                 "while λ₁ stays 2", fontsize=13)
    fig.tight_layout()
    slope = np.polyfit(np.log(K[2:]), np.log([r["max_phi"] for r in R[2:]]), 1)[0]
    print("growth exponent of max Phi:", slope)
    save("m06_touching_balls", dict(rows=rows, growth_exponent_max_phi=slope, immersed_control=ctrl,
         status="mesh measurement; the Lambda^-6 bound is quoted from Duncan-Sire-Spruck"), fig)


if __name__ == "__main__":
    main()
