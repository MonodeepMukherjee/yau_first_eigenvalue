"""Hyperbolic-hypersurface attack on Yau's first eigenvalue conjecture.

Yau: every closed embedded minimal hypersurface M^n in S^{n+1} has lambda_1(M) = n.

Route tested here (numerically, NOT a proof):
  * Model S^{n+1} \\ {pt} conformally on R^{n+1} and its hemispheres on the Poincare
    ball H^{n+1}. Minimal in S^{n+1}  <->  constant-curvature-weighted problem in H^{n+1}.
  * Exact spectra of the Clifford family S^k(r1) x S^{n-k}(r2), r1^2 = k/n, which are the
    only isoparametric minimal hypersurfaces with g=2; check lambda_1 = n for all n, k.
  * Equidistant hypersurfaces in H^{n+1} (principal curvature tanh t): compute the
    Takahashi-type quantity |A|^2 that enters Reilly/Choi-Wang and compare against the
    spherical case, to see whether the hyperbolic side yields a sharper lower bound.
Outputs: results/hyperbolic_attack.json, visualizations/hyperbolic/*.png (high DPI).
"""
import json, os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib import cm

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
OUT = os.path.join(ROOT, "visualizations", "hyperbolic")
os.makedirs(OUT, exist_ok=True)
DPI = 450
plt.style.use("dark_background")


def sphere_eigs(k, r, m=4):
    """First m distinct Laplace eigenvalues of S^k(r): j(j+k-1)/r^2."""
    return [j * (j + k - 1) / r**2 for j in range(m)]


def clifford_lambda1(n, k):
    r1, r2 = np.sqrt(k / n), np.sqrt((n - k) / n)
    vals = sorted({a + b for a in sphere_eigs(k, r1) for b in sphere_eigs(n - k, r2)})
    return vals[1], vals[2]


def analysis():
    rows = []
    for n in range(2, 41):
        for k in range(1, n // 2 + 1):
            l1, l2 = clifford_lambda1(n, k)
            rows.append(dict(n=n, k=k, lambda1=l1, lambda2=l2, gap=l2 - l1,
                             choi_wang=n / 2, yau_holds=bool(abs(l1 - n) < 1e-9)))
    # Equidistant hypersurfaces in H^{n+1}: principal curvatures all tanh t, |A|^2 = n tanh^2 t,
    # Gauss eq. Ric = (n-1)(-1 + tanh^2 t) <= 0 ; contrast with Clifford Ric >= 0 rows.
    hyp = []
    for n in (2, 3, 5, 8):
        for t in np.linspace(0.05, 3, 12):
            hyp.append(dict(n=n, t=float(t), A2=n * np.tanh(t) ** 2,
                            ric_lower=(n - 1) * (np.tanh(t) ** 2 - 1)))
    res = dict(clifford=rows, equidistant=hyp,
               all_clifford_lambda1_eq_n=all(r["yau_holds"] for r in rows),
               verdict=("Clifford family satisfies lambda_1 = n exactly (n<=40). Equidistant "
                        "hypersurfaces in H^{n+1} have Ric<0, so Lichnerowicz/Reilly-type "
                        "bounds degrade there; the hyperbolic picture does NOT close the gap "
                        "between Choi-Wang (n/2) and Yau (n)."))
    with open(os.path.join(ROOT, "results", "hyperbolic_attack.json"), "w") as f:
        json.dump(res, f, indent=1)
    return res


def fig_clifford_torus():
    u, v = np.meshgrid(np.linspace(0, 2 * np.pi, 900), np.linspace(0, 2 * np.pi, 900))
    a = 1 / np.sqrt(2)
    x1, x2, x3, x4 = a * np.cos(u), a * np.sin(u), a * np.cos(v), a * np.sin(v)
    d = 1 - x4 + 1e-9
    X, Y, Z = x1 / d, x2 / d, x3 / d
    f = x1 * x3 + x2 * x4  # lambda_1 = 2 eigenfunction restricted
    fig = plt.figure(figsize=(12, 12))
    ax = fig.add_subplot(projection="3d")
    ax.plot_surface(X, Y, Z, facecolors=cm.turbo((f - f.min()) / np.ptp(f)),
                    rstride=3, cstride=3, linewidth=0, antialiased=True)
    ax.set_axis_off(); ax.set_box_aspect((1, 1, 1))
    lim = 2.5; ax.set_xlim(-lim, lim); ax.set_ylim(-lim, lim); ax.set_zlim(-lim, lim)
    ax.set_title("Clifford torus in $S^3$ (stereographic), coloured by a $\\lambda_1=2$ mode",
                 fontsize=16)
    fig.savefig(os.path.join(OUT, "clifford_torus_eigenmode.png"), dpi=DPI,
                bbox_inches="tight"); plt.close(fig)


def fig_poincare_tiling():
    fig, ax = plt.subplots(figsize=(12, 12))
    ax.add_patch(plt.Circle((0, 0), 1, color="#0b0b2a"))
    rng = np.random.default_rng(7)
    for i in range(1400):  # geodesics = arcs orthogonal to boundary
        t1, t2 = rng.uniform(0, 2 * np.pi, 2)
        if abs(np.angle(np.exp(1j * (t2 - t1)))) < 0.15:
            continue
        p, q = np.exp(1j * t1), np.exp(1j * t2)
        c = (p + q) / (1 + np.cos(t2 - t1)) if abs(np.cos((t2 - t1) / 2)) > 1e-3 else None
        if c is None:
            continue
        R = abs(c - p); ang = np.linspace(0, 2 * np.pi, 600); z = c + R * np.exp(1j * ang)
        z = z[abs(z) < 1]
        ax.plot(z.real, z.imag, ".", ms=0.25,
                color=cm.plasma(i / 1400), alpha=0.55)
    for t in np.linspace(0.1, 2.6, 14):  # equidistant hypersurfaces to a diameter
        r = np.tanh(t / 2)
        ax.add_patch(plt.Circle((0, 0), r, fill=False, lw=1.4,
                                color=cm.cool(t / 2.6)))
    ax.set_xlim(-1.02, 1.02); ax.set_ylim(-1.02, 1.02); ax.set_aspect("equal")
    ax.axis("off")
    ax.set_title("Poincaré ball slice: geodesics and geodesic spheres in $H^{n+1}$",
                 fontsize=16)
    fig.savefig(os.path.join(OUT, "poincare_geodesics.png"), dpi=DPI,
                bbox_inches="tight"); plt.close(fig)


def fig_hyperboloid():
    fig = plt.figure(figsize=(12, 12)); ax = fig.add_subplot(projection="3d")
    s, th = np.meshgrid(np.linspace(0, 2.2, 400), np.linspace(0, 2 * np.pi, 400))
    X, Y, Z = np.sinh(s) * np.cos(th), np.sinh(s) * np.sin(th), np.cosh(s)
    ax.plot_surface(X, Y, Z, facecolors=cm.viridis(s / 2.2), alpha=0.55, linewidth=0)
    for t, col in zip(np.linspace(-1.2, 1.2, 9), cm.spring(np.linspace(0, 1, 9))):
        u = np.linspace(-2.1, 2.1, 400)  # equidistant curves to geodesic x=0
        ax.plot(np.sinh(t) * np.cosh(u), np.cosh(t) * np.sinh(u),
                np.cosh(t) * np.cosh(u), color=col, lw=2.2)
    ax.set_axis_off()
    ax.set_title("Hyperboloid model $H^2\\subset R^{2,1}$ with equidistant hypersurfaces",
                 fontsize=16)
    fig.savefig(os.path.join(OUT, "hyperboloid_equidistants.png"), dpi=DPI,
                bbox_inches="tight"); plt.close(fig)


def fig_hopf():
    fig = plt.figure(figsize=(12, 12)); ax = fig.add_subplot(projection="3d")
    t = np.linspace(0, 2 * np.pi, 500)
    for i, eta in enumerate(np.linspace(0.15, np.pi / 2 - 0.15, 7)):
        for xi in np.linspace(0, 2 * np.pi, 22, endpoint=False):
            z1 = np.cos(eta) * np.exp(1j * (t + xi)); z2 = np.sin(eta) * np.exp(1j * t)
            d = 1 - z2.imag
            ax.plot(z1.real / d, z1.imag / d, z2.real / d, lw=0.9,
                    color=cm.hsv((xi / (2 * np.pi) + i / 7) % 1))
    ax.set_axis_off(); ax.set_box_aspect((1, 1, 1))
    ax.set_title("Hopf fibration of the hypersphere $S^3$: nested Clifford tori", fontsize=16)
    fig.savefig(os.path.join(OUT, "hopf_hypersphere.png"), dpi=DPI,
                bbox_inches="tight"); plt.close(fig)


def fig_spectrum(res):
    rows = res["clifford"]
    fig, ax = plt.subplots(figsize=(14, 8))
    n = np.array([r["n"] for r in rows]); k = np.array([r["k"] for r in rows])
    ax.scatter(n, [r["lambda1"] for r in rows], c=k / n, cmap="turbo", s=40,
               label="$\\lambda_1$ Clifford $S^k\\times S^{n-k}$")
    ax.scatter(n, [r["lambda2"] for r in rows], c=k / n, cmap="turbo", s=12, marker="x",
               alpha=0.6, label="$\\lambda_2$")
    ns = np.arange(2, 41)
    ax.plot(ns, ns, "w--", lw=1.5, label="Yau: $\\lambda_1=n$")
    ax.plot(ns, ns / 2, color="#ff4fa3", lw=1.5, label="Choi–Wang: $n/2$")
    eq = res["equidistant"]
    for m, col in zip((2, 3, 5, 8), ("#7fff00", "#00e5ff", "#ffd700", "#ff6347")):
        e = [r for r in eq if r["n"] == m]
        ax.plot([m + 2 * r["t"] for r in e], [r["A2"] for r in e], color=col, lw=1,
                alpha=0.8)
    ax.set_xlabel("dimension n"); ax.set_ylabel("eigenvalue"); ax.set_yscale("log")
    ax.legend(); ax.set_title("Spectral test: Clifford family vs Yau / Choi–Wang bounds")
    fig.savefig(os.path.join(OUT, "spectral_bounds.png"), dpi=DPI, bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    r = analysis()
    print("Clifford lambda1 == n for all n<=40:", r["all_clifford_lambda1_eq_n"])
    for fn in (fig_clifford_torus, fig_poincare_tiling, fig_hyperboloid, fig_hopf):
        fn()
    fig_spectrum(r)
    print("figures ->", OUT)
