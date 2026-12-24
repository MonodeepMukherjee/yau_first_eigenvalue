"""Model 5.  Rotational minimal hypersurfaces: the winding number counts the eigenvalues below n.

X(s, w) = (sin r e^{i theta}, cos r w), w in S^{n-1}, is minimal in S^{n+1} when, by arc length s,
        cos^{n-1} r sin^2 r theta' = c,      r'^2 = 1 - c^2 / (cos^{n-1} r sin r)^2.
r oscillates while theta advances by Omega(c) per period, pi < Omega < sqrt(2) pi.  It
closes after q periods if q Omega = 2 pi p; p is the winding number of the profile curve.

Theorem 1.  Exactly 2p - 1 Laplace eigenvalues are smaller than n.  So lambda_1 = n iff p = 1 iff
the hypersurface is embedded.
Theorem 2.  In the cone sphere S^{n+1}(alpha), where theta has period alpha, an embedded rotational
minimal hypersurface satisfies lambda_1 = n if and only if alpha <= 2 pi.
"""
from fractions import Fraction

import numpy as np
from common import (AQUA, BLUE, DIV, INK, INK2, ORANGE, draw_lines, figure, ref_line, render_mesh,
                    run, save, stereo)
from matplotlib.patches import Circle
from scipy.integrate import solve_ivp
from scipy.linalg import eigh
from scipy.optimize import brentq


def profile(a, n=2, M=64):
    """One period of the profile curve starting at the minimum r = a: (S, Omega, r, theta)."""
    c = np.cos(a) ** (n - 1) * np.sin(a)

    def rhs(s, y):
        r, v, th = y
        w = np.cos(r) ** (n - 1) * np.sin(r)
        dw = np.cos(r) ** n - (n - 1) * np.cos(r) ** (n - 2) * np.sin(r) ** 2
        return [v, c * c * dw / w ** 3, c / (w * np.sin(r))]

    def top(s, y):
        return y[1]
    top.terminal, top.direction = True, -1
    sol = solve_ivp(rhs, (0, 20), [a, 0, 0], method="DOP853", rtol=1e-12, atol=1e-13, events=top,
                    first_step=1e-3, dense_output=True)
    half, om = sol.t[-1], 2 * sol.y[2, -1]
    s = np.arange(M) * 2 * half / M
    y = sol.sol(np.minimum(s, 2 * half - s))
    return 2 * half, om, y[0], np.where(s <= half, y[2], om - y[2])


def critical(n):
    return np.arctan(1 / np.sqrt(n - 1))


def amplitude(ratio, n=2):
    """Minimal radius a with Omega(a) = 2 pi ratio."""
    return brentq(lambda a: profile(a, n)[1] / (2 * np.pi) - ratio, 2e-3, critical(n) - 1e-3,
                  xtol=1e-13)


def bands(S, r, phase, l=0, n=2, vectors=False):
    """Eigenvalues of -(w u')'/w + l(l+n-2) u / cos^2 r, w = cos^{n-1} r, for functions with
    u(s+S) = e^{i phase} u (Fourier collocation, spectrally accurate)."""
    M = len(r)
    k = np.fft.fftfreq(M, 1 / M) * 2 * np.pi / S + phase / S
    F = np.exp(2j * np.pi * np.outer(np.arange(M), np.fft.fftfreq(M, 1 / M)) / M) / np.sqrt(M)
    D = (F * (1j * k)) @ F.conj().T
    w = np.cos(r) ** (n - 1)
    A = D.conj().T @ (w[:, None] * D) + np.diag(w * l * (l + n - 2) / np.cos(r) ** 2)
    return eigh((A + A.conj().T) / 2, np.diag(w), eigvals_only=not vectors)


def closed_spectrum(a, q, n=2, l=0, M=64):
    S, _, r, _ = profile(a, n, M)
    return np.sort(np.concatenate([bands(S, r, 2 * np.pi * j / q, l, n)[:6] for j in range(q)]))


def count_below(p, q, n):
    a = amplitude(p / q, n)
    lam0, lam1 = (closed_spectrum(a, q, n, l, 192) for l in (0, 1))
    tol = 1e-6
    below = int((lam0 < n - tol).sum() + n * (lam1 < n - tol).sum())
    return dict(p=p, q=q, n=n, a=a, below=below, lam1=lam0[1], ground_l1=lam1[0],
                at_n=int((np.abs(lam0 - n) < tol).sum()))


def rotation_curve(a, n=2, K=60):
    """Rotation number (Bloch phase of the lowest bands) as an increasing function of lambda."""
    S, om, r, _ = profile(a, n)
    ph = np.linspace(0, np.pi, K)
    b = np.array([bands(S, r, t, 0, n)[:3] for t in ph])
    lam = np.concatenate([b[:, 0], b[::-1, 1], b[:, 2]])
    rot = np.concatenate([ph, 2 * np.pi - ph[::-1], 2 * np.pi + ph])
    return lam, rot, om


def compute():
    fr = sorted({Fraction(p, q) for q in range(2, 14) for p in range(1, q)
                 if 0.505 < p / q < 0.704})
    counts = [count_below(f.numerator, f.denominator, n) for n in (2, 3, 5) for f in fr]
    ok = all(c["below"] == 2 * c["p"] - 1 for c in counts)
    print(f"{len(counts)} closed hypersurfaces (n = 2, 3, 5): eigenvalues below n = 2p - 1 in "
          f"every case: {ok}; multiplicity of n for l=0: {({c['at_n'] for c in counts})}; "
          f"max |ground state of l=1 minus n|: "
          f"{max(abs(c['ground_l1'] - c['n']) for c in counts):.1e}")
    cone = []
    for q in (1, 2, 3):
        for a in np.r_[np.geomspace(0.004, 0.08, 14), np.linspace(0.1, critical(2) - 2e-3, 22)]:
            M = 64 if a > 0.06 else 192
            _, om, _, _ = profile(a)
            lam = closed_spectrum(a, q, M=M)
            cone.append(dict(q=q, a=a, alpha=q * om / (2 * np.pi), lam=lam[1]))
    bad = [c for c in cone if (c["alpha"] <= 1) != (c["lam"] >= 2 - 1e-9)]
    print(f"cone spheres: {len(cone)} embedded tori, violations of "
          f"'lambda >= 2 iff alpha <= 2 pi': {len(bad)}")
    a = amplitude(3 / 5)
    lam, rot, om = rotation_curve(a)
    return dict(counts=counts, all_match=ok, cone=cone, violations=len(bad),
                rotation=dict(lam=lam, rot=rot, omega=om, p=3, q=5))


# --------------------------------------------------------------------------------------- figure
def torus_mesh(p, q, M=160, nphi=72):
    """Lower half (x_3 <= 0) of the torus O_{p/q}, coloured by its lowest non-constant
    eigenfunction; p = q = 1 is the Clifford torus with the coordinate x_1."""
    if p == q:
        TH = 2 * np.pi * np.arange(2 * M + 1) / (2 * M)
        R, f = np.full(len(TH), np.pi / 4), np.cos(TH)
    else:
        S, om, r, th = profile(amplitude(p / q), 2, M)
        u = bands(S, r, 2 * np.pi / q, vectors=True)[1][:, 0]
        s = np.arange(q * M + 1)
        R, TH = r[s % M], th[s % M] + om * (s // M)
        f = u[s % M] * np.exp(2j * np.pi * (s // M) / q)
        f = (f * np.exp(-1j * np.angle(f[0]))).real
    t = np.linspace(-1, 1, nphi + 1)
    ph, one = np.pi * (1 - (1.4 * t - 0.4 * t ** 3) / 2), np.ones(nphi + 1)
    X = np.stack([np.outer(np.sin(R) * np.cos(TH), one), np.outer(np.sin(R) * np.sin(TH), one),
                  np.outer(np.cos(R), np.cos(ph)), np.outer(np.cos(R), np.sin(ph))], 2)
    i, j = (w.ravel() for w in np.meshgrid(np.arange(len(R) - 1), np.arange(nphi), indexing="ij"))
    A, B = i * (nphi + 1) + j, (i + 1) * (nphi + 1) + j
    T = np.vstack([np.c_[A, B, B + 1], np.c_[A, B + 1, A + 1]])
    return X, T, np.repeat(f, nphi + 1), (R, TH)


def draw(out):
    fig = figure("5 · Rotational minimal tori: winding number counts the eigenvalues below 2",
                 "A rotational minimal torus closes up after its profile curve winds p times. "
                 "Exactly 2p − 1 eigenvalues lie below n = 2, so λ₁ = 2 holds exactly for the "
                 "embedded ones (p = 1).\nIf the sphere has a cone angle α along the axis, "
                 "embedded tori keep λ₁ = 2 up to α = 2π and lose it beyond.", (16, 10.6))
    view = (-90, 46)
    for col, (p, q) in enumerate(((1, 1), (2, 3), (3, 5))):
        ax = fig.add_axes([0.02 + 0.325 * col, 0.45, 0.28, 0.36])
        X, T, f, (R, TH) = torus_mesh(p, q)
        m = np.abs(f).max()
        Y = stereo(X.reshape(-1, 4), 3)
        render_mesh(ax, Y, T, f, DIV, -m, m, view, ambient=0.5)
        Y = Y.reshape(*X.shape[:2], 3)
        draw_lines(ax, [Y[:, 0], Y[:, -1]], view, INK, 1.2)
        inset = fig.add_axes([0.268 + 0.325 * col, 0.71, 0.066, 0.066 * 16 / 10.6])
        inset.plot(np.tan(R / 2) * np.cos(TH), np.tan(R / 2) * np.sin(TH), color=INK, lw=1.3)
        inset.add_patch(Circle((0, 0), 1, fill=False, ec=INK2, lw=0.8))
        inset.set(xlim=(-1.05, 1.05), ylim=(-1.05, 1.05), aspect="equal")
        inset.axis("off")
        lam = 2 if p == q else next(c["lam1"] for c in out["counts"] if (c["p"], c["q"], c["n"])
                                    == (p, q, 2))
        name = "Clifford torus" if p == q else f"Otsuki torus {p}/{q}"
        fig.text(0.16 + 0.325 * col, 0.835, f"{name}: winding {p}", ha="center", fontsize=12,
                 fontweight="bold", color=INK)
        k = 2 * p - 1
        fig.text(0.16 + 0.325 * col, 0.435, f"{k} eigenvalue{'s' if k > 1 else ''} below 2, "
                 f"λ₁ = {lam:.3f}", ha="center", fontsize=10.5, color=INK2)

    ax = fig.add_axes([0.05, 0.08, 0.265, 0.28])
    R = out["rotation"]
    p, q = R["p"], R["q"]
    ax.plot(R["lam"], np.array(R["rot"]) * q / (2 * np.pi), color=BLUE)
    lam = np.interp(np.arange(0, 6) * 2 * np.pi / q, R["rot"], R["lam"])
    ax.plot(lam[:p], np.arange(p), "o", ms=9, color=ORANGE, mec="white", mew=1.2, zorder=3,
            label="eigenvalues below 2")
    ax.plot(lam[p:], np.arange(p, 6), "o", ms=9, color=AQUA, mec="white", mew=1.2, zorder=3,
            label="eigenvalues from 2 on")
    ref_line(ax, 2, "n = 2", axis="x")
    ax.set(xlim=(-0.3, 8), ylim=(-0.3, 5.4), xlabel="λ",
           ylabel="turns of the solution (phase / 2π)", title="Why 2p − 1: Otsuki torus 3/5")
    ax.legend(loc="lower right", fontsize=9.5)

    ax = fig.add_axes([0.375, 0.08, 0.265, 0.28])
    for n, c, dx in ((2, BLUE, -0.16), (3, AQUA, 0), (5, ORANGE, 0.16)):
        d = [r for r in out["counts"] if r["n"] == n]
        ax.plot([r["p"] + dx for r in d], [r["below"] for r in d], "o", ms=8, color=c, mec="white",
                mew=1, label=f"n = {n}", zorder=3)
    ax.plot([0.6, 9.4], [0.2, 17.8], color=INK2, lw=1.3, ls=(0, (6, 4)), label="2p − 1")
    ax.set(xlabel="winding number p", ylabel="eigenvalues below n",
           xticks=range(1, 10), yticks=range(1, 19, 4),
           title=f"{len(out['counts'])} closed hypersurfaces, dimension 2, 3, 5", ylim=(0, 19))
    ax.legend(loc="upper left", fontsize=9.5)

    ax = fig.add_axes([0.70, 0.08, 0.28, 0.28])
    x = np.linspace(0.62, 2.1, 200)
    ax.plot(x, 2 / x ** 2, color=INK2, lw=1.6, label="Clifford torus")
    for q, c in ((1, AQUA), (2, ORANGE), (3, BLUE)):
        d = [r for r in out["cone"] if r["q"] == q]
        ax.plot([r["alpha"] for r in d], [r["lam"] for r in d], color=c, lw=2.4,
                label=f"{q} bulge{'s' if q > 1 else ''}")
    ref_line(ax, 2, "n = 2", side="right")
    ax.axvline(1, color=INK2, lw=1.3, ls=(0, (6, 4)))
    ax.annotate("α = 2π\n(round S³)", (1, 4.3), xytext=(6, 0), textcoords="offset points",
                va="top", fontsize=9.5, color=INK2)
    ax.set(xlim=(0.45, 2.15), ylim=(0, 4.4), xlabel="cone angle α / 2π",
           ylabel="lowest rotational eigenvalue", title="Embedded tori in cone spheres")
    ax.legend(loc="upper right", fontsize=9.5)
    save(fig, "m05_otsuki_winding")


if __name__ == "__main__":
    run("m05_otsuki_winding", compute, draw)
