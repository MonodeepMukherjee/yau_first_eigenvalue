"""Model 1: Scherk wings.  Which way do necks push the sheet modes of a desingularisation?

As k -> oo, xi_{m,k} tends to N = m+1 great spheres through one great circle: M = 2N hemisphere
pages.  The limit has lambda = 2 with multiplicity M+1, only 4 of which are coordinates.  The other
M-3 "relative" modes decide the race against Yau's value 2.  The Scherk core (period 2 pi alpha,
alpha = 1/(k+1)) shifts the effective spine of page mode c by delta, and lambda - 2 = 3 delta.

* Equal angles: harmonic functions on the core are sum_j c_j log|w - zeta^j|, zeta = e^{2 pi i/M},
  so delta_p = alpha (S_p - S_1), S_p = sum_{j=1}^{M-1} cos(2 pi p j/M) log|1 - zeta^j|.
* Two spheres crossing at any angle 2 phi (tilted Scherk tower, ends g = +-e^{+-i phi}):
  delta = alpha H(sin^2 phi), H(p) = -p log p - (1-p) log(1-p), the Shannon entropy.
Matched asymptotics (formal, leading order), compared with finite elements on xi_{m,k}.
The case M = 4, phi = pi/4 (3 log 2) was already in plans/; the rest is new here.
"""
import json
import os
from multiprocessing import Pool

import numpy as np
from gm_common import BLUE, GREEN, GREY, ORANGE, RED, RES, grid_tris, lawson, merge, plt, save, surf3d


def S(M, p):
    j = np.arange(1, M)
    return (np.cos(2 * np.pi * p * j / M) * np.log(2 * np.sin(np.pi * j / M))).sum()


def coef(M, p):
    return 3 * (S(M, p) - S(M, 1))


def tilted(phi):
    """delta/alpha from the log-potentials at the 4 ends (no entropy formula used)."""
    w = np.exp(1j * np.array([phi, np.pi - phi, np.pi + phi, -phi]))
    s = np.array([1, -1, 1, -1])
    u = -1j * s * w                                   # wing directions (Weierstrass residues)
    L = np.log(np.abs(w[0] - w[1:]))
    return (s[1:] * L).sum() - ((u[1:] * np.conj(u[0])).real * L).sum()


def H(p):
    return -p * np.log(p) - (1 - p) * np.log(1 - p)


CASES = [(m, k) for m in (1, 2, 3) for k in (5, 7, 9, 12)][::-1]
FINE = [(m, k) for k in (20, 14, 10, 7) for m in (3, 2, 1)]


def alternating_mode(mk):
    """Highest-shift mode (p = m+1) on one symmetry chamber, n = 12, 24, 48, Aitken extrapolated."""
    from lawson_spectrum import nd_spectra, solve_quad
    m, k = mk
    a, b, c = (nd_spectra(solve_quad(m, k, n), [np.array([0, 0, 1])], ["R", "S1", "S2"],
                          nev=2)[0]["eigenvalues"][0] for n in (12, 24, 48))
    ext = c - (c - b) ** 2 / ((c - b) - (b - a))
    return dict(m=m, k=k, scaled=(k + 1) * (ext - 2), raw=[(k + 1) * (v - 2) for v in (a, b, c)],
                pred=coef(2 * m + 2, m + 1))


def relative_modes(mk):
    """(k+1)(lambda - 2) of the 2m-1 non-coordinate modes near 2, Richardson over n = 12, 24."""
    from lawson_spectrum import coord_overlap, fem, lowest
    m, k = mk
    lam = []
    for n in (12, 24):
        X, T = lawson(m, k, n)
        F = fem(X, T)
        w, U = lowest(F["K"], F["M"], 2 * m + 6)
        ov = np.array(coord_overlap(X, F["M"], U))
        lam.append(np.sort(w[(ov < 0.5) & (w > 1)])[:2 * m - 1])
    ext = lam[1] + (lam[1] - lam[0]) / 3
    pred = sorted(coef(2 * m + 2, min(p, 2 * m + 2 - p)) for p in range(2, 2 * m + 1))
    return dict(m=m, k=k, scaled=(k + 1) * (ext - 2), raw_fine=(k + 1) * (lam[1] - 2), pred=pred)


def main():
    phi = np.linspace(0.01, np.pi / 2 - 0.01, 400)
    err = max(abs(tilted(f) - H(np.sin(f) ** 2)) for f in phi)
    minc = {N: min(coef(2 * N, p) for p in range(2, N + 1)) for N in range(2, 201)}
    # The solves take ~3 min; REPLOT=1 redraws from the saved JSON.
    if os.environ.get("REPLOT"):
        old = json.loads((RES / "m01_scherk_entropy.json").read_text())
        rows, fine = old["comparison"], old["alternating_mode_fine"]
    else:
        with Pool(4) as pool:
            rows = pool.map(relative_modes, CASES, chunksize=1)
            fine = pool.map(alternating_mode, FINE, chunksize=1)
    limits = {}
    for m in (1, 2, 3):
        R = [r for r in fine if r["m"] == m]
        limits[m] = dict(pred=R[0]["pred"], fit_limit=np.polyfit(
            [1 / (r["k"] + 1) for r in R], [r["scaled"] for r in R], 2)[-1])
    fig = plt.figure(figsize=(14, 8.4))
    ax = fig.add_subplot(2, 3, 1, projection="3d")
    parts = []
    r, t = np.meshgrid(np.linspace(0, 1, 60), np.linspace(0, 2 * np.pi, 193), indexing="ij")
    w = (r * np.exp(1j * t)).ravel()
    with np.errstate(divide="ignore", invalid="ignore"):
        x, y = np.log(np.abs((1 + w) / (1 - w))), np.log(np.abs((w + 1j) / (w - 1j)))
        z = np.angle((1 + w ** 2) / (1 - w ** 2))
    for q in range(-1, 3):                  # disc |w| < 1 and its reflections in z = pi/2 + pi Z
        Y = np.nan_to_num(np.c_[x, y, q * np.pi + (-1) ** q * z], posinf=99, neginf=-99)
        parts.append((Y, grid_tris(60, 193), Y[:, 2]))
    Y, T, c = merge(parts)
    T = T[(np.abs(Y[T][:, :, :2]) < 2.6).all((1, 2))]
    surf3d(ax, Y - [0, 0, np.pi / 2], T, c, "coolwarm", cut=99)
    ax.view_init(22, 28)
    ax.set_title("Scherk tower: the core where\ntwo sheets are glued")
    ax = fig.add_subplot(2, 3, 2, projection="3d")
    parts = []
    th, ps = (g.ravel() for g in np.meshgrid(np.linspace(0, np.pi, 31), np.linspace(0, 1, 16),
                                             indexing="ij"))
    for j in range(6):
        a = np.pi * j / 3 + 0.2
        Y = np.c_[ps * np.sin(th) * np.cos(a), ps * np.sin(th) * np.sin(a), ps * np.cos(th)]
        parts.append((Y, grid_tris(31, 16), (-1) ** j * ps * np.sin(th)))
    surf3d(ax, *merge(parts), "coolwarm", -1.2, 1.2)
    ax.view_init(28, 20)
    ax.set_title("Schematic: 6-page open book,\nalternating mode (red +, blue −)")
    ax = fig.add_subplot(2, 3, 3)
    ax.plot(np.degrees(2 * phi), 3 * H(np.sin(phi) ** 2), color=BLUE, lw=2, label="3·H(sin²φ)")
    pp = phi[::25]
    ax.plot(np.degrees(2 * pp), [3 * tilted(f) for f in pp], "o", ms=4, color=ORANGE,
            label="log-potential sum")
    ax.set(xlabel="crossing angle 2φ of two great spheres (degrees)", ylabel="(λ − 2)/α",
           title="Tilted crossing: the shift is an entropy, > 0")
    ax.legend()
    for i, m in enumerate((1, 2, 3)):
        ax = fig.add_subplot(2, 3, 4 + i)
        R = [r for r in rows if r["m"] == m]
        for j in range(2 * m - 1):
            ax.plot([1 / (r["k"] + 1) for r in R], [r["scaled"][j] for r in R], "o", ms=4,
                    color=BLUE, alpha=0.45, label="full surface, n = 12, 24" if j == 0 else None)
        A = [r for r in fine if r["m"] == m]
        ax.plot([1 / (r["k"] + 1) for r in A], [r["scaled"] for r in A], "D", ms=6, color=GREEN,
                label="alternating mode, chamber n ≤ 48")
        for j, c in enumerate(sorted(set(np.round(R[0]["pred"], 9)))):
            ax.axhline(c, color=RED, ls="--", lw=1.2, label="prediction, k → ∞" if j == 0 else None)
        ax.axhline(0, color=GREY, lw=1)
        ax.set(xlim=(0, None), ylim=(-0.3, None), xlabel="1/(k+1)", ylabel="(k+1)(λ − 2)",
               title=f"Relative modes of ξ_({m},k): {2 * m - 1}")
        ax.legend(loc="lower right")
    fig.suptitle("Model 1. Scherk necks push every relative sheet mode above 2 (leading order)",
                 fontsize=14)
    fig.tight_layout()
    save("m01_scherk_entropy", dict(
        entropy_identity_max_error=err, min_coefficient_over_modes_by_N=minc,
        all_equal_angle_shifts_positive=min(minc.values()) > 0, comparison=rows,
        alternating_mode_fine=fine, alternating_mode_limits=limits,
        status="formal leading-order asymptotics; positivity checked for N = 2..200 only"), fig)
    print(err, min(minc.values()), limits)
    print([(r["m"], r["k"], np.round(r["scaled"], 3)) for r in fine])

if __name__ == "__main__":
    main()
