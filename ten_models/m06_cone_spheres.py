"""Model 6.  Lawson-type surfaces in cone spheres: the bound holds exactly up to cone angle 2 pi.

S^3(alpha, beta) is the join of two circles of lengths alpha and beta: a round metric with cone
angles alpha and beta along two great circles.  It has curvature >= 1 iff alpha, beta <= 2 pi.
Put N1 points P_i on one circle and N2 points Q_j on the other (N1, N2 >= 4 even), span the geodesic
quadrilaterals P_i Q_j P_{i+1} Q_{j+1}, i + j even, by Plateau discs.  Together they form a closed
embedded minimal surface; alpha = beta = 2 pi gives Lawson's surfaces.

Theorem.  lambda_1 >= 2 if and only if alpha <= 2 pi and beta <= 2 pi.

One quadrilateral suffices for the numerics: moving one step along the P-circle multiplies f by
e^{i phi}, one step along the Q-circle by e^{i psi}, with phi = 2 pi p/N1 and psi = 2 pi q/N2.
"""
import numpy as np
from common import (AQUA, BLUE, DIV, INK, INK2, ORANGE, fem, figure, ref_line, render_mesh, run,
                    save, stereo)
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import eigsh


def quad(alpha, beta, N1, N2, n):
    """Plateau disc of one quadrilateral; angles alpha, beta in units of 2 pi."""
    import lawson_spectrum as ls
    k, m = N1 / (2 * alpha) - 1, N2 / (2 * beta) - 1  # half-angles a = pi alpha/N1, b = pi beta/N2
    return ls.solve_quad(m, k, n)


def gluing(UV):
    """Node pairs (source, image): T1 maps (s, 0) to (1-s, 1), T2 maps (0, t) to (1, 1-t)."""
    key = {tuple(u): i for i, u in enumerate(np.round(UV, 6))}
    s = np.unique(np.round(UV[UV[:, 1] == 0, 0], 6))
    return (np.array([(key[x, 0.0], key[round(1 - x, 6), 1.0]) for x in s]),
            np.array([(key[0.0, x], key[1.0, round(1 - x, 6)]) for x in s]))


def bloch(q, phi, psi, nev=2, vectors=False):
    """Lowest eigenvalues of the quadrilateral with Bloch phases."""
    K, M, _ = fem(q.X, q.T)
    n = len(q.X)
    col, ph = np.arange(n), np.ones(n, complex)
    e1, e2 = gluing(q.UV)
    zero = np.zeros(n, bool)
    if abs(np.exp(2j * psi) - 1) > 1e-9:              # P-type corners rotate into themselves
        zero[[e1[0, 0], e1[0, 1]]] = True
    if abs(np.exp(2j * phi) - 1) > 1e-9:              # Q-type corners
        zero[[e1[-1, 0], e1[-1, 1]]] = True
    for e, t in ((e1, phi + psi), (e2, phi - psi)):
        for a, b in e[1:-1]:
            col[b], ph[b] = a, np.exp(1j * t)
    (p1, p2), (q1, q2) = e1[0], e1[-1]
    col[p2], ph[p2] = p1, np.exp(1j * (phi + psi))
    col[q2], ph[q2] = q1, np.exp(1j * (phi + psi))
    keep = ~zero
    used, idx = np.unique(col[keep], return_inverse=True)
    P = coo_matrix((ph[keep], (np.flatnonzero(keep), idx)), (n, len(used))).tocsr()
    if np.abs(P.data.imag).max() < 1e-12:
        P = P.real
    v, u = eigsh((P.conj().T @ K @ P).tocsc(), k=nev, M=(P.conj().T @ M @ P).tocsc(), sigma=-0.2)
    o = np.argsort(v)
    return (v[o], P @ u[:, o]) if vectors else v[o]


def sectors(N1, N2):
    """Representatives of (p, q) up to signs and (p, q) ~ (p + N1/2, q + N2/2)."""
    out = set()
    for p in range(N1 // 2 + 1):
        for q in range(N2 // 2 + 1):
            out.add(min((p, q), (N1 // 2 - p, N2 // 2 - q)))
    return sorted(out)


def lambda1(q, N1, N2):
    """First non-zero eigenvalue of the closed surface and its sector."""
    best = []
    for p, r in sectors(N1, N2):
        v = bloch(q, 2 * np.pi * p / N1, 2 * np.pi * r / N2)
        best.append((v[1] if (p, r) == (0, 0) else v[0], p, r))
    return min(best)


def point(arg):
    alpha, beta, N1, N2 = arg
    v = [lambda1(quad(alpha, beta, N1, N2, n), N1, N2) for n in (8, 16)]
    return dict(alpha=alpha, beta=beta, N1=N1, N2=N2, sector=v[1][1:],
                lam=(4 * v[1][0] - v[0][0]) / 3, raw=[x[0] for x in v])


def chamber(q):
    """The piece of the surface in one mirror chamber: two quarter discs glued along P1 Q1.
    Returns positions, triangles and flat coordinates: a square with corners P = (0, 0), Q = (1, 0)
    and the two disc centres (1/2, +-1/2), whose four sides lie on the four mirrors."""
    s, t = q.UV.T
    c = q.UV[q.T].mean(1)
    a, b = c[:, 1] < np.minimum(c[:, 0], 1 - c[:, 0]), c[:, 1] > np.maximum(c[:, 0], 1 - c[:, 0])
    # rotation taking P2, Q2 to P1, Q1 moves the second quarter next to the first
    X = q.X
    th, ph = np.arctan2(X[:, 1], X[:, 0]), np.arctan2(X[:, 3], X[:, 2])
    r = np.arctan2(np.hypot(X[:, 0], X[:, 1]), np.hypot(X[:, 2], X[:, 3]))
    A, B = np.abs(th[np.argmin(np.abs(s) + np.abs(t))]), np.abs(ph[np.argmin(np.abs(s - 1) + t)])
    th[(s == 1) & (t == 0) | (s == 0) & (t == 1)] = 0
    Y = np.stack([np.sin(r) * np.cos(th - 2 * A), np.sin(r) * np.sin(th - 2 * A),
                  np.cos(r) * np.cos(ph - 2 * B), np.cos(r) * np.sin(ph - 2 * B)], 1)
    n = len(X)
    glue = np.arange(2 * n)
    for i, j in gluing(q.UV)[0]:
        glue[n + j] = i
    used, T = np.unique(glue[np.vstack([q.T[a], q.T[b] + n])], return_inverse=True)
    V = np.vstack([X, Y])[used]
    flat = np.vstack([q.UV, np.c_[1 - s, t - 1]])[used]
    return V, T.reshape(-1, 3), flat


def neumann(q):
    V, T, flat = chamber(q)
    K, M, _ = fem(V, T)
    v, u = eigsh(K.tocsc(), k=2, M=M.tocsc(), sigma=-0.2)
    i = np.argmax(v)
    return v[i], u[:, i], T, flat


def upper_bound(alpha, N1, N2):
    """Rayleigh quotient of sin(r) e^{i theta/alpha}, which is single valued on the surface."""
    q = quad(alpha, 1, N1, N2, 16)
    K, M, _ = fem(q.X, q.T)
    r = np.hypot(q.X[:, 0], q.X[:, 1])
    z = q.X[:, 0] + 1j * q.X[:, 1]
    full = (z.conj() @ (K @ z)).real                  # |grad r|^2 + r^2 |grad theta|^2, r = sin(r)
    return (r @ (K @ r) + (full - r @ (K @ r)) / alpha ** 2) / (r @ (M @ r))


def compute():
    from multiprocessing import Pool
    g = np.round(np.linspace(0.6, 1.4, 17), 3)
    jobs = [(a, b, 6, 4) for a in g for b in g]
    line = np.round(np.linspace(0.6, 1.5, 19), 3)
    jobs += [(a, 1.0, N1, N2) for N1, N2 in ((4, 4), (6, 4), (6, 6), (8, 6)) for a in line]
    with Pool(3) as pool:
        res = pool.map(point, jobs, chunksize=8)
    grid, lines = res[:len(g) ** 2], res[len(g) ** 2:]
    wrong = [r for r in res if (r["lam"] >= 2 - 2e-3) != (max(r["alpha"], r["beta"]) <= 1)]
    edge = [abs(r["lam"] - 2) for r in res if max(r["alpha"], r["beta"]) == 1]
    inside = [r["lam"] for r in grid if max(r["alpha"], r["beta"]) < 1]
    outside = [r["lam"] for r in res if max(r["alpha"], r["beta"]) > 1]
    print(f"{len(res)} cone surfaces; contradicting the theorem: {len(wrong)}; max |lambda_1 - 2| "
          f"on the edge of the quadrant: {max(edge):.1e}; min inside {min(inside):.4f}; max "
          f"outside {max(outside):.4f}")
    mu = [neumann(quad(a, b, N1, N2, 12))[0] for N1, N2 in ((4, 4), (6, 4), (6, 6))
          for a in (0.6, 0.8, 1.0) for b in (0.6, 0.8, 1.0)]
    print(f"smallest Neumann eigenvalue of a chamber piece (alpha, beta <= 2 pi): {min(mu):.3f}")
    bound = [upper_bound(a, 6, 4) for a in line]
    return dict(g=g, grid=grid, line=line, lines=lines, violations=len(wrong), chamber_min=min(mu),
                bound=bound)


# --------------------------------------------------------------------------------------- figure
def closed_surface(alpha, beta, N1, N2, n=20):
    """The closed surface with both angles rescaled to total 2 pi, and its first eigenfunction."""
    q = quad(alpha, beta, N1, N2, n)
    _, p, r2 = lambda1(q, N1, N2)
    phi, psi = 2 * np.pi * p / N1, 2 * np.pi * r2 / N2
    v, U = bloch(q, phi, psi, 2, True)
    u = U[:, 1 if (p, r2) == (0, 0) else 0]
    X = q.X
    r = np.arctan2(np.hypot(X[:, 0], X[:, 1]), np.hypot(X[:, 2], X[:, 3]))
    th, ph = np.arctan2(X[:, 1], X[:, 0]) / alpha, np.arctan2(X[:, 3], X[:, 2]) / beta
    V, T, F = [], [], []
    for i in range(N1):
        for j in range(N2):
            if (i + j) % 2 == 0:
                a, b = th + 2 * np.pi * i / N1, ph + 2 * np.pi * j / N2
                T.append(q.T + len(V) * len(X))
                V.append(np.stack([np.sin(r) * np.cos(a), np.sin(r) * np.sin(a),
                                   np.cos(r) * np.cos(b), np.cos(r) * np.sin(b)], 1))
                F.append(u * np.exp(1j * (phi * i + psi * j)))
    F = np.concatenate(F)
    F = F * np.exp(-1j * np.angle((F ** 2).sum()) / 2)
    return np.vstack(V), np.vstack(T), F.real


def draw(out):
    fig = figure("6 · Lawson-type surfaces in spheres with cone angles",
                 "Put cone angles α and β along two linked great circles. The space has curvature "
                 "≥ 1 exactly when both are at most 2π. The same condition decides Yau's bound: "
                 "λ₁ ≥ 2 if α, β ≤ 2π,\nand λ₁ < 2 as soon as one of them is larger. Both "
                 "directions are proved.", (16, 10.8))
    view = (80, 16)
    for col, a in enumerate((0.75, 1.0, 1.3)):
        ax = fig.add_axes([0.02 + 0.325 * col, 0.445, 0.31, 0.38])
        V, T, f = closed_surface(a, 1.0, 6, 4)
        Y = stereo(V, 0)[:, [1, 2, 0]]
        m = np.abs(f).max()
        render_mesh(ax, Y, T, f, DIV, -m, m, view, ambient=0.5)
        lam = next(r["lam"] for r in out["lines"] if (r["N1"], r["N2"]) == (6, 4)
                   and abs(r["alpha"] - a) < 1e-9)
        fig.text(0.175 + 0.325 * col, 0.838,
                 "α = 2π (round S³)" if a == 1 else f"α = {a:g} · 2π",
                 ha="center", fontsize=12, fontweight="bold", color=INK)
        fig.text(0.175 + 0.325 * col, 0.428, f"genus 2, λ₁ = {lam:.3f}", ha="center",
                 fontsize=10.5, color=INK2)

    ax = fig.add_axes([0.05, 0.075, 0.255, 0.29])
    g = np.array(out["g"])
    Z = np.array([r["lam"] for r in out["grid"]]).reshape(len(g), len(g)).T
    im = ax.pcolormesh(g, g, Z, cmap=DIV.reversed(), vmin=0.8, vmax=3.2, shading="gouraud")
    ax.contour(g, g, Z, levels=[1.25, 1.5, 1.75, 2.5, 3], colors="white", linewidths=0.8)
    ax.plot([0.6, 1, 1], [1, 1, 0.6], color=INK, lw=2.2)
    ax.plot(1, 1, "o", ms=9, color=INK, mec="white", mew=1.4)
    ax.annotate("round S³", (1, 1), xytext=(8, 6), textcoords="offset points", fontsize=10,
                color=INK)
    ax.text(0.8, 0.8, "λ₁ > 2", ha="center", color=INK, fontsize=11)
    ax.text(1.2, 1.24, "λ₁ < 2", ha="center", color=INK, fontsize=11)
    cb = fig.colorbar(im, ax=ax, fraction=0.05, pad=0.03, ticks=[1, 1.5, 2, 2.5, 3])
    cb.outline.set_visible(False)
    ax.set(xlabel="α / 2π", ylabel="β / 2π", title="λ₁ of the genus-2 surface")
    ax.grid(False)

    ax = fig.add_axes([0.40, 0.075, 0.27, 0.29])
    for (N1, N2), c, gen in (((4, 4), AQUA, 1), ((6, 4), BLUE, 2), ((8, 6), ORANGE, 6)):
        d = [r for r in out["lines"] if (r["N1"], r["N2"]) == (N1, N2)]
        ax.plot([r["alpha"] for r in d], [r["lam"] for r in d], color=c, label=f"genus {gen}")
    x, b = np.array(out["line"]), np.array(out["bound"])
    ax.plot(x[x >= 1], b[x >= 1], color=BLUE, lw=1.4, ls=(0, (2, 2)),
            label="proved upper bound, genus 2")
    ref_line(ax, 2, "n = 2", side="left", dy=-3)
    ax.axvline(1, color=INK2, lw=1.3, ls=(0, (6, 4)))
    ax.set(xlim=(0.6, 1.5), ylim=(0.8, 2.35), xlabel="α / 2π, with β = 2π", ylabel="λ₁",
           title="The kink sits at the round sphere")
    ax.legend(loc="lower left", fontsize=9.5)

    ax = fig.add_axes([0.725, 0.085, 0.25, 0.275])
    mu, u, T, flat = neumann(quad(1, 1, 6, 4, 24))
    x, y = 2 * flat[:, 0] - 1, 2 * flat[:, 1]         # corners P (-1, 0), Q (1, 0), centres (0, +-1)
    m = np.abs(u).max()
    ax.tripcolor(x, y, T, u, cmap=DIV, vmin=-m, vmax=m, shading="gouraud", rasterized=True)
    ax.tricontour(x, y, T, u, levels=[0], colors=[INK], linewidths=2)
    ax.plot([-1, 0, 1, 0, -1], [0, 1, 0, -1, 0], color=INK, lw=1.6)
    for i, name in enumerate(("θ = a", "φ = b", "φ = −b", "θ = −a")):
        px, py = 0.56 * (1 if i in (0, 3) else -1), 0.56 * (1 if i < 2 else -1)
        ax.text(px, py, "mirror " + name, rotation=-45 if i % 2 == 0 else 45, ha="center",
                va="center", fontsize=10, color=INK2)
    ax.text(-1.06, 0, "P", ha="right", va="center", fontsize=11, color=INK)
    ax.text(1.06, 0, "Q", ha="left", va="center", fontsize=11, color=INK)
    ax.set(xlim=(-1.25, 1.25), ylim=(-1.12, 1.12), aspect="equal", title="Why: one mirror chamber")
    ax.axis("off")
    ax.text(0.5, -0.05, "Two nodal domains cannot both touch all four mirrors.\nOne that misses a "
            f"mirror has eigenvalue ≥ 2 (here {mu:.2f}).", transform=ax.transAxes, ha="center",
            va="top", fontsize=10, color=INK2)
    save(fig, "m06_cone_spheres")


if __name__ == "__main__":
    run("m06_cone_spheres", compute, draw)
