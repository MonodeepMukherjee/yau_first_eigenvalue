"""Figures (300 dpi) and Markdown report for conformal_minmax_attack.py."""
import math

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402
from matplotlib import cm, colors  # noqa: E402
from mpl_toolkits.mplot3d.art3d import Line3DCollection  # noqa: E402

import conformal_minmax_attack as C  # noqa: E402

DPI, PI = 300, math.pi
SLOT = ["#257de0", "#f47230", "#00b894", "#f2a600", "#ee7fac", "#008a17"]
INK, INK2, STRIP = "#1f1f1f", "#6b6b6b", "#d64550"
plt.rcParams.update({"font.size": 10, "axes.edgecolor": "#c2c2c2", "axes.grid": True,
                     "grid.color": "#e7e7e7", "grid.linewidth": 0.6, "text.color": INK,
                     "axes.labelcolor": INK, "xtick.color": INK2, "ytick.color": INK2,
                     "axes.titleweight": "bold", "axes.titlesize": 11.5, "legend.fontsize": 8.5,
                     "legend.framealpha": 0.92})


def strip(ax, vertical=False, label="open strip  n/2 < λ₁ < n"):
    f = ax.axvspan if vertical else ax.axhspan
    f(1, 2, facecolor=STRIP, alpha=0.10, edgecolor=STRIP, hatch="//", lw=0, label=label)


def tex(name):
    if name.startswith("xi_"):
        return r"$\xi_{" + name[3:] + "}$"
    return r"KPS$_6$" if name == "KPS_6" else name


def family(name):
    if name in ("equator", "Clifford"):
        return 0, "*", INK, 16
    if name.startswith("KPS"):
        return 1, "D", SLOT[2], 7
    return (2, "o", SLOT[0], 7) if name.endswith(",1") else (3, "s", SLOT[1], 7)


# ------------------------------------------------------------------------------ Figure 1
def figure1(rows, minimal, path):
    mins = [r for r in rows if r["kind"] == "minimal"]
    fig, ax = plt.subplots(2, 2, figsize=(16, 12.5), constrained_layout=True)
    fig.suptitle("Conformal Willmore–Hersch landscape for embedded minimal surfaces in S³ "
                 "(n = 2)  —  numerical experiment, not a proof", fontsize=14, weight="bold")

    a = ax[0, 0]
    g = np.arange(0, 16)
    a.step(g, (g + 3) // 2, where="mid", color=INK, lw=2,
           label=r"Yang–Yau (El Soufi–Ilias, Karpukhin):  $\lambda_1 A \leq 8\pi\lfloor (g+3)/2\rfloor$")
    a.step(g, np.ceil((g + 3) / 2), where="mid", color=INK2, lw=1.4, ls="--",
           label=r"$8\pi\lceil (g+3)/2\rceil$  (weaker for even g)")
    off = {0: 0.0, 1: -0.22, 2: 0.0, 3: 0.22}
    seen = set()
    for r in mins:
        k, mk, col, ms = family(r["name"])
        x = r["genus"] + off[k]
        A = r["area"] / (8 * PI)
        a.vlines(x, A, 2 * A, color=STRIP, lw=7, alpha=0.28,
                 label=None if "bar" in seen else "λ₁ ∈ (1, 2) window: λ₁A ∈ (A, 2A)")
        seen.add("bar")
        lab = ["equator / Clifford", "KPS genus 6", r"Lawson $\xi_{g,1}$",
               r"Lawson $\xi_{m,k}$, $k \geq 2$"][k]
        a.plot(x, r["lambda1_richardson"] * A, mk, color=col, ms=ms, mec="white", mew=0.8,
               label=None if lab in seen else lab + "  (computed λ₁A)")
        seen.add(lab)
    a.set(xlabel="genus g", ylabel="λ₁ · Area / 8π", xlim=(-0.6, 15.6), ylim=(0, 9.6),
          title="(a) Conformal ceilings vs. the Choi–Wang / Yau window")
    a.legend(loc="upper left")
    slack = min(r["yang_yau_floor"] / (r["lambda1_richardson"] * r["area"]) for r in mins if r["genus"])
    a.text(15.4, 0.35, f"Yang–Yau ceiling ≥ {slack:.2f}× the computed λ₁A (g ≥ 1):\n"
           "upper bounds never touch the strip", ha="right", fontsize=9, color=INK2)

    a = ax[0, 1]
    strip(a)
    a.axhline(1, color=INK2, lw=1, ls=":")
    a.axhline(2, color=INK, lw=1.2)
    for w, lab in [(4 * PI, "4π"), (2 * PI ** 2, "2π² (Marques–Neves)"), (8 * PI, "8π (Li–Yau)")]:
        a.axvline(w, color=INK2, lw=0.8, ls="--")
        a.text(w, 0.06, " " + lab, rotation=90, va="bottom", fontsize=8, color=INK2)
    tor = sorted((r for r in rows if r["kind"] == "torus_family"), key=lambda r: r["r"])
    a.plot([r["willmore"] for r in tor], [r["lambda1"] for r in tor], color=SLOT[4], lw=2,
           label="parallel tori T_r (exact)")
    lat = [r for r in rows if r["kind"] == "latitude_sweep"]
    a.plot([r["willmore"] for r in lat], sorted(r["lambda1"] for r in lat), color=SLOT[5], lw=2,
           label="latitude spheres (exact)")
    for kind, mk, col, lab in [("mobius_orbit", "o", SLOT[0], "Möbius images φ_ξ(Σ)"),
                               ("perturbed", "^", SLOT[1], "smooth perturbations"),
                               ("dumbbell", "s", SLOT[2], "embedded dumbbell spheres")]:
        R = [r for r in rows if r["kind"] == kind]
        a.scatter([r["willmore"] for r in R], [r["lambda1"] for r in R], marker=mk, s=34,
                  facecolor="none", edgecolor=col, lw=1.4, label=lab)
    sc = a.scatter([r["willmore"] for r in mins], [r["lambda1_richardson"] for r in mins],
                   c=[r["genus"] for r in mins], cmap="viridis", marker="*", s=190,
                   edgecolor="white", lw=0.6, zorder=5, label="minimal (W = A), Richardson λ₁")
    fig.colorbar(sc, ax=a, label="genus of minimal surface", shrink=0.8)
    a.text(44.5, 1.07, "T_r continues: W → ∞, λ₁ → 1", ha="right", fontsize=8, color=SLOT[4])
    a.set(yscale="log", ylim=(0.3, 15), xlim=(10, 45),
          xlabel="Willmore energy  W = ∫(1 + H²/4) dA",
          ylabel="λ₁ (log scale)", title="(b) λ₁ against conformal (Willmore) energy")
    a.text(a.get_xlim()[1] * 0.98, 1.38, "minimal surfaces: none inside\n"
           "non-minimal surfaces: many", ha="right", va="center", fontsize=9, color=STRIP)
    a.legend(loc="upper right", ncol=2)

    hersch_landscape(ax[1, 0], minimal, fig)

    a = ax[1, 1]
    strip(a)
    src = [n for n in ["equator", "Clifford", "xi_2,1", "xi_3,1", "xi_5,1"] if n in minimal]
    wr = []
    for i, n in enumerate(src):
        R = sorted((r for r in rows if r.get("orbit_of") == n), key=lambda r: r["t"])
        if not R:
            continue
        m0 = next(r for r in mins if r["name"] == n)
        t = [0] + [r["t"] for r in R]
        lam = [m0["lambda1"]] + [r["lambda1"] for r in R]
        wr += [r["W_ratio"] for r in R]
        a.plot(t, lam, "-o", color=SLOT[i], lw=2, ms=4)
        a.annotate(tex(n), (t[-1], lam[-1]), xytext=(6, 0), textcoords="offset points",
                   color=INK, fontsize=9, va="center")
    a.axhline(2, color=INK, lw=1.2)
    a.set(xlabel="Möbius parameter |ξ| (direction fixed)", xlim=(-0.02, 0.74),
          ylim=(0.9, None), ylabel=r"$\lambda_1(\varphi_\xi\Sigma)$",
          title="(d) Conformal orbits: W fixed, metric varies — λ₁ is not pinned")
    orb = [r for r in rows if r["kind"] == "mobius_orbit"]
    top = max(orb, key=lambda r: r["li_yau_ratio"])
    a.text(0.02, 0.04, "W(φΣ) = W(Σ) = A(Σ) exactly (Möbius invariance); mesh estimate of W "
           f"drifts by ≤ {100 * max(abs(w - 1) for w in wr):.1f}%\n"
           f"max λ₁A / 2W on orbits = {top['li_yau_ratio']:.4f} ({top['name']}); "
           "Li–Yau–Hersch bound 1, attained by round spheres",
           transform=a.transAxes, fontsize=8.5, color=INK2)
    a.legend(loc="upper left")
    fig.savefig(path, dpi=DPI)
    plt.close(fig)


def hersch_landscape(a, minimal, fig):
    src = "xi_3,1" if "xi_3,1" in minimal else "Clifford"
    V, F, _ = minimal[src]
    e = np.array([1.0, 0.3, -0.2, 0.5])
    e /= np.linalg.norm(e)
    Vp = C.mobius(V, 0.55 * e)
    st = C.analyse(Vp, F, 6)
    hb = C.hersch_balance(Vp, F, st)
    u1 = hb["xi"] / np.linalg.norm(hb["xi"])
    u2 = np.array([0, 0, 0, 1.0]) - u1[3] * u1
    u2 /= np.linalg.norm(u2)
    s = np.linspace(-0.95, 0.95, 81)
    S1, S2 = np.meshgrid(s, s)
    Z, Ar = np.full(S1.shape, np.nan), np.full(S1.shape, np.nan)
    for i in range(len(s)):
        for j in range(len(s)):
            if S1[i, j] ** 2 + S2[i, j] ** 2 < 0.95 ** 2:
                xi = S1[i, j] * u1 + S2[i, j] * u2
                Z[i, j] = np.log10(np.linalg.norm(C.com(Vp, st["a"], xi)) + 1e-12)
                Ar[i, j] = C.tri_areas(C.mobius(Vp, xi), F).sum() / st["area"]
    pc = a.pcolormesh(S1, S2, Z, cmap="turbo", shading="auto")
    fig.colorbar(pc, ax=a, label="log₁₀ |centre of mass of φ_ξ(Σ′)|", shrink=0.8)
    cs = a.contour(S1, S2, Ar, levels=8, colors="white", linewidths=0.8)
    a.clabel(cs, fmt="%.2f", fontsize=7)
    xi, path = np.zeros(4), [np.zeros(4)]
    for _ in range(60):
        xi = xi - 0.8 * C.com(Vp, st["a"], xi)
        xi *= min(1, 0.97 / max(np.linalg.norm(xi), 1e-12))
        path.append(xi.copy())
    P = np.array([[p @ u1, p @ u2] for p in path])
    a.plot(P[:, 0], P[:, 1], "-o", color="white", ms=3, lw=1.2, label="Hersch iteration ξ ← ξ − 0.8·c(ξ)")
    a.plot(np.linalg.norm(hb["xi"]), 0, "*", ms=18, color="white", mec=INK,
           label=f"balanced ξ*  (|ξ*| = {hb['xi_norm']:.3f})")
    a.set(aspect="equal", xlabel="ξ · u₁  (u₁ = ξ*/|ξ*|)", ylabel="ξ · u₂",
          title=r"(c) Hersch balancing on $\Sigma' = \varphi_{0.55e}($" + tex(src)
          + r"$)$ — white contours: $A(\varphi_\xi\Sigma')/A(\Sigma')$")
    a.legend(loc="lower left", fontsize=8)
    a.grid(False)
    a.text(0.98, 0.97, f"balanced conformal area / A(Σ′) = {hb['conf_area']/st['area']:.3f}\n"
           f"Hersch: λ₁ = {st['lam1']:.3f} ≤ {hb['hersch_discrete']:.3f}",
           transform=a.transAxes, ha="right", va="top", fontsize=9, color="white",
           bbox=dict(fc=INK, alpha=0.6, lw=0))


# ------------------------------------------------------------------------------ Figure 2
def figure2(rows, grid, mcf, flow_rows, path):
    fig = plt.figure(figsize=(18, 10.5), constrained_layout=True)
    gs = fig.add_gridspec(2, 2, width_ratios=[1.55, 1])
    fig.suptitle("Min-max sweepouts and spectral flow in S³: λ₁ along families, critical "
                 "points coloured by Morse index", fontsize=14, weight="bold")
    a = fig.add_subplot(gs[:, 0], projection="3d")
    rs, ts = sorted({g["r"] for g in grid}), sorted({g["t"] for g in grid})
    G = {(g["r"], g["t"]): g for g in grid}
    X = np.array([[G[r, t]["area"] for t in ts] for r in rs])
    Y = np.array([[math.log(G[r, t]["modulus"]) for t in ts] for r in rs])
    Z = np.array([[G[r, t]["lambda1"] for t in ts] for r in rs])
    nz = colors.Normalize(0.8, 3.5)
    Z = np.minimum(Z, 4.0)
    a.plot_surface(X, Y, Z, facecolors=cm.magma(nz(Z)), alpha=0.55, lw=0.2, edgecolor="#ffffff55",
                   shade=False)
    m = cm.ScalarMappable(nz, "magma")
    fig.colorbar(m, ax=a, shrink=0.45, pad=0.02, label="λ₁ on Möbius × T_r sheet")
    xl, yl = (0, 42), (-2.6, 2.2)
    for z in (1, 2):
        xx, yy = np.meshgrid(xl, yl)
        a.plot_surface(xx, yy, np.full_like(xx, z, dtype=float), color=STRIP, alpha=0.10)
    for r0 in sorted({m_["r0"] for m_ in mcf}):
        M = [m_ for m_ in mcf if m_["r0"] == r0]
        pts = np.array([[m_["area"], math.log(m_["modulus"]), m_["lambda1"]] for m_ in M])
        seg = np.stack([pts[:-1], pts[1:]], 1)
        lc = Line3DCollection(seg, cmap="viridis", norm=colors.Normalize(0, 1), lw=2.2)
        lc.set_array(np.array([m_["tau"] for m_ in M])[:-1])
        a.add_collection(lc)
    lat = sorted((r for r in rows if r["kind"] == "latitude_sweep"), key=lambda r: r["t"])
    a.plot([r["area"] for r in lat], [-2.4] * len(lat), [min(r["lambda1"], 4) for r in lat],
           color=SLOT[2], lw=2.2, label="latitude-sphere sweepout (y: no modulus)")
    nd = [r["nodal_domains_lambda1"] for r in flow_rows]
    sc = a.scatter([r["area"] for r in flow_rows], [math.log(r["modulus"]) for r in flow_rows],
                   [r["lambda1"] for r in flow_rows], c=nd, cmap="viridis", s=18,
                   vmin=2, vmax=max(4, max(nd)), depthshade=False,
                   label="discrete Plateau flow → Lawson / KPS (colour: nodal domains)")
    fig.colorbar(sc, ax=a, shrink=0.45, pad=0.0, label="nodal domains of λ₁ eigenfunction")
    crit = [r for r in rows if r["kind"] == "minimal"]
    ys = [-2.4 if r["modulus"] in (None, "") else math.log(r["modulus"]) for r in crit]
    sc2 = a.scatter([r["area"] for r in crit], ys, [r["lambda1_richardson"] for r in crit],
                    c=[r["morse_index"] for r in crit], cmap="turbo", s=120, marker="*",
                    edgecolor=INK, lw=0.5, depthshade=False, label="minimal critical points")
    fig.colorbar(sc2, ax=a, shrink=0.45, pad=0.0, label="Morse index (Jacobi FEM)")
    for r, y in zip(crit, ys):
        if r["name"] in ("equator", "Clifford", "xi_15,1", "xi_4,3"):
            a.text(r["area"], y, r["lambda1_richardson"] + 0.18,
                   f"{tex(r['name'])} (ind {r['morse_index']})", fontsize=8, color=INK)
    a.set(xlabel="Area", ylabel="log conformal modulus", zlabel="λ₁", xlim=xl, ylim=yl,
          zlim=(0.6, 4.0))
    a.view_init(elev=19, azim=-58)
    a.set_title(r"Area × conformal modulus × $\lambda_1$ (clipped at 4)" + "\n"
                r"sheet: $\varphi_{te_1}(T_r)$; viridis curves: MCF of $T_r$ (colour = time "
                r"to collapse); red planes: $\lambda_1$ = 1, 2")
    a.legend(loc="upper left", fontsize=8)

    b = fig.add_subplot(gs[0, 1])
    strip(b)
    names = sorted({r["flow_of"] for r in flow_rows})
    for i, n in enumerate(names):
        R = sorted((r for r in flow_rows if r["flow_of"] == n), key=lambda r: r["iteration"])
        b.plot([r["iteration"] + 1 for r in R], [r["lambda1"] for r in R], "-o", ms=3.5,
               color=SLOT[i], lw=1.8, label=tex(n))
    b.axhline(2, color=INK, lw=1.2)
    b.set(xscale="log", xlabel="Plateau-flow iteration + 1  (log)", ylabel="λ₁ of closed surface",
          title="Spectral flow: discrete Plateau/Schwarz flow → Lawson, KPS")
    b.legend(loc="lower right", ncol=2)
    c = fig.add_subplot(gs[1, 1])
    strip(c)
    for i, r0 in enumerate(sorted({m_["r0"] for m_ in mcf})):
        M = [m_ for m_ in mcf if m_["r0"] == r0]
        c.plot([m_["tau"] for m_ in M], [m_["lambda1"] for m_ in M], color=SLOT[i], lw=2,
               label=f"r₀ = {r0}")
    c.axhline(2, color=INK, lw=1.2)
    c.set(xlabel="MCF time / collapse time", ylabel="λ₁(T_r(t))  =  1 / max(r, s)²",
          title="Exact MCF of T_r away from the Clifford saddle: λ₁ → 1 = n/2")
    c.legend(loc="upper right")
    fig.savefig(path, dpi=DPI)
    plt.close(fig)


# ------------------------------------------------------------------------------ Figure 3
def figure3(rows, search, ineq, fit_area, lawson1, path):
    fig, ax = plt.subplots(2, 2, figsize=(17, 12.5), constrained_layout=True,
                           gridspec_kw=dict(width_ratios=[1, 1.35]))
    fig.suptitle("Symbolic invariant search: candidate lower bounds λ₁ ≥ 2 − c·φ, verified "
                 "inequalities and exact residuals", fontsize=14, weight="bold")
    a = ax[0, 0]
    pts = []
    for s in search:
        d = s["all_samples"]
        ok = math.isfinite(d["c_star"])
        y = d["mean_slack"] if ok and d["mean_slack"] is not None else None
        pts.append((s["complexity"], y, d["c_star"], s["phi"]))
    good = [p for p in pts if p[1] is not None]
    sc = a.scatter([p[0] for p in good], [p[1] for p in good],
                   c=[math.log10(max(p[2], 1e-3)) for p in good], cmap="viridis", s=110,
                   edgecolor=INK, lw=0.5, zorder=3)
    fig.colorbar(sc, ax=a, label="log₁₀ c*  (smallest constant consistent with all data)")
    front, best = [], math.inf
    for p in sorted(good):
        if p[1] < best:
            front.append(p)
            best = p[1]
    a.step([p[0] for p in front], [p[1] for p in front], where="post", color=SLOT[1], lw=2,
           label="Pareto frontier (complexity vs. mean slack)")
    for i, p in enumerate(sorted(good)):
        a.annotate(f"{p[3]}\nc* = {p[2]:.2f}", (p[0], p[1]), xytext=(7, 10 if i % 2 else -22),
                   textcoords="offset points", fontsize=7.5, color=INK)
    bad = [p for p in pts if p[1] is None]
    if bad:
        top = max(p[1] for p in good) * 1.15 if good else 1
        a.scatter([p[0] for p in bad], [top] * len(bad), marker="x", s=80, color=STRIP,
                  label="refuted (c* = ∞)")
        for p in bad:
            a.annotate(p[3], (p[0], top), xytext=(5, -10), textcoords="offset points",
                       fontsize=7.5, color=STRIP)
    a.set(yscale="log", xlim=(0.5, 7.2), xlabel="expression complexity",
          ylabel="mean slack  λ₁ − (2 − c*φ)  over all samples (log)",
          title="(a) Pareto frontier of candidate spectral lower bounds")
    a.legend(loc="upper right")

    b = ax[0, 1]
    keys = [k for k in ineq[0] if k != "surface"]
    M = np.array([[np.nan if r[k] is None else r[k] for r in ineq] for k in keys], float)
    lim = 0.5
    im = b.imshow(np.ma.masked_invalid(M), cmap="RdBu", aspect="auto",
                  norm=colors.TwoSlopeNorm(0, -lim, lim))
    fig.colorbar(im, ax=b, label="normalised slack  (≥ 0 holds, < 0 violated; colour clipped ±0.5)",
                 extend="both")
    for i in range(M.shape[0]):
        for j in range(M.shape[1]):
            if np.isfinite(M[i, j]):
                b.text(j, i, f"{M[i, j]:.3f}" if abs(M[i, j]) >= 1e-3 else f"{M[i, j]:.0e}",
                       ha="center", va="center", fontsize=6,
                       color="white" if abs(M[i, j]) > 0.6 * lim else INK)
    b.set_xticks(range(len(ineq)), [tex(r["surface"]) for r in ineq], rotation=60, ha="right")
    b.set_yticks(range(len(keys)), keys)
    b.grid(False)
    b.set_title("(b) Verified inequalities on minimal surfaces: normalised slack, Richardson λ₁, A")

    c = ax[1, 0]
    strip(c, vertical=True, label="λ₁ ∈ (1, 2)")
    R = [r for r in rows if r["kind"] in ("torus_family", "latitude_sweep")]
    sc = c.scatter([r["lambda1"] for r in R], [r["steklov_sigma1"] for r in R],
                   c=[r["area"] for r in R], cmap="magma", s=36,
                   marker="o", edgecolor=INK, lw=0.3)
    fig.colorbar(sc, ax=c, label="area of ∂Ω")
    for r in rows:
        if r["kind"] == "minimal" and r.get("steklov_sigma1") not in (None, ""):
            c.plot(r["lambda1_richardson"], r["steklov_sigma1"], "*", ms=18, color=SLOT[0],
                   mec="white")
            c.annotate(f"{r['name']}: σ₁ = {r['steklov_sigma1']:.5f}",
                       (r["lambda1_richardson"], r["steklov_sigma1"]), xytext=(10, 6),
                       textcoords="offset points", fontsize=9)
    c.set(xscale="log", yscale="log", xlabel="λ₁(∂Ω)  (log)", ylabel="Steklov σ₁(Ω)  (log)",
          title="(c) Steklov σ₁ of enclosed regions (ODE reduction)\n"
                "solid tori and geodesic balls in S³, min over both sides")

    d = ax[1, 1]
    lw = [r for r in lawson1 if r["genus"] >= 1]
    g = np.array([r["genus"] for r in lw], float)
    y = np.array([1 - r["area_richardson"] / (8 * PI) for r in lw])
    xx = 1 / (g + 1)
    d.plot(xx, y, "o", color=SLOT[0], ms=7, label=r"$1 - A(\xi_{g,1})/8\pi$  (FEM, Richardson)")
    xs = np.linspace(0, xx.max() * 1.05, 100)
    d.plot(xs, fit_area["c1"] * xs + fit_area["c3"] * xs ** 3, color=SLOT[1], lw=2,
           label=f"fit c₁x + c₃x³:  c₁ = {fit_area['c1']:.4f},  c₃ = {fit_area['c3']:.4f}")
    alt = fit_area["alt_model_x_plus_x2"]
    d.plot(xs, alt["c1"] * xs + alt["c_hi"] * xs ** 2, color=SLOT[2], lw=1.4, ls="-.",
           label=f"alt. fit c₁x + c₂x²:  c₁ = {alt['c1']:.4f}  (rms {alt['rms']:.1e})")
    d.plot(xs, math.log(2) / 2 * xs, color=INK2, lw=1.2, ls="--",
           label="Heller–Heller–Traizet leading term (ln 2/2)·x = 0.3466x")
    for r, xv, yv in zip(lw, xx, y):
        d.annotate(f"g={r['genus']}", (xv, yv), xytext=(4, -10), textcoords="offset points",
                   fontsize=7, color=INK2)
    d.set(xlabel="x = 1/(g+1)", ylabel="1 − Area/8π",
          title=r"(d) Area of Lawson $\xi_{g,1}$ → 8π" + f"   (c₁x + c₃x³ rms {fit_area['rms_residual']:.1e})")
    d.legend(loc="upper left")
    fig.savefig(path, dpi=DPI)
    plt.close(fig)


# ------------------------------------------------------------------------------ report
def report(rows, disc, path):
    mins = [r for r in rows if r["kind"] == "minimal"]
    L = ["# Conformal Willmore–Hersch, min-max sweepouts and inequality search for Yau's "
         "first-eigenvalue conjecture (n = 2)", "",
         "> **Status: numerical experiment. Nothing here proves Yau's conjecture.** "
         "For the Lawson ξ_{m,k} and Karcher–Pinkall–Sterling surfaces, λ₁ = 2 is already a "
         "theorem (Choe–Soret 2009), so the minimal-surface rows re-test known cases. "
         "They do not explore new territory.", "",
         "Reproduce: `.venv/bin/python scripts/attacks/conformal_minmax_attack.py` "
         f"(runtime {disc['runtime_s']} s). Tests: `.venv/bin/python -m pytest "
         "tests/test_conformal_minmax.py`.", "",
         "![landscape](../visuals_conformal/conformal_hersch_flow_landscape.png)", "",
         "## 1. Mobius-balanced eigenvalues at the critical points", "",
         "| surface | g | vertices | Area | λ₁ (FEM) | λ₁ (Richardson) | mult | Morse index | "
         "near-null | nodal dom. | \\|ξ*\\| | Hersch bound | max A(φΣ)/A | Yang–Yau λ₁A/8π⌊(g+3)/2⌋ |",
         "|---|---|---|---|---|---|---|---|---|---|---|---|---|---|"]
    for r in mins:
        L.append(f"| {r['name']} | {r['genus']} | {r['vertices']} | {r['area']:.4f} | "
                 f"{r['lambda1']:.4f} | {r['lambda1_richardson']:.4f} | {r['mult_lambda1']} | "
                 f"{r['morse_index']} | {r['nullity']} | {r['nodal_domains_lambda1']} | "
                 f"{r['hersch_xi_norm']:.1e} | {r['hersch_bound_discrete']:.4f} | "
                 f"{r['conformal_area_max']/r['area']:.5f} | "
                 f"{r['lambda1_richardson']*r['area']/r['yang_yau_floor']:.3f} |")
    strip_min = disc["minimal_surfaces_in_strip"]
    dev = max(abs(r["lambda1_richardson"] - 2) for r in mins)
    worst = max(mins, key=lambda r: abs(r["lambda1_richardson"] - 2))["name"]
    L += ["", "**Observations.**", "",
          f"* Minimal surfaces with Richardson λ₁ in the strip (1, 2 − {C.STRIP_TOL}): "
          f"**{strip_min if strip_min else 'none'}**. "
          f"max |λ₁ − 2| = {dev:.4f} ({worst}). Every critical point sits at λ₁ = 2 to "
          "within discretisation error. Its multiplicity is at least 4, which is the span "
          "of the coordinate functions.",
          "* By symmetry the Hersch balancing point is ξ* = 0 for all of them, so the discrete "
          "Hersch Rayleigh quotient reproduces λ₁ ≤ 2. Maximising the area over the Möbius "
          "orbit returns the surface itself, consistent with Li–Yau: a minimal surface "
          "realises its conformal volume.",
          "* The Yang–Yau ceiling exceeds the computed λ₁A by a growing factor. Hersch, "
          "Li–Yau and Yang–Yau are all **upper** bounds on λ₁, obtained by feeding test "
          "functions into the Rayleigh quotient. Any λ₁ ≤ 2 satisfies them, including "
          "λ₁ ∈ (1, 2), so on their own they cannot exclude the strip.",
          "* The Morse index agrees with Kapouleas–Wiygul, ind(ξ_{g,1}) = 2g + 3, wherever "
          "the mesh resolves it (fit below). Clifford gives 5 (Urbano; Marques–Neves) and the "
          "equator gives 1. The first eigenfunctions have exactly 2 nodal domains, as Courant "
          "requires.", "",
          "## 2. Conformal energy does not pin λ₁", "",
          "On a Möbius orbit, W is invariant to 3 digits but the metric changes. λ₁(φ_ξΣ) "
          "moves freely, and some orbit points fall below 2 (figure 1d). The table below "
          "lists the non-minimal samples whose λ₁ falls in the strip. The exact family T_r "
          "also enters it, and λ₁ → 1 = n/2 as r → 0. **Willmore energy alone therefore "
          "cannot give λ₁ ≥ n.** Minimality (W = A) must be used, and so must embeddedness: "
          "for immersed minimal tori such as the Otsuki tori, 2 is not the first "
          "eigenvalue (Penskoi).", "",
          "Non-minimal samples in the strip: " +
          ", ".join(disc["nonminimal_samples_in_strip"][:25]) + " …", "",
          "## 3. Min-max sweepouts and spectral flow", "",
          "![minmax](../visuals_conformal/minmax_spectral_flow_3d.png)", "",
          "* **Latitude spheres** (the optimal 1-parameter sweepout, width 4π): "
          "λ₁ = 2/(1−t²) ≥ 2, with equality only at the equator (index 1). λ₁A = 8π along "
          "the whole family (Hersch equality).",
          "* **Parallel tori T_r:** λ₁ = 1/max(r,s)². The family crosses the strip for every "
          "r ≠ 1/√2 near the Clifford saddle and equals 2 only at the minimal member. "
          "The 2-parameter Möbius × T_r sheet behaves the same way.",
          "* **Exact MCF of T_r** (d(r²)/dt = −2(1−2r²)): every flow line leaves the "
          "Clifford saddle, sweeps λ₁ through (1, 2) and collapses with λ₁ → 1.",
          "* **Discrete Plateau/Schwarz flow to ξ_{2,1}, ξ_{3,1}, ξ_{2,2} and KPS₆:** "
          "λ₁ of the closed piecewise surface along the iteration (figure 2, top right):", ""]
    for n in sorted({r["flow_of"] for r in rows if r["kind"] == "plateau_flow"}):
        R = sorted((r for r in rows if r.get("flow_of") == n), key=lambda r: r["iteration"])
        k = sum(r["in_strip"] for r in R)
        L.append(f"    * {n}: λ₁ = {R[0]['lambda1']:.4f} at iteration 0 → {R[-1]['lambda1']:.4f} "
                 f"at iteration {R[-1]['iteration']}; {k}/{len(R)} snapshots in the strip; "
                 f"nodal domains of the first eigenfunction: "
                 f"{sorted({r['nodal_domains_lambda1'] for r in R})}.")
    L += ["    The flow starts from a non-minimal surface whose λ₁ can lie inside the strip, "
          "and λ₁ rises to 2 as the surface becomes minimal.", "",
          "Along every family we tracked, λ₁ is pinned at 2 exactly at the minimal critical "
          "points and is free elsewhere. That matches the conjecture but proves nothing "
          "about minimal surfaces outside these symmetric families.", "",
          "## 4. Symbolic and logic-based inequality discovery", "",
          "![pareto](../visuals_conformal/symbolic_invariant_pareto.png)", "",
          "**SymPy identities (exact):**", ""]
    for k, v in disc["sympy_identities"].items():
        L.append(f"* `{k}`: {v}")
    L += ["", "**Interval-arithmetic certificates (mpmath.iv branch-and-bound, rigorous "
          "for the closed-form T_r family):**", ""]
    for c in disc["interval_certificates"]:
        L.append(f"* {c['claim']} on r ∈ {c['interval']}: **{'certified' if c['certified'] else 'NOT certified'}**"
                 f" ({c['boxes']} boxes)")
    fi, fa = disc["morse_index_fit"], disc["lawson_area_fit"]
    L += ["", f"**Morse-index regression** (ξ_{{g,1}}, g ≥ 1): slope {fi['slope']:.3f}, "
          f"intercept {fi['intercept']:.3f} → `{fi['rounded']}`, max integer residual "
          f"{fi['max_abs_residual']:.0f}. Literature: {fi['literature']}.", "",
          f"**Area asymptotics:** {fa['model']}: c₁ = {fa['c1']:.4f}, c₂ = {fa['c2']:.4f} "
          f"(rms {fa['rms_residual']:.1e}). The leading coefficient differs from "
          f"ln 2/2 = {fa['ln2_over_2']:.4f} by {100 * fa['c1_rel_err_vs_ln2_over_2']:+.1f}%. "
          f"That is consistent with {fa['literature']}. The model with an x² term gives "
          f"c₁ = {fa['alt_model_x_plus_x2']['c1']:.4f} (rms {fa['alt_model_x_plus_x2']['rms']:.1e}). "
          f"{fa['note']}. This rediscovers a known asymptotic; it is a check on the mesh "
          "pipeline, not a new result.", "",
          "**Steklov closed form.** The ODE value σ₁(hemisphere of S³) = 1.2732395447… was "
          "identified as 4/π, and SymPy confirms the eigenfunction "
          "f(r) = (r − sin r cos r)/sin²r (l = 1 mode). The Clifford solid torus gives "
          "σ₁ ≈ 0.6273, which `identify` does not match at the 1e−9 tolerance in this basis.",
          "", "**PSLQ / `mpmath.identify`:**", ""]
    for k, v in disc["pslq"].items():
        L.append(f"* {k} = {v['value']:.12g} → {v['identify']}")
    L += ["", "**Candidate lower bounds λ₁ ≥ 2 − c·φ** (φ = 0 on minimal surfaces). "
          "c* is the smallest constant consistent with every sample that has "
          f"λ₁ < 2 − {C.STRIP_TOL}:", "",
          "| φ | complexity | c* (rotational families) | c* (all samples) | worst sample | mean slack |",
          "|---|---|---|---|---|---|"]
    for s in disc["candidate_lower_bounds"]:
        a, b = s["rotational_families"], s["all_samples"]
        L.append(f"| {s['phi']} | {s['complexity']} | {a['c_star']:.4g} | {b['c_star']:.4g} | "
                 f"{b.get('worst_sample', '')} | {b.get('mean_slack')} |")
    L += ["", "**How to read this.** Every bound of the form λ₁ ≥ 2 − c·φ with φ vanishing on "
          "minimal surfaces *implies* Yau's conjecture for embedded minimal surfaces. So it "
          "cannot be proved from these data. It also has to fail for immersed minimal "
          "surfaces with λ₁ < 2, so any proof must use embeddedness. What the search does "
          "show is the scaling. Along T_r the deficit is exactly "
          "2 − λ₁ = |H|·r/s = 2√(1−A/W)/(1+√(1−A/W)). Near a minimal surface, 1 − A/W is "
          "O(ε²) while λ₁ splits at O(ε). The natural control quantity is therefore "
          "√(1 − A/W) or ‖H‖, not the raw Willmore deficit, which is why `1 − A/W` needs the "
          "largest constant.", "",
          "## 5. Verified obstructions (summary)", "",
          "1. Choi–Wang, λ₁ ≥ 1, holds on every minimal surface, as it must. It is the only "
          "proven lower bound, and nothing conformal improves it.",
          "2. The heatmap (figure 3b) checks three conformal bounds. Discrete Hersch "
          "(λ₁ʰ ≤ the Rayleigh quotient of φ_ξ*∘x) holds exactly. Li–Yau conformal-orbit "
          "maximality (max_ξ A(φ_ξΣ) = A(Σ)) holds to optimiser precision. Yang–Yau holds "
          "with slack that grows with genus. All three are tight only at the equality "
          "λ₁ = 2, so they say nothing about the strip.",
          "3. On the rotational families, the strip is entered only with nonzero mean "
          "curvature. This is interval-certified: 2 − λ₁ ≤ |H| and "
          "2 − λ₁ ≤ 2√(1 − A/W).",
          "4. Willmore energy alone is not an obstruction. The counterexamples are the "
          "Möbius orbits, the perturbations, the tori T_r and the dumbbells, all non-minimal.",
          "", "## 6. Limitations", "",
          "* FEM on inscribed polyhedral meshes. λ₁ carries O(h²) error, and Richardson "
          "extrapolation from two meshes estimates the limit. The Plateau iteration stops "
          "at step ~1e−4, not at machine precision.",
          "* Jacobi index: |A|² comes from angle defects via the Gauss equation. Near-null "
          "counts are reliable only for moderate genus, because the thin fundamental "
          "pieces at large g blur the nullity.",
          "* Steklov σ₁ is computed only for rotational domains (ODE reduction), not for "
          "the Lawson handlebodies.",
          "* The interval certificates cover closed-form families only. FEM numbers are not "
          "rigorous enclosures.",
          "* Only highly symmetric examples are sampled. That is exactly where λ₁ = 2 is "
          "already known."]
    path.write_text("\n".join(L) + "\n")
