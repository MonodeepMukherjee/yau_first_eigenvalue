"""Otsuki and Lawson minimal tori in S^3 as non-embedded controls for Yau's conjecture.

Otsuki profile (closed form): orbit radius w, w^2 = (1 + k cos 2t)/2, t = arclength, c = sqrt(1-k^2)/2,
theta' = c / (w (1-w^2)); closes after q periods (length q*pi) when int_0^pi theta' = 2 pi p/q.
"""
import json, sys
from math import gcd, pi, sqrt
from pathlib import Path
import numpy as np
from scipy.integrate import solve_ivp, quad
from scipy.linalg import eigh
from scipy.optimize import brentq
from scipy.special import ellipj, ellipk

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import style4k as S
NAD = 8 * pi**2 / sqrt(3)  # Nadirashvili: lambda_1 * Area on a torus


# ---------- Otsuki ----------
def wfun(t, k): return np.sqrt((1 + k * np.cos(2 * t)) / 2)


def dtheta(t, k):  # 1-w^2 = (1 - k cos 2t)/2
    return sqrt(1 - k * k) / (wfun(t, k) * (1 - k * np.cos(2 * t)))


def rot(k):  # Theta/(2 pi)
    return 2 * quad(dtheta, 0, pi / 2, args=(k,), epsabs=1e-13, epsrel=1e-13, limit=400,
                    points=[min(1.0, 3 * sqrt(1 - k))])[0] / (2 * pi)


def solve_k(p, q): return brentq(lambda k: rot(k) - p / q, 1e-6, 1 - 1e-9, xtol=1e-15)


def bloch(k, kappa, l=0, nev=4, M=48, vec=False):
    """Eigenvalues of -(w u')'/w + l^2 u/w^2, Bloch phase kappa per profile period. Fourier-Galerkin in
    sigma = int dt/w, where the equation is -u'' + l^2 u = lambda w^2 u and w = b dn(b sigma) has a wide
    analyticity strip even as k -> 1 (in t the coefficients nearly degenerate there)."""
    n, b, mm = 16 * M, sqrt((1 + k) / 2), 2 * k / (1 + k)
    s = 2 * ellipk(mm) / b
    f = np.fft.fft(b * b * ellipj(b * np.arange(n) * s / n, mm)[2]**2).real / n   # even: real symmetric
    m = np.arange(-M, M + 1)
    B = f[np.abs(m[:, None] - m[None, :])]
    nu = (kappa + 2 * pi * m) / s
    if vec:
        return nu, eigh(np.diag(nu**2 + l * l), B, subset_by_index=[0, 0])[1][:, 0]
    return eigh(np.diag(nu**2 + l * l), B, eigvals_only=True, subset_by_index=[0, nev - 1])


def shoot(k, kappa, lo, hi):
    """Independent check: Floquet discriminant by ODE shooting."""
    def D(lam):
        f = lambda t, y: [y[1] / wfun(t, k), -lam * wfun(t, k) * y[0],
                          y[3] / wfun(t, k), -lam * wfun(t, k) * y[2]]
        y = solve_ivp(f, (0, pi), [1, 0, 0, 1], method="DOP853", rtol=1e-12, atol=1e-13).y[:, -1]
        return y[0] + y[3] - 2 * np.cos(kappa)
    return brentq(D, lo, hi, xtol=1e-13)


def crossings(p, q, k, n=6000):
    """Brute-force count of transverse self-crossings of the profile in the orbit disc."""
    t = (np.arange(n) + 0.137) * q * pi / n
    g = np.linspace(0, pi, 20001)
    cum = np.concatenate([[0], np.cumsum((dtheta(g[1:], k) + dtheta(g[:-1], k)) / 2 * np.diff(g))])
    cum *= 2 * pi * p / q / cum[-1]
    th = np.floor(t / pi) * 2 * pi * p / q + np.interp(t % pi, g, cum)
    r = np.sqrt(1 - wfun(t, k)**2)
    P = np.c_[r * np.cos(th), r * np.sin(th)]
    Q = np.roll(P, -1, 0)
    cr = lambda a, b, c: (b[..., 0]-a[..., 0])*(c[..., 1]-a[..., 1])-(b[..., 1]-a[..., 1])*(c[..., 0]-a[..., 0])
    tot = 0
    for i in range(n):
        j = np.arange(i + 2, n if i else n - 1)
        A, B = P[i][None], Q[i][None]
        tot += int(np.sum((cr(A, B, P[j]) * cr(A, B, Q[j]) < 0) & (cr(P[j], Q[j], A) * cr(P[j], Q[j], B) < 0)))
    return tot


def otsuki(p, q, full=True):
    k = solve_k(p, q)
    M = 48
    a = quad(wfun, 0, pi, args=(k,), epsabs=1e-13)[0]
    s = 2 * sqrt(2 / (1 + k)) * ellipk(2 * k / (1 + k))        # int_0^pi dt/w
    ev = [bloch(k, 2 * pi * j / q, 0, 4, M) for j in range(q)]
    l0 = np.sort(np.concatenate(ev))
    l1 = np.sort(np.concatenate([bloch(k, 2 * pi * j / q, 1, 2, M) for j in range(q)]))
    lam1 = ev[1][0]
    d = dict(p=p, q=q, k=k, lambda1=lam1, lambda1_q2=lam1 * q * q,
             upper=4 * pi**2 / (q * q * s * a), lower=4 * pi**2 / (q * q * s * s * (1 + k) / 2),
             bound_4_over_q2=4 / q**2, N2=int(np.sum(l0 < 2 - 1e-7) + 2 * np.sum(l1 < 2 - 1e-7)),
             N2_formula=2 * p - 1, l1_ground=float(l1[0]), mult2_l0=int(np.sum(abs(l0 - 2) < 1e-7)),
             err_at_2=float(np.min(abs(l0 - 2))), area=2 * pi * q * a, maxA2=2 * (1 + k) / (1 - k),
             double_circles=q * (p - 1), low_spectrum_l0=l0[:2 * p + 3].tolist())
    d["nad_bound"] = NAD / d["area"]
    if full:
        d["crossings_counted"] = crossings(p, q, k)
        d["lambda1_shoot"] = shoot(k, 2 * pi / q, lam1 * .8, lam1 * 1.2)
        d["conv_M"] = float(abs(bloch(k, 2 * pi / q, 0, 1, M // 2)[0] - lam1))
    return d


# ---------- Lawson tau_{m,k}, m,k odd coprime: torus, (x,y)~(x+pi,y+pi)~(x+2pi,y) ----------
def lawson(m, k, M=None):
    M = M or 40 + 12 * max(m, k)
    n = 16 * M
    y = np.arange(n) * pi / n                                      # p(y) is pi-periodic, even
    P = np.sqrt(m * m * np.cos(y)**2 + k * k * np.sin(y)**2)
    fp, fi = np.fft.fft(P).real / n, np.fft.fft(1 / P).real / n
    j = np.arange(-M, M + 1)
    d = np.abs(j[:, None] - j[None, :])
    lam = []
    for l in range(0, 2 * (m + k) + 2):                            # lambda >= l^2/max(m,k)^2
        nu = 2 * j + (l % 2)                                       # h(y+pi) = (-1)^l h(y)
        e = eigh(fp[d] * np.outer(nu, nu) + l * l * fi[d], fp[d], eigvals_only=True,
                 subset_by_index=[0, min(2 * M, 11)])
        lam += [(x, l) for x in e for _ in range(2 if l else 1)]
    lam.sort()
    v = np.array([x for x, _ in lam])
    A = 2 * pi * pi * P.mean()                                     # x in [0,pi], y in [0,2pi]
    N = int(np.sum(v < 2 - 1e-7))
    pieces = 2 * max(m, k)
    return dict(m=m, k=k, lambda1=v[1], mode_l=lam[1][1], N2=N,
                N2_penskoi_from_memory=2 * int(sqrt(m * m + k * k) / 2) + m + k - 1,
                mult2=int(np.sum(abs(v - 2) < 1e-7)), area=A, max_multiplicity=max(m, k),
                maxA2=2 * max(m, k)**2 / min(m, k)**2, rayleigh_l2=4 * (1 / P).mean() / P.mean(),
                nad_bound=NAD / A, mult_bound=2 * pi / sqrt(3) / max(m, k), coord_pieces=pieces,
                low_spectrum=v[:N + 6].tolist())


# ---------- figure ----------
def splat(ax, p, q, k, res, view=(-0.75, 0.35), cut=0.95):
    """z-buffered dense point rendering of the stereographic image, coloured by the first eigenfunction."""
    nt, na = 4500 + 450 * q, 2000
    t = np.arange(nt) * q * pi / nt
    nu, V = bloch(k, 2 * pi / q, vec=True)
    gs = np.linspace(0, pi, 40001); fs = 1 / wfun(gs, k)
    cs = np.concatenate([[0], np.cumsum((fs[1:] + fs[:-1]) / 2 * np.diff(gs))])
    sig = np.floor(t / pi) * cs[-1] + np.interp(t % pi, gs, cs)
    u = np.real(np.exp(1j * np.outer(sig, nu)) @ V); u /= abs(u).max()
    g = np.linspace(0, pi, 40001); f = dtheta(g, k)
    cum = np.concatenate([[0], np.cumsum((f[1:] + f[:-1]) / 2 * np.diff(g))]); cum *= 2 * pi * p / q / cum[-1]
    th = np.floor(t / pi) * 2 * pi * p / q + np.interp(t % pi, g, cum)
    W = wfun(t, k); R = np.sqrt(1 - W * W)
    wm = wfun(0, k); rr = sqrt((1 - wm) / (1 + wm))                # even spacing after projection
    bc = 2 * np.arctan(np.tan(cut / 2) / rr)
    al = 2 * np.arctan(rr * np.tan(np.linspace(bc, 2 * pi - bc, na) / 2)); al = np.where(al < 0, al + 2 * pi, al)
    e, z = view
    Rx = np.array([[1, 0, 0], [0, np.cos(e), -np.sin(e)], [0, np.sin(e), np.cos(e)]])
    Rz = np.array([[np.cos(z), -np.sin(z), 0], [np.sin(z), np.cos(z), 0], [0, 0, 1]])
    rot3 = Rx @ Rz
    zb = np.full(res * res, -1e9); col = np.zeros((res * res, 3)); bg = np.array(S.matplotlib.colors.to_rgb(S.BG))
    col[:] = bg
    L = np.array([-.45, .55, .70]); L /= np.linalg.norm(L); Hh = L + [0, 0, 1]; Hh /= np.linalg.norm(Hh)

    def pt(T, Wt, Rt, a):
        den = 1 - Wt * np.cos(a)
        return np.stack([Rt * np.cos(T) / den, Rt * np.sin(T) / den, Wt * np.sin(a) / den], -1)
    Y = pt(th[::8, None], W[::8, None], R[::8, None], al[None, ::12]) @ rot3.T
    lo, hi = Y[..., :2].min((0, 1)), Y[..., :2].max((0, 1)); mid = (lo + hi) / 2; ext = 1.03 * max(hi - lo) / 2
    dW = -k * np.sin(2 * t) / (2 * W); dT = dtheta(t, k); dR = -W * dW / R
    for i in range(0, nt, 300):
        sl = slice(i, i + 300)
        T, Wt, Rt = th[sl, None], W[sl, None], R[sl, None]; a = al[None]
        X = pt(T, Wt, Rt, a)
        h = 1e-4
        Xa = pt(T, Wt, Rt, a + h) - X
        Xt = pt(T + h * dT[sl, None], Wt + h * dW[sl, None], Rt + h * dR[sl, None], a) - X
        N = np.cross(Xa, Xt); N /= np.linalg.norm(N, axis=-1, keepdims=True) + 1e-300
        X = X @ rot3.T; N = N @ rot3.T; N *= np.sign(N[..., 2:3] + 1e-12)
        ix = (((X[..., 0] - mid[0]) / ext + 1) / 2 * res).astype(int); iy = ((1 - (X[..., 1] - mid[1]) / ext) / 2 * res).astype(int)
        ok = ((ix >= 0) & (ix < res) & (iy >= 0) & (iy < res)).ravel()
        c = S.POLAR(0.5 + 0.5 * np.repeat(u[sl, None], na, 1))[..., :3]
        dif = np.clip(N @ L, 0, 1)[..., None]; sp = np.clip(N @ Hh, 0, 1)[..., None]**40
        rim = np.repeat((np.minimum(a - cut, 2 * pi - cut - a) < 0.010), len(T), 0)[..., None]
        c = np.where(rim, 1.0, np.clip(c * (.33 + .80 * dif) + .38 * sp, 0, 1))
        id_ = (iy * res + ix).ravel()[ok]; zz = X[..., 2].ravel()[ok]; c = c.reshape(-1, 3)[ok]
        o = np.argsort(zz); id_, zz, c = id_[o], zz[o], c[o]        # last write wins = nearest
        zn = np.full(res * res, -1e9); zn[id_] = zz; cn = np.zeros((res * res, 3), np.float32); cn[id_] = c
        b = zn > zb; zb[b] = zn[b]; col[b] = cn[b]
    im = col.reshape(res, res, 3); im = (im[::2, ::2] + im[1::2, ::2] + im[::2, 1::2] + im[1::2, 1::2]) / 4
    ax.imshow(im, interpolation="lanczos"); ax.axis("off")


def make_figure(ots, laws):
    fig = S.figure("Non-embedded minimal tori: what embeddedness must be doing",
                   "Every Otsuki torus is minimal in S³ with only double circles, yet λ₁ ≤ 4/q² < 2 and exactly "
                   "2p−1 eigenvalues lie below 2.  Colour on surfaces: first eigenfunction.")
    O = {(d["p"], d["q"]): d for d in ots}
    for (p, q), box in {(2, 3): (.015, .455, .225, .365), (3, 5): (.25, .455, .225, .365),
                        (5, 8): (.015, .035, .225, .365), (7, 10): (.25, .035, .225, .365)}.items():
        d = O[(p, q)]; ax = fig.add_axes(box); splat(ax, p, q, d["k"], 1400)
        fig.text(box[0] + .008, box[1] + .388, f"Otsuki {p}/{q}", fontsize=13, weight="bold", va="bottom")
        fig.text(box[0] + .008, box[1] + .370, f"λ₁={d['lambda1']:.4f}   N(2)={d['N2']}   "
                 f"{d['double_circles']} double circles", fontsize=9.5, color=S.MUTED, va="bottom")
    cax = fig.add_axes([.15, .024, .19, .010])
    fig.colorbar(S.matplotlib.cm.ScalarMappable(S.matplotlib.colors.Normalize(-1, 1), S.POLAR), cax=cax,
                 orientation="horizontal", ticks=[]).outline.set_visible(False)
    fig.text(.145, .029, "−1", fontsize=9, color=S.MUTED, ha="right", va="center")
    fig.text(.345, .029, "+1   first eigenfunction", fontsize=9, color=S.MUTED, va="center")

    # spectral flow, q = 13
    ax = fig.add_axes([.535, .50, .445, .355]); q = 13
    ks = np.concatenate([[1e-4], np.linspace(.08, .97, 60), 1 - np.geomspace(.027, 1e-6, 40)])
    x = np.array([rot(k) for k in ks])
    J = np.arange(0, 11)
    E = np.array([[bloch(k, 2 * pi * (j if j <= 6 else 13 - j) / q, 0, 3)[0 if j <= 6 else 1]
                   for j in J] for k in ks])
    for j in J:
        ax.plot(x, E[:, j], color=S.AURORA(.30 + .6 * j / 10), lw=2.2)
        if j > 2:
            ax.text(.7085, E[0, j], f"j={j}", fontsize=8.5, color=S.MUTED, va="center")
    ax.text(.7085, .04, "0,1,2", fontsize=8.5, color=S.MUTED, va="center")
    ax.axhline(2, color=S.INK, lw=1.2, ls=(0, (5, 3)))
    ax.text(.5015, 1.88, "level 2: coordinate functions", fontsize=9.5, va="top")
    for p in (7, 8, 9):
        ax.plot([p / q] * 2, [0, 2], color=S.GRID, lw=1.3, zorder=0)
        ax.scatter([p / q], [2], s=110, color=S.CAT[2], edgecolor=S.INK, zorder=5)
        ax.text(p / q - .003, 1.0, f"{p}/13 closes", fontsize=9.5, ha="right", va="center")
    ax.set(xlim=(.5, .717), ylim=(-.05, 2.75), xlabel="rotation number Θ/2π of the profile",
           ylabel="rotationally symmetric eigenvalue")
    ax.set_title("Spectral flow, 13 profile periods: branch j meets 2 when torus j/13 closes", loc="left")
    ax.grid(alpha=.5)

    # rate
    ax = fig.add_axes([.535, .085, .20, .33])
    qs = np.array([d["q"] for d in ots]); r = np.array([d["p"] / d["q"] for d in ots])
    sc = ax.scatter(qs, [d["lambda1"] for d in ots], c=r, cmap=S.AURORA, vmin=.45, vmax=.72, s=26,
                    zorder=3, label="Otsuki tori (colour: p/q)")
    qq = np.linspace(3, 41, 200); ax.plot(qq, 4 / qq**2, color=S.CAT[0], label="proved bound 4/q²")
    ax.axhline(2, color=S.INK, lw=1.2, ls=(0, (5, 3))); ax.text(3.1, 1.88, "λ = 2 (Yau value)", fontsize=9, va="top")
    ax.set(xscale="log", yscale="log", xlabel="profile periods q", ylabel="λ₁", ylim=(1e-3, 2.8))
    ax.set_xticks([3, 5, 10, 20, 40], ["3", "5", "10", "20", "40"]); ax.minorticks_off()
    ax.legend(loc="lower left", fontsize=9); ax.set_title("λ₁ collapses at rate 1/q²", loc="left"); ax.grid(alpha=.5)

    # area
    ax = fig.add_axes([.785, .085, .195, .33])
    AA = np.geomspace(17, 900, 200); ax.plot(AA, NAD / AA, color=S.CAT[4], label="8π²/(√3·Area)")
    ax.scatter([d["area"] for d in ots], [d["lambda1"] for d in ots], s=20, color=S.CAT[3], label="Otsuki")
    ax.scatter([d["area"] for d in laws[1:]], [d["lambda1"] for d in laws[1:]], s=30, marker="D", color=S.CAT[2], label="Lawson τ")
    ax.scatter([2 * pi**2], [2], s=170, marker="*", color=S.INK, zorder=5, label="Clifford")
    ax.axvline(8 * pi, color=S.CAT[0], lw=1.6, ls=(0, (2, 2)), label="8π: any double point")
    ax.set(xscale="log", yscale="log", xlabel="area", ylabel="λ₁", ylim=(6e-5, 5), xlim=(16, 900))
    ax.set_xticks([20, 50, 100, 200, 500], ["20", "50", "100", "200", "500"]); ax.minorticks_off()
    ax.legend(loc="lower left", fontsize=8.5); ax.set_title("A double point forces λ₁ ≤ π/√3", loc="left"); ax.grid(alpha=.5)
    S.save(fig, HERE / "figure.png")


if __name__ == "__main__":
    pairs = [(p, q) for q in range(3, 41) for p in range(2, q) if gcd(p, q) == 1 and .5 < p / q < 1 / sqrt(2)]
    small = {(2, 3), (3, 5), (4, 7), (5, 8), (5, 9), (7, 10), (7, 13), (9, 13)}
    ots = [otsuki(p, q, (p, q) in small) for p, q in pairs]
    laws = [lawson(m, k) for m, k in [(1, 1), (1, 3), (1, 5), (1, 7), (1, 9), (1, 15), (3, 5), (3, 7), (5, 7), (3, 11),
                                      (5, 9), (7, 9), (9, 11), (1, 25)]]
    kk = np.linspace(.001, .99999, 400); rr = np.array([rot(k) for k in kk])
    chk = dict(
        clifford_k0=[float(x) for x in bloch(0., 0., 0, 3)], clifford_expected=[0, 4, 4],
        lawson_1_1_low=laws[0]["low_spectrum"], rotation_monotone_sampled=bool(np.all(np.diff(rr) < 0)),
        otsuki_count=len(ots), index_ok=all(d["N2"] == d["N2_formula"] for d in ots),
        bounds_ok=all(d["lower"] <= d["lambda1"] + 1e-12 <= d["upper"] + 2e-12 < 4 / d["q"]**2 for d in ots),
        crossings_ok=all(d["crossings_counted"] == d["double_circles"] for d in ots if "crossings_counted" in d),
        max_err_at_2=max(d["err_at_2"] for d in ots), max_l1_ground_err=max(abs(d["l1_ground"] - 2) for d in ots),
        max_shoot_diff=max(abs(d["lambda1_shoot"] - d["lambda1"]) for d in ots if "lambda1_shoot" in d),
        max_conv_M=max(d["conv_M"] for d in ots if "conv_M" in d),
        lawson_penskoi_ok=[(d["m"], d["k"], d["N2"], d["N2_penskoi_from_memory"]) for d in laws],
        lawson_mult2=[d["mult2"] for d in laws],
        lawson_conv=float(abs(lawson(3, 11, 80)["lambda1"] - lawson(3, 11)["lambda1"])),
        nad_ok=all(d["lambda1"] <= d["nad_bound"] for d in ots + laws))
    json.dump(dict(checks=chk, otsuki=ots, lawson=laws), open(HERE / "results.json", "w"), indent=1)
    print(json.dumps(chk, indent=0))
    for d in ots:
        if "lambda1_shoot" in d:
            print({x: (round(d[x], 6) if isinstance(d[x], float) else d[x]) for x in
                   ("p", "q", "k", "lambda1", "lambda1_q2", "upper", "lower", "N2", "area", "maxA2", "crossings_counted")})
    for d in laws:
        print({x: (round(d[x], 6) if isinstance(d[x], float) else d[x]) for x in d if x != "low_spectrum"})
    if "--nofig" not in sys.argv:
        make_figure(ots, laws)

    print("DONE")
