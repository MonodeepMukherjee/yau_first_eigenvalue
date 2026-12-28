"""Route 07: neck doublings. Computes results.json and figure.png (model in model.py)."""
import json, os, sys, time
import numpy as np
from scipy.optimize import brentq
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE); sys.path.insert(0, os.path.dirname(HERE))
from model import *
t0 = time.time()
rng = np.random.default_rng(7)
R = {}

# 1. validation ------------------------------------------------------------
z = np.array([-.9, -.2, .5, .95])
R["green_vs_series_maxerr"] = float(max(abs(gmu(z, m)-gseries(z, m)).max() for m in (.3, 1.3, 3.7)))
zz = 1-1e-8
R["regular_part_err"] = float(abs(gmu(np.array([zz]), 1.3)[0] - .5*np.log(2e-8) - Rmu(1.3)))
R["fem_equator_lambda1"] = {n: fem(*mesh(platonic(6), [lambda a: 1e-3+0*a]*6, n, 24)[:2], None, 5, False)[1:4].tolist()
                            for n in (1500, 6000)}


# 2. configurations --------------------------------------------------------
def two_ring(k):
    """poles + rings of k at +-z, z fixed by vanishing force."""
    def build(h): return np.r_[[[0, 0, 1.], [0, 0, -1.]], ring(k, h), ring(k, -h, np.pi/k)]
    def f(h):
        P = build(h); t, l, _ = match(P); p = P[2]
        zz = np.delete(P@p, 2); g = (np.delete(t, 2)*.5*(np.log((1-zz)/2) - zz/(1-zz) + 4/3))@np.delete(P, 2, 0) + l
        return g@np.array([-p[2]*p[0], -p[2]*p[1], 1-p[2]**2])
    return build(brentq(f, .2, .8, xtol=1e-13))


orb0 = lambda n: np.zeros(n, int)
CFG = {f"platonic {n}": (platonic(n), orb0(n)) for n in (4, 6, 8, 12, 20)}
CFG["ring 8"] = (ring(8, 0.), orb0(8))
CFG["poles + ring 6"] = (np.r_[ring(6, 0.), [[0, 0, 1.], [0, 0, -1.]]], np.r_[orb0(6), 1, 1])
CFG["poles + 2 rings 6"] = (two_ring(6), np.r_[0, 0, np.ones(12, int)])


def low_mode(P, tau):
    """lowest antisymmetric eigenvalue in (0,2), else first one in (2,6); plus the count in (0,2)."""
    hi = npos(P, tau, 2-1e-7)
    lo = npos(P, tau, 1e-7)
    if hi < lo:
        a, b, n0 = 1e-7, 2-1e-7, lo
    else:
        a, b, n0 = 2+1e-5, 6-1e-7, npos(P, tau, 2+1e-5)   # 1e-5: skip round-off at mu=2
        if npos(P, tau, b) >= n0: return np.nan, lo, hi
    while b-a > 1e-10:
        c = (a+b)/2
        if npos(P, tau, c) < n0: b = c
        else: a = c
    return (a+b)/2, lo, hi


def disjoint(P, tau):
    th = 2*np.arctan(tau/4); A = np.arccos(gram(P)); np.fill_diagonal(A, 9)
    return bool((A > th[:, None]+th[None]).all())


GRID = fib(20000)
def min_phi(P, tau, l):
    A = np.arccos(np.clip(GRID@P.T, -1, 1))
    ok = (A > 1.3*2*np.arctan(tau/4)).all(1)
    return float(phi(GRID[ok], P, tau, l).min()/tau.max())


R["configs"] = {}
SOL = {}
for name, (P, orb) in CFG.items():
    t, l, res = match(P); SOL[name] = (P, orb, t, l)
    first = low_mode(P, t)
    R["configs"][name] = dict(
        m=len(P), tau=sorted(set(np.round(t, 10).tolist())), residual=res, force=force(P, t, l),
        discs_disjoint=disjoint(P, t), min_phi_over_tau=min_phi(P, t, l),
        positive_eigs_of_M_on_0_2=[npos(P, t, m) for m in (1e-7, .5, 1, 1.5, 2-1e-7)],
        top_eig_M2_on_V=float(np.linalg.eigvalsh(M2V(P, t))[-1]),
        mu_matched=mu_orbit(P, orb, t), next_antisym=first[0],
        dmu_dlogs_formula=float(2*np.pi*(t@t)/phi2(P, t, l)),
        dmu_dlogs_numeric=(mu_orbit(P, orb, t*np.exp(1e-4))-mu_orbit(P, orb, t*np.exp(-1e-4)))/2e-4)
    print(name, R["configs"][name], flush=True)

# 3. detuning --------------------------------------------------------------
S = np.exp(np.linspace(np.log(.01), np.log(4), 61))
CURV = {k: [mu_orbit(P, o, t*s) for s in S] for k, (P, o, t, l) in SOL.items()}
R["detuning"] = {k: {f"s={s}": mu_orbit(P, o, t*s) for s in (.01, .1, .5, .9, 1, 1.1, 2)}
                 for k, (P, o, t, l) in SOL.items()}
R["fem_detuned"] = {}
for name in ("platonic 6", "platonic 12"):
    P, o, t, l = SOL[name]
    rows = []
    for s in (.1, .25, .5, 1, 1.5):
        rad = 2*np.arctan(s*t/4)
        e = [fem(*mesh(P, [lambda a, r=r: r+0*a for r in rad], n, nb), k=2)[0] for n, nb in ((2500, 32), (10000, 64))]
        rows.append(dict(s=s, fem=e, richardson=(4*e[1]-e[0])/3, model=mu_orbit(P, o, t*s)))
    R["fem_detuned"][name] = rows
    print(name, rows, flush=True)


def nodal(P, t, l, i):                     # radius of {phi=0} around neck i, by angle
    e, f = frame(P[i])
    def g(a):
        d = np.cos(a)[:, None]*e + np.sin(a)[:, None]*f
        lo, hi = np.full(len(a), t[i]*.1), np.full(len(a), t[i]*1.2)
        for _ in range(50):
            c = (lo+hi)/2
            v = phi(np.cos(c)[:, None]*P[i]+np.sin(c)[:, None]*d, P, t, l)
            lo, hi = np.where(v < 0, c, lo), np.where(v < 0, hi, c)
        return (lo+hi)/2
    return g


R["fem_on_phi_positive"] = {}
for name in ("platonic 6", "platonic 12", "poles + ring 6"):
    P, o, t, l = SOL[name]
    e = [fem(*mesh(P, [nodal(P, t, l, i) for i in range(len(P))], n, nb), k=2)[0]
         for n, nb in ((1500, 24), (6000, 48), (24000, 96))]
    R["fem_on_phi_positive"][name] = e
    print("Dirichlet on {phi>0}", name, e, flush=True)

# 4. flat-sheet symmetric sector: an artefact below 2 ------------------------
R["flat_neumann_artefact"] = {}
for name in ("platonic 6", "platonic 12"):
    P, o, t, l = SOL[name]; rows = []
    for s in (.5, 1):
        r = s*t[0]
        X, T, bd = mesh(P, [lambda a: r+0*a]*len(P), 10000, 48)
        rows.append(dict(hole=r, lam=fem(X, T, bd, 5, False)[1:4].tolist()))
    R["flat_neumann_artefact"][name] = rows

# 5. random neck positions ---------------------------------------------------
SCAT, stats = [], dict(tried=0, matched=0, disjoint=0, mode_below_2=0, starts_not_1=0, phi_negative=[], max_abs_top=0.)
for q in range(160):
    m = int(rng.integers(5, 19)); P = nrm(rng.normal(size=(m, 3)))
    for _ in range(int(rng.integers(5, 60))):                # partial Coulomb relaxation
        D = P[:, None]-P[None]; r = np.linalg.norm(D, axis=2)+np.eye(m)
        P = nrm(P + .15/m*(D/r[..., None]**3).sum(1))
    stats["tried"] += 1
    t, l, res = match(P)
    if res < 1e-9 and t.min() > 1e-12:
        stats["matched"] += 1
        if disjoint(P, t):
            stats["disjoint"] += 1
            a, b = npos(P, t, 1e-7), npos(P, t, 2-1e-5)
            top = np.linalg.eigvalsh(M2V(P, t))[-1]
            stats["max_abs_top"] = max(stats["max_abs_top"], abs(float(top)))
            stats["mode_below_2"] += int(b < a); stats["starts_not_1"] += int(a != 1)
            if min_phi(P, t, l) < 0:                          # is it a stretched nodal oval of a weak neck?
                Ang = np.arccos(np.clip(GRID@P.T, -1, 1))/(2*np.arctan(t/4))
                neg = (phi(GRID, P, t, l) < 0) & (Ang > 1.3).all(1)
                i = Ang[neg].argmin(1); seg = 0
                for x, j in zip(GRID[neg], i):                # phi<0 all the way in to that neck?
                    y = nrm(P[j] + np.linspace(1e-3, 1, 200)[:, None]*(x-P[j])); seg += int((phi(y, P, t, l) < 0).all())
                stats["phi_negative"].append(dict(points=int(neg.sum()), joined_to_neck=seg, max_radius_ratio=float(Ang[neg].min(1).max()),
                    weakest_over_mean_tau=float(t[i].min()/t.mean()), force_over_that_tau=float(force(P, t, l)/t[i].min())))
            SCAT.append((0, float(top), 2., m, float(t.max()/t.min()), force(P, t, l)))
    # arbitrary neck sizes, no matching imposed
    lam = R2 + (g2(np.where(np.eye(m) > 0, 0, gram(P)))*(1-np.eye(m))).sum()/m
    tt = np.minimum(2*np.exp(-lam*rng.uniform(.5, 2.) + rng.normal(size=m)*.7), .8)
    if disjoint(P, tt):
        mu, a, b = low_mode(P, tt); SCAT.append((1, float(np.linalg.eigvalsh(M2V(P, tt))[-1]), mu, m, a, a-b))
sc1 = np.array([s for s in SCAT if s[0] == 1]); sc0 = np.array([s for s in SCAT if s[0] == 0])
stats["unmatched"] = len(sc1)
stats["unmatched_below_2"] = int((sc1[:, 2] < 2).sum())
stats["unmatched_start_count_not_1"] = int((sc1[:, 4] != 1).sum())
stats["criterion_violations"] = int(((sc1[:, 1] < 0) != (sc1[:, 2] < 2)).sum())
if len(sc0): stats["matched_tau_ratio_max"] = float(sc0[:, 4].max()); stats["matched_force_range"] = [float(sc0[:, 5].min()), float(sc0[:, 5].max())]
R["random"] = stats
print(stats, flush=True)

# 6. Clifford torus -----------------------------------------------------------
R["torus"] = {}
for k in (3, 4, 5, 6, 8):
    t, a, lows = torus_antisym(k)
    R["torus"][f"{k}x{k}"] = dict(tau=t, spacing=a, lowest=[dict(mu=x[0], q=x[1:]) for x in lows[:4]])
    print(k, R["torus"][f"{k}x{k}"], flush=True)
f1, f2 = (torus_blocks(5, N)[0](4., 0, 0)[0] for N in (60, 120))
R["torus_cutoff_change_60_120"] = float(abs(f1-f2))
R["seconds"] = time.time()-t0
json.dump(R, open(os.path.join(HERE, "results.json"), "w"), indent=1, default=float)
print("compute", R["seconds"], flush=True)
if "--nofig" not in sys.argv:
    import runpy
    runpy.run_path(os.path.join(HERE, "plot.py"), init_globals=dict(R=R, S=S, CURV=CURV, SOL=SOL, sc0=sc0, sc1=sc1))
