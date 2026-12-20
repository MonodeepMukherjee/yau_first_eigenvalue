"""O(a) x O(b)-invariant minimal hypersurfaces in S^{a+b} (Hsiang-type), n = a+b-1.

x = (u xi, v eta, w), xi in S^{a-1}, eta in S^{b-1}; orbit space = quarter of S^2 with
u = cos(psi)cos(phi), v = cos(psi)sin(phi), w = sin(psi). Profile curves are geodesics of
W^2 g_{S^2}, W = u^{a-1} v^{b-1}. In round arclength s with direction angle theta in frame
(d_psi, d_phi/cos psi):  psi' = cos th, phi' = sin th / cos psi,
    th' = tan(psi) sin th + d_N log W,   N = (-sin th, cos th).
Shoot from the boundary v=0 (phi=0) at height psi0 (curves leave the singular boundary
perpendicularly), and look for symmetric closings:
  E: hits equator psi=0 perpendicularly  -> reflect psi -> -psi   (topology S^{a-1} x S^b)
  D: (a=b) hits diagonal phi=pi/4 perpendicularly -> reflect u<->v (topology S^n, Hsiang spheres)
Spectrum: modes Y_l1(xi) Y_l2(eta) f(s):  -(W f')'/W + [l1(l1+a-2)/u^2 + l2(l2+b-2)/v^2] f = lam f.
Embeddedness: the half-curve must be simple and stay on its side of the mirror.
"""
import json, os, sys, numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
from scipy.linalg import eigh_tridiagonal

def rhs(a, b):
    def f(_, y):
        ps, ph, th = y
        dpsi = -(a + b - 2) * np.tan(ps)
        dphi = -(a - 1) * np.tan(ph) + (b - 1) / np.tan(ph)
        dN = -np.sin(th) * dpsi + np.cos(th) * dphi / np.cos(ps)
        return [np.cos(th), np.sin(th) / np.cos(ps), np.tan(ps) * np.sin(th) + dN]
    return f

def shoot(a, b, psi0, kind='E', eps=1e-4, dense=False):
    f = rhs(a, b)
    eq = lambda s, y: y[0]; eq.terminal = kind == 'E'
    bd = lambda s, y: y[1] - eps / 2; bd.terminal = True; bd.direction = -1
    top = lambda s, y: abs(y[0]) - 1.55; top.terminal = True
    evs = [eq, bd, top]
    if a == b:
        dg = lambda s, y: y[1] - np.pi / 4; dg.terminal = kind == 'D'; evs.append(dg)
    # series start: near phi=0 curve is perpendicular; th = pi/2 (moving in +phi)
    sol = solve_ivp(f, [0, 20], [psi0, eps, np.pi / 2], rtol=1e-10, atol=1e-12,
                    events=evs, dense_output=dense, max_step=0.01)
    for k, name in enumerate(['E', 'B', 'T', 'D'][:len(evs)]):
        if len(sol.t_events[k]) and evs[k].terminal:
            return name, sol.y_events[k][0], sol
    return None, None, sol

def mismatch(a, b, psi0, kind):
    name, y, _ = shoot(a, b, psi0, kind)
    if name != kind: return np.nan
    return np.sin(y[2]) if kind == 'E' else np.cos(y[2])

def simple(P):
    def cross(p, q, r): return (q[0]-p[0])*(r[1]-p[1]) - (q[1]-p[1])*(r[0]-p[0])
    m = len(P)
    for i in range(m - 1):
        for j in range(i + 2, m - 1):
            A, B, C, D = P[i], P[i+1], P[j], P[j+1]
            if cross(A, B, C) * cross(A, B, D) < 0 and cross(C, D, A) * cross(C, D, B) < 0:
                return False
    return True

def spectrum(a, b, psi0, kind, N=1500, lmax=2):
    _, _, sol = shoot(a, b, psi0, kind, dense=True)
    L = sol.t[-1]; s = np.linspace(0, L, N); ps, ph, _ = sol.sol(s)
    if kind == 'E': ps, ph = np.r_[ps, -ps[::-1]], np.r_[ph, ph[::-1]]
    else: ps, ph = np.r_[ps, ps[::-1]], np.r_[ph, np.pi / 2 - ph[::-1]]
    h = L / (N - 1); M = len(ps)
    pm, fm = 0.5 * (ps[:-1] + ps[1:]), 0.5 * (ph[:-1] + ph[1:])   # cell centres
    u, v = np.cos(pm) * np.cos(fm), np.cos(pm) * np.sin(fm)
    W = u ** (a - 1) * v ** (b - 1); Wf = np.r_[0, np.sqrt(W[:-1] * W[1:]), 0]  # zero flux at ends
    simple_ = simple(np.c_[ps[:N], ph[:N]][::5])
    side = np.all(ps[:N - 1] > -1e-9) if kind == 'E' else np.all(ph[:N - 1] < np.pi / 4 + 1e-9)
    best = []
    for l1 in range(lmax + 1):
        for l2 in range(lmax + 1):
            V = (l1 * (l1 + a - 2) / u ** 2 if a > 1 else 0) + (l2 * (l2 + b - 2) / v ** 2 if b > 1 else 0)
            d = (Wf[:-1] + Wf[1:]) / (h * h * W) + V
            e = -Wf[1:-1] / (h * h * np.sqrt(W[:-1] * W[1:]))   # symmetrized
            w = eigh_tridiagonal(d, e, select='i', select_range=(0, 2), eigvals_only=True)
            best += [(x, l1, l2) for x in w if x > 1e-5]
    best.sort()
    return {'lambda1': best[0][0], 'mode': best[0][1:], 'next': [round(x[0], 4) for x in best[1:4]],
            'embedded': bool(simple_ and side), 'length': L}

def run(a, b, grid=120):
    n = a + b - 1; out = {'a': a, 'b': b, 'n': n, 'solutions': []}
    ps = np.linspace(0.02, 1.5, grid)
    for kind in (['E', 'D'] if a == b else ['E']):
        F = np.array([mismatch(a, b, p, kind) for p in ps])
        for i in range(grid - 1):
            if np.isfinite(F[i]) and np.isfinite(F[i+1]) and F[i] * F[i+1] < 0:
                p0 = brentq(lambda p: mismatch(a, b, p, kind), ps[i], ps[i+1], xtol=1e-12)
                if not np.isfinite(mismatch(a, b, p0, kind)): continue
                r = spectrum(a, b, p0, kind); r.update(kind=kind, psi0=p0)
                r['clifford_like'] = kind == 'E' and abs(np.cos(p0) - np.sqrt((a - 1) / n)) < 1e-3
                out['solutions'].append(r)
                print(f"  {kind} psi0={p0:.5f} lam1={r['lambda1']:.5f} (n={n}) mode={r['mode']} "
                      f"embedded={r['embedded']} cliff={r['clifford_like']}", flush=True)
    return out

# ---- multi-crossing diagonal search: D_k (perpendicular at k-th diagonal crossing, u<->v mirror)
# ---- and C_k (k-th diagonal crossing at the centre psi=0: point symmetry (psi,phi)->(-psi,pi/2-phi))
def crossings(a, b, psi0, eps=1e-4, smax=30, dense=False):
    f = rhs(a, b)
    bd = lambda s, y: y[1] - eps / 2; bd.terminal = True; bd.direction = -1
    bd2 = lambda s, y: y[1] - (np.pi / 2 - eps / 2); bd2.terminal = True
    top = lambda s, y: abs(y[0]) - (np.pi / 2 - 1e-9); top.terminal = True
    dg = lambda s, y: y[1] - np.pi / 4
    sol = solve_ivp(f, [0, smax], [psi0, eps, np.pi / 2], rtol=1e-10, atol=1e-12,
                    events=[bd, bd2, top, dg], dense_output=dense, max_step=0.01)
    return sol.t_events[3], sol.y_events[3], sol

def mis_k(a, b, psi0, kind, k):
    t, y, _ = crossings(a, b, psi0)
    if len(t) < k: return np.nan
    return np.cos(y[k - 1][2]) if kind == 'D' else y[k - 1][0]

def spectrum_k(a, b, psi0, kind, k, N=1500, lmax=2):
    t, _, sol = crossings(a, b, psi0, dense=True)
    L = t[k - 1]; s = np.linspace(0, L, N); ps, ph, _ = sol.sol(s)
    if kind == 'D': ps, ph = np.r_[ps, ps[::-1][1:]], np.r_[ph, np.pi / 2 - ph[::-1][1:]]
    else: ps, ph = np.r_[ps, -ps[::-1][1:]], np.r_[ph, np.pi / 2 - ph[::-1][1:]]
    h = L / (N - 1)
    pm, fm = 0.5 * (ps[:-1] + ps[1:]), 0.5 * (ph[:-1] + ph[1:])
    u, v = np.cos(pm) * np.cos(fm), np.cos(pm) * np.sin(fm)
    W = u ** (a - 1) * v ** (b - 1); Wf = np.r_[0, np.sqrt(W[:-1] * W[1:]), 0]
    best = []
    for l1 in range(lmax + 1):
        for l2 in range(lmax + 1):
            V = l1 * (l1 + a - 2) / u ** 2 + l2 * (l2 + b - 2) / v ** 2
            d = (Wf[:-1] + Wf[1:]) / (h * h * W) + V
            e = -Wf[1:-1] / (h * h * np.sqrt(W[:-1] * W[1:]))
            w = eigh_tridiagonal(d, e, select='i', select_range=(0, 2), eigvals_only=True)
            best += [(x, l1, l2) for x in w if x > 1e-5]
    best.sort()
    return {'lambda1': best[0][0], 'mode': best[0][1:], 'next': [round(x[0], 4) for x in best[1:4]],
            'embedded': bool(simple(np.c_[ps, ph][::4])), 'half_length': L}

KINDS = ('D', 'C')
def run_diag(a, b, kmax=8, grid=150):
    n = a + b - 1; out = []
    ps = np.r_[np.geomspace(1e-3, 0.05, 30), np.linspace(0.06, 1.5, grid), np.pi / 2 - np.geomspace(0.07, 1e-7, 120)]
    for kind in KINDS:
        for k in range(1, kmax + 1):
            F = np.array([mis_k(a, b, p, kind, k) for p in ps])
            for i in range(len(ps) - 1):
                if np.isfinite(F[i]) and np.isfinite(F[i+1]) and F[i] * F[i+1] < 0:
                    try: p0 = brentq(lambda p: mis_k(a, b, p, kind, k), ps[i], ps[i+1], xtol=1e-12)
                    except ValueError: continue
                    if abs(mis_k(a, b, p0, kind, k)) > 1e-6: continue  # jump across nan/branch, not a root
                    r = spectrum_k(a, b, p0, kind, k); r.update(kind=kind, k=k, psi0=p0, n=n)
                    out.append(r)
                    print(f"  {kind}{k} psi0={p0:.6f} lam1={r['lambda1']:.5f} (n={n}) mode={r['mode']} "
                          f"embedded={r['embedded']}", flush=True)
    return out

if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == 'diag':
    res = {}
    for x in sys.argv[2:] or ['2,2', '3,3', '4,4', '5,5']:
        a, b = map(int, x.split(',')); print(f"a=b={a} n={2*a-1}", flush=True); res[x] = run_diag(a, b)
    json.dump(res, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'benchmarks', 'hsiang_diagonal_results.json'), 'w'), indent=1, default=float)
    sys.exit()

if __name__ == '__main__':
    pairs = [tuple(map(int, x.split(','))) for x in sys.argv[1:]] or [(2, 2), (2, 3), (3, 3), (2, 4), (4, 4)]
    res = []
    for a, b in pairs:
        print(f"a={a} b={b} n={a+b-1}", flush=True); res.append(run(a, b))
    json.dump(res, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'benchmarks', 'hsiang_bi_invariant_results.json'), 'w'), indent=1, default=float)
