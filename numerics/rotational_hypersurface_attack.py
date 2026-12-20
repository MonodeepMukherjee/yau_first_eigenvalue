"""O(n)-invariant (Otsuki-type rotation) minimal hypersurfaces in S^{n+1}, n >= 2.

x = (sin r * xi, cos r cos a, cos r sin a), xi in S^{n-1}. Profile (r, a)(tau) is a geodesic of the
orbit-space metric G = sin^{2(n-1)} r (dr^2 + cos^2 r da^2), unit G-speed, Clairaut constant
c = sin^{2(n-1)} r cos^2 r a', with 0 < c <= c* = ((n-1)/n)^{(n-1)/2} / sqrt(n).
c = c*: minimal Clifford hypersurface S^{n-1}(sqrt((n-1)/n)) x S^1(sqrt(1/n)).
Induced metric dtau^2 / s^{2(n-1)} + s^2 g_{S^{n-1}} (s = sin r) has volume form dtau dvol_{S^{n-1}},
so modes Y_l(xi) f(tau) (Y_l spherical harmonic, eigenvalue l(l+n-2)) satisfy the weight-1 problem
    -(s^{2(n-1)} f')' + l(l+n-2) f / s^2 = lam f   (periodic in tau).
Closed hypersurfaces need the a-advance over q profile periods to be 2 pi p. Those with c < c* are
immersed, not embedded (Otsuki), so Yau's conjecture (lam_1 = n for embedded) predicts nothing there.
"""
import json, numpy as np
from math import gcd
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
from scipy.sparse import diags
from scipy.sparse.linalg import eigsh

def cstar(n): return ((n - 1) / n) ** ((n - 1) / 2) / np.sqrt(n)

def profile(n, c, N=1200):
    """One full r-period from r_min: tau grid, r(tau), a-advance, period T."""
    rs = np.arcsin(np.sqrt((n - 1) / n))
    rmin = brentq(lambda r: np.sin(r) ** (n - 1) * np.cos(r) - c, 1e-12, rs) + 1e-10
    def f(_, y):
        r, pr = y[0], y[1]; s, co = np.sin(r), np.cos(r); w = s ** (2 * (n - 1))
        ad, rd = c / (w * co * co), pr / w
        return [rd, (n - 1) * s ** (2 * n - 3) * co * (rd ** 2 + co * co * ad ** 2) - w * co * s * ad ** 2, ad]
    ev = lambda t, y: y[1]; ev.direction = -1  # r reaches r_max: half period
    T = 2 * solve_ivp(f, [0, 100], [rmin, 0, 0], rtol=1e-10, atol=1e-12, events=ev).t_events[0][0]
    sol = solve_ivp(f, [0, T], [rmin, 0, 0], rtol=1e-10, atol=1e-12, dense_output=True)
    tau = np.linspace(0, T, N, endpoint=False)
    return tau, sol.sol(tau)[0], sol.sol(T)[2], T

def lam1(n, c, q, lmax=3, N=800):
    if c >= cstar(n):
        T, r = 2 * np.pi * cstar(n), np.full(N, np.arcsin(np.sqrt((n - 1) / n)))
    else: _, r, _, T = profile(n, c, N)
    r = np.tile(r, q); h = T / N; m = len(r)
    s = np.sin(r); w = s ** (2 * (n - 1)); wh = 0.5 * (w + np.roll(w, -1))
    vals = []
    for l in range(lmax + 1):
        main = (wh + np.roll(wh, 1)) / h ** 2 + l * (l + n - 2) / s ** 2
        off = -wh[:-1] / h ** 2; cor = [-wh[-1] / h ** 2]
        A = diags([main, off, off, cor, cor], [0, 1, -1, m - 1, -(m - 1)]).tocsc()
        vals += list(eigsh(A, k=3, sigma=-0.1, which='LM', return_eigenvectors=False))
    return min(x for x in vals if x > 1e-6)

def run(n, qmax=5, grid=20):
    cs = np.linspace(0.04 * cstar(n), 0.998 * cstar(n), grid)
    adv = np.array([profile(n, c, 50)[2] / (2 * np.pi) for c in cs])
    out = {'n': n, 'cstar': cstar(n), 'clifford_lambda1': lam1(n, cstar(n), 1),
           'adv_range_over_2pi': [float(adv.min()), float(adv.max())], 'closed': []}
    for q in range(2, qmax + 1):
        for p in range(1, q):
            if gcd(p, q) != 1: continue
            g = adv * q - p
            for i in np.where(np.sign(g[:-1]) != np.sign(g[1:]))[0]:
                cc = brentq(lambda c: profile(n, c, 50)[2] / (2 * np.pi) * q - p, cs[i], cs[i + 1], xtol=1e-9)
                out['closed'].append({'p': p, 'q': q, 'c': cc, 'lambda1': lam1(n, cc, q)})
    return out

if __name__ == '__main__':
    res = []
    for n in (2, 3, 4, 5):
        res.append(run(n)); print(n, res[-1], flush=True)
    json.dump(res, open('benchmarks/rotational_hypersurface_results.json', 'w'), indent=1)
    for o in res:
        print(f"n={o['n']} Clifford lam1={o['clifford_lambda1']:.5f} adv/2pi in {o['adv_range_over_2pi']}")
        for k in o['closed']: print(f"   (p,q)=({k['p']},{k['q']}) c={k['c']:.4f} lam1={k['lambda1']:.4f}")
