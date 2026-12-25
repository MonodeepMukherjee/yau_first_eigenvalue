"""Independent check of 2 (nu - 1)(D - 3B) = H - 3B, the identity behind HessianGap.lean.

On the equator of S^3 take s = Y_l, nu = l(l+1). The extension is a(r) Y_l with -Delta f = 3 f. All
Hessian components are integrated directly, so Reilly's formula is not used."""
import numpy as np
from scipy.integrate import quad, solve_ivp


def check(ell):
    mu, e = ell * (ell + 1), 1e-3

    def rhs(r, y):
        return [y[1], -2 / np.tan(r) * y[1] + (mu / np.sin(r) ** 2 - 3) * y[0]]
    sol = solve_ivp(rhs, (e, np.pi / 2), [1, ell / e], rtol=1e-12, atol=1e-14, dense_output=True)
    top = sol.y[0, -1]

    def terms(r):
        a, b = sol.sol(r) / top
        s, c = np.sin(r), 1 / np.tan(r)
        a2 = rhs(r, (a, b))[1]
        tangential = mu * (mu - 1) * a * a / s**4 - 2 * mu * a * b * c / s**2 + 2 * c * c * b * b
        mixed = 2 * mu * (b - c * a) ** 2 / s**2
        return s * s * np.array([a * a, b * b + mu * a * a / s**2, a2 * a2 + mixed + tangential])
    B, D, H = (2 * quad(lambda r: terms(r)[k], e, np.pi / 2, epsabs=1e-12, limit=200)[0]
               for k in range(3))
    return mu, 2 * (mu - 1) * (D - 3 * B), H - 3 * B


if __name__ == "__main__":
    for ell in (2, 3, 4, 7):
        print("nu = %d: left %.6f right %.6f" % check(ell))
