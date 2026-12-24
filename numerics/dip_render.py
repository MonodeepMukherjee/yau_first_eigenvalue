"""Ray-cast pictures of orbit spheres for the dip hunt.

A G-invariant hypersurface meets the section R^3 of the polar group G in the images of its profile
curve under the Weyl group. `sphere` paints that intersection on S^2: the background is the orbit
volume V, the raised bands are the curve, coloured by the lowest invariant eigenfunction.
"""
import math

import numpy as np
from scipy.spatial import cKDTree

import dip_core as D

NIGHT = np.array([10, 12, 28]) / 255
NEG, ZERO, POS = (np.array(c) / 255 for c in ((255, 74, 92), (245, 245, 250), (52, 170, 255)))
# dark-to-bright ramps, one hue neighbourhood per orbit triangle
RAMPS = {
    "A1+R2": ["#1b1b2f", "#3a3a66", "#6a6ab0", "#a9a9e6", "#ececff"],
    "B2+R": ["#06222a", "#0a5560", "#0ba39a", "#4fe3c1", "#dcfff3"],
    "G2+R": ["#2b0a33", "#6d1a80", "#b935d8", "#e07bff", "#f9d9ff"],
    "A1xA1+R": ["#150a33", "#3b1a80", "#7a35d8", "#c07bff", "#f1d9ff"],
    "A2+R": ["#0a1838", "#123f86", "#1b7bd6", "#5cc3ff", "#dcf4ff"],
    "A1xA1xA1": ["#0d1140", "#2b2f9e", "#5560f0", "#9aa5ff", "#e6e9ff"],
    "A2xA1": ["#0b2410", "#17602a", "#2ba845", "#86e36a", "#efffd2"],
    "B2xA1": ["#2a1f04", "#7a5200", "#d19400", "#ffcf3f", "#fff6cf"],
    "G2xA1": ["#30130a", "#8a3208", "#e8650f", "#ffa95a", "#ffeedb"],
    "A3": ["#330a22", "#861655", "#db2f8a", "#ff86bd", "#ffe3f0"],
    "B3": ["#03211c", "#00604c", "#00a981", "#5fe8b8", "#e0fff2"],
}


def ramp(colors, t):
    c = np.array([[int(h[i:i + 2], 16) / 255 for i in (1, 3, 5)] for h in colors])
    x = np.clip(t, 0, 1) * (len(c) - 1)
    k = np.minimum(x.astype(int), len(c) - 2)
    f = (x - k)[..., None]
    return c[k] * (1 - f) + c[k + 1] * f


def diverging(u):
    """-1 .. 1 to red, white, blue, with a quick departure from white."""
    a = np.sign(u) * np.abs(u) ** 0.6
    t = np.abs(a)[..., None]
    return np.where(a[..., None] > 0, ZERO * (1 - t) + POS * t, ZERO * (1 - t) + NEG * t)


def rotation(view, up=(0, 0, 1)):
    """Rows: right, up, towards the viewer."""
    w = D._unit(view)
    r = D._unit(np.cross(up, w))
    return np.array([r, np.cross(w, r), w])


def fold(X, fam):
    """Reflect points into the closed Weyl chamber."""
    X = X.copy()
    W = fam.roots[fam.walls]
    for _ in range(60):
        done = True
        for a in W:
            d = X @ a
            bad = d < -1e-12
            if bad.any():
                X[bad] -= 2 * d[bad, None] * a
                done = False
        if done:
            break
    return X


def sphere(fam, curves, view, size=900, ss=2, band=0.02, up=(0, 0, 1)):
    """RGBA image. curves: list of (points on S^2, eigenfunction values in [-1, 1])."""
    N = size * ss
    g = (np.arange(N) + 0.5) / N * 2.12 - 1.06
    px, py = np.meshgrid(g, -g)
    r2 = px ** 2 + py ** 2
    on = r2 < 1
    n = np.stack([px[on], py[on], np.sqrt(1 - r2[on])], 1)
    Q = rotation(view, up)
    X = n @ Q
    F = fold(X, fam)
    d = np.maximum(F @ fam.roots.T, 1e-9)
    logV = np.log(d) @ fam.m
    if fam.kind != "A1+R2":
        top = np.log(D.critical_point(fam) @ fam.roots.T) @ fam.m
    else:
        top = 0.0
    v = np.exp((logV - top) / max(1.0, fam.n - 1) * 2.4)          # comparable across n
    col = ramp(RAMPS[fam.kind], 0.06 + 0.86 * v)
    wall = d[:, :].min(1)
    glow = np.exp(-(wall / 0.006) ** 2)
    col = col * (1 - 0.75 * glow[:, None]) + 0.75 * glow[:, None] * np.array([1.0, 1.0, 1.0]) * 0.75

    normal = n.copy()
    gloss = np.full(len(n), 0.35)
    for P, U in curves:
        dist, k = cKDTree(P).query(F, distance_upper_bound=3.5 * band)
        near = np.isfinite(dist)
        shade = np.zeros(len(n))
        shade[near] = np.exp(-((np.maximum(dist[near] - band, 0)) / (0.7 * band)) ** 2)
        col = col * (1 - 0.6 * shade[:, None])                     # contact shadow
        core = near & (dist < band)
        t = dist[core] / band
        col[core] = diverging(U[k[core]])
        # tube normal: tilt away from the nearest point of the curve
        # the fold is an isometry: undo it to get the tilt in view coordinates
        height = np.sqrt(np.maximum(1 - t ** 2, 0))
        gx = tilt(X[core], P[k[core]], fam, F[core]) @ Q.T
        m = n[core] * (0.35 + height[:, None]) + gx * t[:, None]
        normal[core] = m / np.linalg.norm(m, axis=1)[:, None]
        gloss[core] = 0.75
    light = D._unit([-0.45, 0.65, 0.75])
    half = D._unit(light + np.array([0, 0, 1.0]))
    dif = np.clip(normal @ light, 0, 1)
    spec = np.clip(normal @ half, 0, 1) ** 60
    rim = (1 - n[:, 2]) ** 3
    out = col * (0.42 + 0.75 * dif[:, None]) + (gloss * spec)[:, None]
    out = out * (1 - 0.35 * rim[:, None]) + rim[:, None] * 0.35 * ramp(RAMPS[fam.kind], np.full(
        len(n), 0.75))
    img = np.zeros((N, N, 4))
    img[on, :3], img[on, 3] = np.clip(out, 0, 1), 1.0
    # premultiplied box filter
    img[..., :3] *= img[..., 3:]
    img = img.reshape(size, ss, size, ss, 4).mean((1, 3))
    a = np.maximum(img[..., 3:], 1e-9)
    img[..., :3] /= a
    return np.clip(img, 0, 1)


def tilt(X, P, fam, F):
    """Direction from the nearest curve point to X, undoing the fold by replaying it."""
    X0, D0 = X.copy(), F - P
    W = fam.roots[fam.walls]
    hist = []
    for _ in range(60):
        done = True
        for a in W:
            d = X0 @ a
            bad = d < -1e-12
            if bad.any():
                X0[bad] -= 2 * d[bad, None] * a
                hist.append((bad, a))
                done = False
        if done:
            break
    for bad, a in reversed(hist):
        D0[bad] -= 2 * (D0[bad] @ a)[:, None] * a
    return D0 / np.maximum(np.linalg.norm(D0, axis=1), 1e-12)[:, None]


def closed_curve(fam, rec, N=512, M=6000):
    """Dense points and the lowest invariant eigenfunction of a closed curve from the results."""
    y0, L = np.array(rec["start"]), rec["L"]
    Y = D.sample(fam, y0, L, N)
    _, U = D.closed_spectrum(fam, Y, L)
    u = U[:, 1] / np.abs(U[:, 1]).max()
    s = np.linspace(0, 1, N + 1)
    t = np.linspace(0, 1, M)
    P = np.stack([np.interp(t, s, Y[:, i]) for i in range(3)], 1)
    P /= np.linalg.norm(P, axis=1)[:, None]
    u = np.interp(t, s, np.append(u, u[0]))
    return P, u * math.copysign(1, u[np.argmax(np.abs(u))])
