"""The nodal-domain theorem for rotations combined with Ros' two-piece property.

Theorem (KillingTwoPiece.lean).  Let -Lap f = lam f with lam < n, Z = {f = 0}, and w a coordinate <x, v> or the normal
part u_A of a rotation.  Both nodal domains meet {w > 0} and {w < 0}.  So if {w > 0} is connected, Z meets it.
For w = <x, v> connectedness is Ros' theorem on embedded surfaces.  For w = <G+-, v> or a general u_A it is not a theorem;
here it is tested, together with the conclusion, on embedded surfaces and on immersed ones with lam_1 < 2.

    python3 numerics/killing_two_piece.py        writes results_killing/two_piece.json   (about 1 minute)
"""
import json
import multiprocessing as mp

import killing_yau as ky
import numpy as np
import two_piece as tp
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components

MAKE = dict(ky.MAKE, unordered=tp.closed_unordered)
JOBS = [("Clifford torus", "xi", (1, 1), 24), ("Lawson ξ(2,1)", "xi", (2, 1), 28), ("Lawson ξ(3,1)", "xi", (3, 1), 28),
        ("Lawson ξ(2,2)", "xi", (2, 2), 24), ("Lawson ξ(3,2)", "xi", (3, 2), 20), ("glued tori, genus 9", "glued", (2, 1, 1), 16),
        ("out of order, genus 31", "unordered", (3, 5), 14), ("out of order, genus 49", "unordered", (4, 6), 14),
        ("out of order, genus 81", "unordered", (5, 8), 14), ("Lawson τ(3,1)", "tau", (3, 1), 60),
        ("Lawson τ(5,3)", "tau", (5, 3), 60), ("Otsuki 2/3", "otsuki", (2, 3), 72)]


def edges(T):
    return np.unique(np.sort(np.concatenate([T[:, [0, 1]], T[:, [1, 2]], T[:, [2, 0]]]), 1), axis=0)


def labels(E, inside):
    e = E[inside[E[:, 0]] & inside[E[:, 1]]]
    return connected_components(coo_matrix((np.ones(len(e)), e.T), (len(inside),) * 2), directed=False)[1]


def count(E, w, small=3):
    """Largest number of pieces on one side of w = 0, ignoring pieces of at most `small` vertices."""
    m = 1e-7 * np.abs(w).max()
    return max(int((np.bincount(labels(E, s * w > m)[s * w > m]) > small).sum()) for s in (1, -1))


def unit(V):
    return V / np.linalg.norm(V, axis=1)[:, None]


def zeros(E, f, *maps):
    """Values of the maps at the zeros of f on the edges, by linear interpolation."""
    i, j = E[f[E[:, 0]] * f[E[:, 1]] < 0].T
    t = (f[i] / (f[i] - f[j]))[:, None]
    return [(1 - t) * m[i] + t * m[j] for m in maps]


def depth(P, D):
    return float((P @ D.T).max(0).min())


def study(job):
    name, kind, p, n = job
    X, T = tp.gy.build(*p, n).closed()[:2] if kind == "glued" else MAKE[kind](*p, n)
    s = ky.Surface(X, T)
    E = edges(s.T)
    rng = np.random.default_rng(1)
    ax = np.concatenate([np.eye(4), -np.eye(4)])
    V = np.concatenate([ax, unit(rng.normal(size=(200, 4)))])
    B = np.concatenate([np.eye(3), ky.sphere(200)])
    W = np.concatenate([np.eye(6), unit(rng.normal(size=(200, 6)))])
    simple = np.array([np.r_[[a[i] * b[j] - a[j] * b[i] for i, j in ky.PAIRS]] for a, b in rng.normal(size=(200, 2, 4))])
    U = s.wedge
    pieces = dict(x=[count(E, X @ v) for v in V], gauss=[count(E, g @ b) for g in s.gauss for b in B
                                                       if np.abs(g @ b).max() > 0.05],
                  general=[count(E, U @ w) for w in W if np.abs(U @ w).max() > 0.02],
                  simple=[count(E, U @ w) for w in unit(simple)])
    embedded = kind in ("xi", "glued")
    lam, F = s.spectrum(8)
    f = F[:, 1]
    D4, D6 = unit(rng.normal(size=(4000, 4))), unit(rng.normal(size=(20000, 6)))
    rank = np.linalg.matrix_rank(U, 0.03 * np.linalg.norm(U, 2))
    span = np.linalg.svd(U, full_matrices=False)[2][:rank]
    zx, zu, zp, zm = zeros(E, f, X, U, *s.gauss)
    # directions A for which {u_A > 0} is connected but does not meet Z: forbidden by the theorem if lam_1 < 2
    bad = one = 0
    for w in unit(rng.normal(size=(300, rank))) @ span:
        u = U @ w
        in_ = u > 0
        if (np.bincount(labels(E, in_)[in_]) > 3).sum() == 1:
            one += 1
            bad += (zu @ w).max() <= 0
    # islands: pieces of {f != 0} inside {<x, v> > 0} that do not reach the great sphere v^perp
    islands = 0
    for v in V[:60]:
        w = X @ v
        for sg in (1, -1):
            in_ = (sg * f > 0) & (w > 0)
            L = labels(E, in_)
            e = E[(w[E[:, 0]] > 0) != (w[E[:, 1]] > 0)].ravel()
            reach = np.unique(L[e[in_[e]]])
            c = np.bincount(L[in_], minlength=L.max() + 1)
            c[reach] = 0
            islands += int((c > 3).sum())
    dirs = lambda g: ky.DIRS[3] if np.linalg.matrix_rank(g, 0.03 * np.linalg.norm(g, 2)) == 3 else None
    dg = [depth(z, dirs(g)) if dirs(g) is not None else None for z, g in zip((zp, zm), s.gauss)]
    out = dict(name=name, embedded=embedded, genus=int(round(tp.gy.genus(X, s.T))), lam1=float(lam[1]), rank=int(rank),
               worst={k: max(v) for k, v in pieces.items()},
               share={k: float(np.mean(np.array(v) == 1)) for k, v in pieces.items()},
               nodal_x=depth(zx, D4), nodal_gauss=dg, nodal_wedge=depth(zu @ span.T, unit(D6[:, :rank])),
               connected=one, violations=int(bad), islands=islands)
    print(json.dumps(out, ensure_ascii=False), flush=True)
    return out


if __name__ == "__main__":
    with mp.Pool(4) as pool:
        R = pool.map(study, JOBS, chunksize=1)
    (ky.OUT / "two_piece.json").write_text(json.dumps(R, indent=1, ensure_ascii=False) + "\n")
