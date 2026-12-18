"""Reilly / SO(n+2) diagnostics for the Yau gap [n/2, n].

Computed here:
  * Clifford S^k x S^{n-k} (n=2..10): exact spectrum, finite-difference check on the
    flat Clifford torus, SO(n+2) degree split of first eigenfunctions, Hess of the
    harmonic extension, and per-coordinate II(grad u, grad u).
Not computed (taken from the literature, flagged as such in the output):
  * Lawson xi_{m,k}: lambda_1 = 2 (Choi-Soret 2015 for xi_{m,1}; other cases open/partial).
  * Cartan-Munzner isoparametric: lambda_1 = n (Tang-Yan 2013, Tang-Xie-Yan 2014).
"""
import json
from pathlib import Path
import numpy as np
import scipy.sparse as sp
from scipy.sparse.linalg import eigsh

ROOT = Path(__file__).resolve().parents[1]


def clifford_spectrum(n, k, amax=6):
    """Eigenvalues of S^k(sqrt(k/n)) x S^{n-k}(sqrt((n-k)/n)), with SO degrees (a, b)."""
    out = []
    for a in range(amax):
        for b in range(amax):
            lam = a * (a + k - 1) * n / k + b * (b + n - k - 1) * n / (n - k)
            out.append((lam, a, b))
    return sorted(out)


def fd_clifford_torus(N=160):
    """Finite-difference lambda_1 on the flat Clifford torus (both radii 1/sqrt 2)."""
    L = 2 * np.pi / np.sqrt(2)
    h = L / N
    D = sp.diags([np.ones(N - 1), -2 * np.ones(N), np.ones(N - 1)], [-1, 0, 1], format="lil")
    D[0, -1] = D[-1, 0] = 1
    D = -D.tocsr() / h**2
    I = sp.identity(N)
    A = sp.kron(D, I) + sp.kron(I, D)
    vals = eigsh(A, k=6, sigma=-0.1, which="LM", return_eigenvectors=False)
    return float(sorted(vals)[1])


def clifford_record(n, k):
    spec = clifford_spectrum(n, k)
    nonzero = [s for s in spec if s[0] > 1e-12]
    lam1 = nonzero[0][0]
    first = [s for s in nonzero if abs(s[0] - lam1) < 1e-9]
    # Degree in R^{n+2} of a product harmonic is a + b; k=1 sector means a+b = 1.
    w1 = sum(1 for _, a, b in first if a + b == 1) / len(first)
    # Principal curvatures: sqrt((n-k)/k) on the S^k factor, -sqrt(k/(n-k)) on the other.
    kap1, kap2 = np.sqrt((n - k) / k), -np.sqrt(k / (n - k))
    # For a unit-L2 coordinate x_i on factor j: int |grad u|^2 = n, int II = kappa_j * n.
    return dict(family="clifford", n=n, k=k, lambda1=lam1, choi_wang=n / 2,
                gap_closed=bool(abs(lam1 - n) < 1e-9), w_k1=w1, w_k_ge2=1 - w1,
                hess_uhat_sq=0.0, II_coord_factor1=kap1 * n, II_coord_factor2=kap2 * n,
                II_trace_sum=float(k * kap1 + (n - k) * kap2), source="computed")


def main():
    rows = [clifford_record(n, k) for n in range(2, 11) for k in range(1, n // 2 + 1)]
    fd = fd_clifford_torus()
    rows.append(dict(family="clifford_fd_check", n=2, k=1, lambda1=fd, exact=2.0,
                     rel_err=abs(fd - 2) / 2, source="computed"))
    for g in range(1, 26):
        rows.append(dict(family="lawson_xi_g1", n=2, genus=g, lambda1=2.0,
                         source="literature (Choi-Soret 2015)"))
    for g, n in [(3, 3), (4, 6), (6, 12)]:
        rows.append(dict(family="isoparametric", g=g, n=n, lambda1=float(n),
                         source="literature (Tang-Yan 2013; Tang-Xie-Yan 2014)"))
    (ROOT / "benchmarks").mkdir(exist_ok=True)
    with open(ROOT / "benchmarks/reilly_so_equivariant_results.jsonl", "w") as f:
        for r in rows:
            f.write(json.dumps(r) + "\n")
    cl = [r for r in rows if r["family"] == "clifford"]
    md = ["# Reilly / SO(n+2) equivariant summary", "",
          "| n | k | lambda1 | k=1 weight | int II (factor 1) | sum II traces |",
          "|---|---|---|---|---|---|"]
    md += [f"| {r['n']} | {r['k']} | {r['lambda1']:.6g} | {r['w_k1']:.3f} | "
           f"{r['II_coord_factor1']:.4f} | {r['II_trace_sum']:.1e} |" for r in cl]
    md += ["", f"Finite-difference Clifford torus lambda1 = {fd:.6f} (exact 2, rel err {abs(fd-2)/2:.2e}).",
           "", "Lawson and isoparametric rows are literature values, not computed here.",
           "All Clifford cases have lambda1 = n with all first-eigenfunction energy in the k=1 "
           "sector and Hess u_hat = 0, so the defect identity holds trivially there. This is a "
           "consistency check, not evidence about the general conjecture."]
    (ROOT / "results/reilly_so_equivariant_summary.md").write_text("\n".join(md) + "\n")
    print(f"{len(rows)} rows; FD lambda1={fd:.6f}")


if __name__ == "__main__":
    main()
