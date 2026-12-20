"""Coxeter-tile nodal-domain attack (Choe-Soret mechanism, generalized).

Model: a Lawson-type surface xi_{m,k} tiled by |G| congruent tiles, G = D_{m+1} x D_{k+1}
(Coxeter generators s1,s2 | t1,t2). Tiles = elements of G; tiles g, g*s are adjacent across
mirror s. A G-equivariant eigenfunction of 1-dim character chi takes sign chi(g) on tile g
(assuming constant sign on the fundamental tile -- MODEL ASSUMPTION, not proved).
Nodal domains = components of the 'same-sign' tile graph. Courant: a first eigenfunction has
exactly 2 nodal domains, so any character forcing >= 3 cannot carry lambda_1.
"""
import itertools, json, sys
from collections import deque

def dihedral(n):  # elements (r, f): rotation r mod n, flip f; generators s=(0,1), s'=(1,1)
    els = [(r, f) for r in range(n) for f in (0, 1)]
    def mul(a, b):
        r1, f1 = a; r2, f2 = b
        return ((r1 + (-r2 if f1 else r2)) % n, f1 ^ f2)
    return els, mul, [(0, 1), (1, 1)]

def components(m, k, chi):
    A, ma, ga = dihedral(m + 1); B, mb, gb = dihedral(k + 1)
    gens = [(g, None) for g in ga] + [(None, g) for g in gb]
    def sign(x):  # chi on generators -> character value via word parity
        (r, f), (q, h) = x
        # dihedral 1-dim chars: chi(s), chi(s'); rotation s's'^-1 has value chi(s)chi(s')
        v = 1
        v *= (chi[0] * chi[1]) ** r
        v *= chi[0] if f else 1
        v *= (chi[2] * chi[3]) ** q
        v *= chi[2] if h else 1
        return v
    seen, comp = set(), 0
    for x in itertools.product(A, B):
        if x in seen: continue
        comp += 1; dq = deque([x]); seen.add(x)
        while dq:
            a, b = dq.popleft()
            for ga_, gb_ in gens:
                y = (ma(a, ga_) if ga_ else a, mb(b, gb_) if gb_ else b)
                if y not in seen and sign(y) == sign((a, b)):
                    seen.add(y); dq.append(y)
    return comp

def valid(m, k, chi):  # character must be well defined: odd dihedral forces chi(s)=chi(s')
    return ((m + 1) % 2 == 0 or chi[0] == chi[1]) and ((k + 1) % 2 == 0 or chi[2] == chi[3])

out = []
N = int(sys.argv[1]) if len(sys.argv) > 1 else 12
for m in range(1, N + 1):
    for k in range(1, m + 1):
        chars = [c for c in itertools.product((1, -1), repeat=4) if valid(m, k, c) and c != (1,)*4]
        nod = {str(c): components(m, k, c) for c in chars}
        two = [c for c, v in nod.items() if v == 2]
        out.append(dict(m=m, k=k, genus=m * k, tiles=4 * (m + 1) * (k + 1),
                        courant_admissible=two, min_nodal=min(nod.values())))
json.dump(out, open('benchmarks/coxeter_nodal_results.json', 'w'), indent=1)
adm = sum(1 for r in out if r['courant_admissible'])
print(f"{len(out)} surfaces; with Courant-admissible nontrivial character: {adm}")
for r in out[:6]: print(r)
