#!/usr/bin/env python3
"""Checker for HelfgottNextWidthRigidity.md.

Run:  python3 HelfgottNextWidthRigidity.py            (default checks, a few minutes)
      python3 HelfgottNextWidthRigidity.py --n18      (adds N=18, k=2: ~6 min + certificates)
      python3 HelfgottNextWidthRigidity.py --n20      (adds selected N=20, k=2 types: ~10 min)
Needs numpy and scipy from the user site (do not use -I) and a C compiler (cc) for
HelfgottNextWidthRigidity.c, which is compiled into a temporary directory.

Conventions. N = 2m labels. A k-partial is a set of k disjoint edges. A law is exact 2k-wise if every
j-partial, j <= k, is contained in a draw with probability 1/D_j, D_j = (N-1)(N-3)...(N-2j+1).
Width of an overlay component = number of edges of either colour in it (a doubled edge has width 1).
"""
import itertools, os, subprocess, sys, tempfile, time
from collections import Counter
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from scipy.sparse import csr_matrix

HERE = os.path.dirname(os.path.abspath(__file__))
TMP = tempfile.mkdtemp(prefix='nwr_')
GEN = os.path.join(TMP, 'gen')
subprocess.run(['cc', '-O2', '-o', GEN, os.path.join(HERE, 'HelfgottNextWidthRigidity.c')], check=True)
FAIL = []

def check(name, cond):
    print(('PASS ' if cond else 'FAIL ') + name, flush=True)
    if not cond: FAIL.append(name)

# ---------------------------------------------------------------- exact linear algebra / Farkas
def rref(rows, rhs):
    piv = []
    for r, b in zip(rows, rhs):
        r = dict(r)
        for (c, pr, pb) in piv:
            if c in r:
                f = r[c]
                for kk, v in pr.items(): r[kk] = r.get(kk, 0) - f * v
                b -= f * pb
                r = {kk: v for kk, v in r.items() if v != 0}
        if not r:
            if b != 0: return None
            continue
        c = min(r); f = r[c]
        r = {kk: v / f for kk, v in r.items()}; b = b / f
        new = []
        for (c2, pr, pb) in piv:
            if c in pr:
                g = pr[c]; pr = dict(pr)
                for kk, v in r.items(): pr[kk] = pr.get(kk, 0) - g * v
                pb = pb - g * b
                pr = {kk: v for kk, v in pr.items() if v != 0}
            new.append((c2, pr, pb))
        piv = new + [(c, r, b)]
    return piv

def lp_feasible(cnt, nr, nc, b):
    kk = list(cnt.keys())
    A = csr_matrix(([float(cnt[x]) for x in kk], ([x[0] for x in kk], [x[1] for x in kk])), shape=(nr, nc))
    r = linprog(np.zeros(nc), A_eq=A, b_eq=np.array([float(x) for x in b]), bounds=(0, None), method='highs')
    return r.status == 0

def exact_farkas(cnt, nr, nc, b):
    """Return True iff an exact rational w with A^T w >= 0 and b.w < 0 is found (certifies Ay=b, y>=0 infeasible)."""
    kk = list(cnt.keys())
    A = csr_matrix(([float(cnt[x]) for x in kk], ([x[0] for x in kk], [x[1] for x in kk])), shape=(nr, nc))
    bf = np.array([float(x) for x in b])
    res = linprog(np.zeros(nr), A_ub=-A.T, b_ub=np.zeros(nc), A_eq=bf[None, :], b_eq=[-1.0],
                  bounds=(None, None), method='highs-ds')
    if res.status != 0: return False
    w = res.x; s = A.T @ w
    cols = {}
    for (i, j), c in cnt.items(): cols.setdefault(j, {})[i] = F(c)
    tight = [j for j in range(nc) if abs(s[j]) < 1e-7]
    piv = rref([{i: F(b[i]) for i in range(nr) if b[i] != 0}] + [cols[j] for j in tight],
               [F(-1)] + [F(0)] * len(tight))
    if piv is None: return False
    pc = {c for c, _, _ in piv}
    x = {i: F(w[i]).limit_denominator(10 ** 4) for i in range(nr) if i not in pc}
    for c, r, bb in piv: x[c] = bb - sum(v * x[k] for k, v in r.items() if k != c)
    col = [F(0)] * nc
    for (i, j), c in cnt.items(): col[j] += c * x[i]
    return min(col) >= 0 and sum(F(b[i]) * x[i] for i in range(nr)) < 0

# ---------------------------------------------------------------- one-anchor profile LP
def parts(n, mx):
    if n == 0: yield (); return
    for i in range(min(n, mx), 0, -1):
        for p in parts(n - i, i): yield (i,) + p

def ff(x, a):
    r = 1
    for i in range(a): r *= (x - i)
    return r

def avecs(k):
    out = []
    def rec(j, rem, cur):
        if j > k: out.append(tuple(cur)); return
        for a in range(rem // j + 1): rec(j + 1, rem - a * j, cur + [a])
    rec(1, k, [])
    return [a for a in out if any(a)]

def uniform_moment(m, a):
    """E_unif prod_j (c_j)_{a_j}; c_j = number of width-j cycles of a uniform matching against a fixed one."""
    w = sum((j + 1) * x for j, x in enumerate(a)); D = 1
    for i in range(w): D *= (2 * m - 1 - 2 * i)
    v = F(ff(m, w), D)
    for j, x in enumerate(a): v *= F(2 ** j, j + 1) ** x
    return v

def one_anchor_system(m, k, K):
    """Necessary conditions for an exact 2k-wise law with all widths <= K against one anchor:
    a law on profiles (parts <= K) with the uniform factorial moments of weighted degree <= k."""
    P = list(parts(m, K)); cnt = {}; b = []
    for r, a in enumerate(avecs(k)):
        b.append(uniform_moment(m, a))
        for c, p in enumerate(P):
            v = 1
            for j, x in enumerate(a): v *= ff(p.count(j + 1), x)
            if v: cnt[(r, c)] = v
    r = len(b); b.append(F(1))
    for c in range(len(P)): cnt[(r, c)] = 1
    return cnt, len(b), len(P), b

# ---------------------------------------------------------------- matchings, anchors, orbits
def anchors_for(prof, N):
    """R = (0 1)(2 3)...; R' realises the overlay profile prof against R."""
    R = [i ^ 1 for i in range(N)]; Rp = [0] * N; base = 0
    for w in prof:
        if w == 1: Rp[base], Rp[base + 1] = base + 1, base
        else:
            for j in range(w):
                a = base + 2 * j + 1; b = base + (2 * j + 2) % (2 * w)
                Rp[a], Rp[b] = b, a
        base += 2 * w
    return R, Rp

def gens_for(prof, N, one):
    ident = list(range(N)); G = []
    if one:
        g = ident[:]; g[0], g[1] = 1, 0; G.append(g)
        for i in range(N // 2 - 1):
            g = ident[:]; g[2*i], g[2*i+2], g[2*i+1], g[2*i+3] = 2*i+2, 2*i, 2*i+3, 2*i+1; G.append(g)
        return [np.array(g) for g in G]
    comps = []; base = 0
    for w in prof: comps.append((base, w)); base += 2 * w
    for (b, w) in comps:
        if w > 1:
            g = ident[:]
            for p in range(2 * w): g[b + p] = b + (p + 2) % (2 * w)
            G.append(g)
        g = ident[:]
        for p in range(2 * w): g[b + p] = b + (1 - p) % (2 * w)
        G.append(g)
    for i in range(len(comps) - 1):
        (b1, w1), (b2, w2) = comps[i], comps[i + 1]
        if w1 == w2:
            g = ident[:]
            for p in range(2 * w1): g[b1 + p], g[b2 + p] = b2 + p, b1 + p
            G.append(g)
    return [np.array(g) for g in G]

def enumerate_allowed(N, K, anchors):
    fn = os.path.join(TMP, 'al.bin')
    inp = ' '.join(' '.join(map(str, a)) for a in anchors)
    subprocess.run([GEN, str(N), str(K), str(len(anchors)), fn], input=inp.encode(), check=True,
                   stderr=subprocess.DEVNULL)
    return np.fromfile(fn, dtype=np.int8).reshape(-1, N)

def act(g, B):
    out = np.empty_like(B); out[g] = g[B]; return out

def orbit_ids(Ms, gens):
    key = {bytes(r): i for i, r in enumerate(Ms)}
    oid = -np.ones(len(Ms), dtype=np.int64); n = 0
    for i in range(len(Ms)):
        if oid[i] >= 0: continue
        st = [i]; oid[i] = n
        while st:
            j = st.pop()
            for g in gens:
                h = key[bytes(act(g, Ms[j]).astype(np.int8))]
                if oid[h] < 0: oid[h] = n; st.append(h)
        n += 1
    return oid, n

def partial_orbits(N, k, gens):
    edges = [(a, b) for a in range(N) for b in range(a + 1, N)]
    P = []
    def rec(s, used, cur):
        if len(cur) == k: P.append(frozenset(cur)); return
        for i in range(s, len(edges)):
            a, b = edges[i]
            if a in used or b in used: continue
            rec(i + 1, used | {a, b}, cur + [(a, b)])
    rec(0, frozenset(), [])
    idx = {p: i for i, p in enumerate(P)}
    oid = [-1] * len(P); n = 0
    for i, p in enumerate(P):
        if oid[i] >= 0: continue
        st = [p]; oid[i] = n
        while st:
            q = st.pop()
            for g in gens:
                r = frozenset(tuple(sorted((int(g[a]), int(g[b])))) for a, b in q)
                j = idx[r]
                if oid[j] < 0: oid[j] = n; st.append(r)
        n += 1
    return idx, oid, n

def anchor_system(N, k, K, prof):
    """Orbit-reduced LP: exact 2k-wise law on {B: widths of R u B and R' u B all <= K},
    symmetrised over Aut(R, R').  Rows = orbits of k-partials, columns = orbits of allowed B."""
    m = N // 2; one = (list(prof) == [1] * m)
    R, Rp = anchors_for(prof, N)
    al = enumerate_allowed(N, K, [R] if one else [R, Rp])
    gens = gens_for(prof, N, one)
    boid, nb = orbit_ids(al, gens)
    idx, poid, npo = partial_orbits(N, k, gens)
    osize = np.bincount(poid, minlength=npo)
    reps = np.zeros(nb, dtype=np.int64)
    reps[boid[::-1]] = np.arange(len(al))[::-1]
    cnt = Counter()
    for j in range(nb):
        B = al[reps[j]]; E = [(a, int(B[a])) for a in range(N) if a < B[a]]
        for P in itertools.combinations(E, k): cnt[(poid[idx[frozenset(P)]], j)] += 1
    covered = {i for (i, _) in cnt}
    return dict(cnt), npo, nb, [int(x) for x in osize], len(al), len(covered) == npo

def all_partitions(m):
    return [list(p) for p in parts(m, m)]

# ================================================================= checks
t0 = time.time()
print('== 1. One anchor, width <= k+1: closed-form certificates (k = 2, 3)')
# k=2: c1 + 2 c2 = m - 3 c3.  Certificates f >= 0 on admissible lattice points but E_unif f < 0.
def a_(m): return uniform_moment(m, (1, 0))
def b_(m): return uniform_moment(m, (0, 1))
assert all(uniform_moment(m, (2, 0)) == b_(m) for m in range(4, 50))
k2 = {0: (lambda c1, c2: 2*c2 + c1*(c1-3), lambda m: 3*b_(m) - 2*a_(m)),
      1: (lambda c1, c2: F(c2, 2) + c1 - 1,  lambda m: b_(m)/2 + a_(m) - 1),
      2: (lambda c1, c2: c2 + c1*(c1-1) - 1, lambda m: 2*b_(m) - 1)}
ok = True
for res, (f, Ef) in k2.items():
    for c1 in range(60):
        for c2 in range(60):
            if (c1 + 2*c2 - res) % 3 == 0 and f(c1, c2) < 0: ok = False
    for m in range(4, 3001):
        if m % 3 == res and not Ef(m) < 0: ok = False
check('k=2: no exact 4-wise law has all widths <= 3 against a fixed matching, 8 <= N <= 6000', ok)
def t_(m): return uniform_moment(m, (3, 0, 0))
assert all(uniform_moment(m, (1, 1, 0)) == t_(m) and uniform_moment(m, (0, 0, 1)) == F(4, 3) * t_(m) for m in range(5, 40))
k3 = {0: (lambda c1, c2, c3: c3 - c1 + c1*c2 + F(ff(c1, 3), 6),            lambda m: F(5, 2)*t_(m) - a_(m)),
      1: (lambda c1, c2, c3: 15*c3 + 15*c1 - 6*ff(c1, 2) + ff(c1, 3) - 15, lambda m: 21*t_(m) + 15*a_(m) - 6*b_(m) - 15),
      2: (lambda c1, c2, c3: c3 + 2*c2 + ff(c1, 2) - 2,                     lambda m: F(4, 3)*t_(m) + 3*b_(m) - 2),
      3: (lambda c1, c2, c3: c3 + c1*c2 + F(ff(c1, 3), 6) - 1,              lambda m: F(5, 2)*t_(m) - 1)}
ok = True
for res, (f, Ef) in k3.items():
    for c1 in range(40):
        for c2 in range(25):
            for c3 in range(25):
                if (c1 + 2*c2 + 3*c3 - res) % 4 == 0 and f(c1, c2, c3) < 0: ok = False
    for m in range(5, 2001):
        if m % 4 == res and not Ef(m) < 0: ok = False
check('k=3: no exact 6-wise law has all widths <= 4 against a fixed matching, 10 <= N <= 4000', ok)
inf = [all(not lp_feasible(*one_anchor_system(m, k, k + 1)) for m in range(k + 2, 22)) for k in (4, 5)]
check('k=4,5 (LP, float): width <= k+1 against one anchor infeasible for every m in [k+2, 21]', all(inf))

print('== 2. One anchor, width <= k+2 (profile LP)')
f2 = [m for m in range(5, 41) if not lp_feasible(*one_anchor_system(m, 2, 4))]
f3 = [m for m in range(6, 36) if not lp_feasible(*one_anchor_system(m, 3, 5))]
check('k=2, K=4: one-anchor infeasible exactly for m = 5 in [5,40]  (got %s)' % f2, f2 == [5])
check('k=3, K=5: one-anchor infeasible exactly for m in {6,7,8,11} in [6,35]  (got %s)' % f3, f3 == [6, 7, 8, 11])
check('exact Farkas certificates for those one-anchor infeasibilities',
      all(exact_farkas(*one_anchor_system(m, 2, 4)) for m in f2) and
      all(exact_farkas(*one_anchor_system(m, 3, 5)) for m in f3))

print('== 3. Two anchors, k = 2, K = 4 (orbit-reduced LP over Aut(R,R\'))')
EXPECT = {
 12: [],
 14: [[7], [4, 3], [3, 2, 2]],
 16: [[8], [7, 1], [6, 2], [6, 1, 1], [5, 3], [5, 2, 1], [4, 4], [4, 3, 1], [4, 2, 2], [3, 3, 2], [3, 2, 2, 1], [2, 2, 2, 2]],
 18: [[9], [8, 1], [7, 2], [6, 3], [6, 2, 1], [5, 4], [5, 3, 1], [5, 2, 2], [4, 4, 1], [4, 3, 2], [3, 3, 3]],
}
Ns = [12, 14, 16] + ([18] if '--n18' in sys.argv else [])
for N in Ns:
    m = N // 2; feas = []; certs = True
    for prof in all_partitions(m):
        if prof == [1] * m: continue
        cnt, nr, nc, osz, nal, cov = anchor_system(N, 2, 4, prof)
        b = [F(x) for x in osz]          # rows all have the same D_2; scale out
        if cov and lp_feasible(cnt, nr, nc, b): feas.append(prof)
        elif cov: certs &= exact_farkas(cnt, nr, nc, b)
    check('N=%d: feasible two-anchor overlay types (R != R\') = %s' % (N, feas), feas == EXPECT[N])
    check('N=%d: every infeasible type has an exact rational Farkas certificate' % N, certs)
    cnt, nr, nc, osz, nal, cov = anchor_system(N, 2, 4, [1] * m)
    check('N=%d: one anchor feasible (control)' % N, cov and lp_feasible(cnt, nr, nc, [F(x) for x in osz]))
if '--n20' in sys.argv:
    for prof, exp in [([9, 1], True), ([8, 1, 1], True)]:
        cnt, nr, nc, osz, nal, cov = anchor_system(20, 2, 4, prof)
        check('N=20: two-anchor type %s feasible = %s' % (prof, exp), (cov and lp_feasible(cnt, nr, nc, [F(x) for x in osz])) == exp)

print('== 4. Code lemma consequences')
# Lemma B: pairwise |A cap A'| <= s for distinct support points and mu exact 2k-wise force s >= k-1,
# and s = k-1 forces a uniform k-Steiner system.  N=12: s = -1 (no two support points) -> mu is a point mass.
# N=14: s = 0 -> |S| <= N-1 < D_2.
check('N=14: edge-disjoint support has at most 13 < D_2 = 143 members', 13 < 13 * 11)
# N=18: s = 1 = k-1 -> uniform 2-Steiner system of D_2 = 255 matchings; through each edge 15 members
check('N=18: 2-Steiner arithmetic (255 members, 15 through each edge, derived 1-factorization of K_16)',
      17 * 15 == 255 and F(255 * 9, 153) == 15 and 15 * 8 == 16 * 15 // 2)

print('== 5. 2-Steiner systems of perfect matchings (exact cover by MILP)')
def steiner(N, tl=120):
    Ms = []
    def rec(rem, cur):
        if not rem: Ms.append(cur); return
        a = rem[0]
        for i in range(1, len(rem)): rec(rem[1:i] + rem[i + 1:], cur + [(a, rem[i])])
    rec(list(range(N)), [])
    idx = {}; r = []; c = []
    for j, E in enumerate(Ms):
        for P in itertools.combinations(E, 2): r.append(idx.setdefault(P, len(idx))); c.append(j)
    A = csr_matrix((np.ones(len(r)), (r, c)), shape=(len(idx), len(Ms)))
    res = milp(np.zeros(len(Ms)), constraints=LinearConstraint(A, 1, 1), integrality=np.ones(len(Ms)),
               bounds=Bounds(0, 1), options={'time_limit': tl})
    if res.status == 0:
        sol = [Ms[j] for j in range(len(Ms)) if res.x[j] > 0.5]
        cov = Counter(P for E in sol for P in itertools.combinations(E, 2))
        return len(sol) == (N - 1) * (N - 3) and set(cov.values()) == {1} and len(cov) == len(idx)
    return None if res.status == 1 else False
s6, s8, s10 = steiner(6), steiner(8), steiner(10)
check('2-Steiner system of matchings exists on 6 points (verified exact cover)', s6 is True)
check('no 2-Steiner system of matchings on 8 points (MILP infeasible)', s8 is False)
check('2-Steiner system of matchings exists on 10 points: 63 matchings (verified exact cover)', s10 is True)

print('done in %.0f s; %d failures' % (time.time() - t0, len(FAIL)))
sys.exit(1 if FAIL else 0)
