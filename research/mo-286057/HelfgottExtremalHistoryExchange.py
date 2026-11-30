"""Checker for HelfgottExtremalHistoryExchange.html (MO 286057(b), matching case).

Run:  python3 HelfgottExtremalHistoryExchange.py         (numpy, scipy; about a minute)

Parts
 1. Exact star identity (Fractions).  N=8, pins of <=1 edge.  A = gR for uniform g,
    B = g X with X from a fixed-anchor exact law (every R u X component <= 4 labels).
    Checks: every bi-moment E[1_e(A) 1_f(B)] equals u(e)u(f) = 1/49 exactly; every
    supported (A,B) has cap 4; but the product of the two marginal supports contains
    Hamiltonian pairs.  So exact product moments do not imply a capped rectangle.
 2. Anchor caps by LP.  For N=8,10 and d=1,2: the least cap K (labels) for which
    Cap_K(R_1) n ... n Cap_K(R_p) carries an exact d-pin law, for every anchor family
    up to relabelling (p=1,2 exhaustive by orbit type; p=3 sampled).  These are the
    answer sets the lazy adversary needs.
 3. Translation family on F_2^n (N=8,16,32): a genuine independent product of exact
    single-edge laws with every cross union capped at 4 labels; it covers only a
    vanishing fraction of two-edge pins.
"""
import itertools, math, random, sys
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog


def matchings(n):
    def rec(free):
        if not free:
            yield []
            return
        a = free[0]
        for i in range(1, len(free)):
            rest = free[1:i] + free[i + 1:]
            for m in rec(rest):
                yield [(a, free[i])] + m
    for m in rec(list(range(n))):
        p = [0] * n
        for a, b in m:
            p[a] = b; p[b] = a
        yield tuple(p)


def comp_sizes(a, b):
    n = len(a); seen = [False] * n; out = []
    for v in range(n):
        if seen[v]:
            continue
        s = 0; u = v
        while True:
            seen[u] = True; seen[a[u]] = True; s += 2
            w = b[a[u]]
            if w == v:
                break
            u = w
        out.append(s)
    return out


def cap(a, b):
    return max(comp_sizes(a, b))


def edges_of(m):
    return frozenset((u, m[u]) for u in range(len(m)) if u < m[u])


def pins(n, d):
    E = [(i, j) for i in range(n) for j in range(i + 1, n)]
    out = []
    for k in range(1, d + 1):
        for P in itertools.combinations(E, k):
            vs = [x for e in P for x in e]
            if len(set(vs)) == 2 * k:
                out.append(frozenset(P))
    return out


def u_pin(n, k):
    p = Fraction(1)
    for j in range(k):
        p /= (n - 1 - 2 * j)
    return p


def feature_matrix(M, P):
    Es = [edges_of(m) for m in M]
    F = np.zeros((len(P), len(M)))
    for j, e in enumerate(Es):
        for i, p in enumerate(P):
            if p <= e:
                F[i, j] = 1.0
    return F


def exact_feasible(F, cols, target):
    """Is target in conv(F[:,cols])?  (LP feasibility, tolerance 1e-9)"""
    if len(cols) == 0:
        return False
    A = np.vstack([F[:, cols], np.ones((1, len(cols)))])
    b = np.concatenate([target, [1.0]])
    r = linprog(np.zeros(len(cols)), A_eq=A, b_eq=b, bounds=(0, None), method="highs")
    return r.status == 0


# ---------------------------------------------------------------- part 1
def part1():
    n = 8; m = n // 2
    M = list(matchings(n)); idx = {x: i for i, x in enumerate(M)}
    R = M[0]
    # fixed-anchor law: X = R with prob 1/7; else uniform among the 6 matchings that
    # pair the 4 R-edges into two 4-cycles and rematch both pairs (prob 6/7 total).
    redges = sorted(edges_of(R))
    law = {R: Fraction(1, 7)}
    full = []
    for pairing in [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]:
        opts = []
        for (i, j) in pairing:
            (a, b), (c, e) = redges[i], redges[j]
            opts.append([((a, c), (b, e)), ((a, e), (b, c))])
        for ch in itertools.product(*opts):
            p = [0] * n
            for pr in ch:
                for (x, y) in pr:
                    p[x] = y; p[y] = x
            full.append(tuple(p))
    for X in full:
        law[X] = Fraction(6, 7) / len(full)
    assert all(cap(R, X) <= 4 for X in law)
    # marginal of X exact for single edges
    for e in itertools.combinations(range(n), 2):
        pr = sum(w for X, w in law.items() if X[e[0]] == e[1])
        assert pr == Fraction(1, n - 1), (e, pr)
    # joint law of (gR, gX) over all g in S_8
    joint = {}
    for g in itertools.permutations(range(n)):
        ginv = [0] * n
        for i, x in enumerate(g):
            ginv[x] = i
        A = tuple(g[R[ginv[v]]] for v in range(n))
        for X, w in law.items():
            B = tuple(g[X[ginv[v]]] for v in range(n))
            joint[(A, B)] = joint.get((A, B), 0) + w
    tot = sum(joint.values())
    joint = {k: v / tot for k, v in joint.items()}
    E = list(itertools.combinations(range(n), 2))
    bad = 0
    for e in E:
        for f in E:
            pr = sum(w for (A, B), w in joint.items() if A[e[0]] == e[1] and B[f[0]] == f[1])
            if pr != Fraction(1, (n - 1) ** 2):
                bad += 1
    capmax = max(cap(A, B) for (A, B) in joint)
    SA = {A for (A, B) in joint}; SB = {B for (A, B) in joint}
    ham = sum(1 for A in SA for B in SB if cap(A, B) == n)
    print(f"[1] N=8 star law: {len(joint)} supported pairs, bi-moment mismatches {bad}, "
          f"max cap {capmax}; marginal supports {len(SA)} x {len(SB)} contain {ham} Hamiltonian pairs")
    assert bad == 0 and capmax == 4 and ham > 0


# ---------------------------------------------------------------- part 2
def orbit_reps_pairs(M):
    """one anchor pair per cycle type of R1 u R2 (R1 fixed = M[0])"""
    R = M[0]; seen = {}
    for X in M:
        t = tuple(sorted(comp_sizes(R, X)))
        seen.setdefault(t, X)
    return R, seen


def part2():
    for n, d in [(8, 1), (10, 1), (12, 1), (12, 2)]:
        M = list(matchings(n)); P = pins(n, d)
        F = feature_matrix(M, P)
        target = np.array([float(u_pin(n, len(p))) for p in P])
        Ks = list(range(4, n + 1, 2))

        def mincap(anchors):
            for K in Ks:
                if K < 2 * d + 2:
                    continue
                cols = [j for j, X in enumerate(M) if all(cap(A, X) <= K for A in anchors)]
                if exact_feasible(F, cols, target):
                    return K
            return None
        R, reps = orbit_reps_pairs(M)
        one = mincap([R])
        two = {t: mincap([R, X]) for t, X in reps.items()}
        rng = random.Random(1)
        three = max(mincap([R, rng.choice(M), rng.choice(M)]) or n + 2 for _ in range(6))
        print(f"[2] N={n} d={d}: one anchor K={one}; two anchors worst K={max(two.values())} "
              f"by type {two}; three anchors (6 samples) worst K={three}")


# ---------------------------------------------------------------- part 3
def part3():
    """Translation matchings x -> x xor v on F_2^n: an independent product of exact
    single-edge laws (uniform v != 0 on both sides) with every cross union capped at 4.
    For two-edge pins this family fails: a 2-pin {x->y, z->w} is covered only if
    x^y == z^w."""
    for n in (8, 16, 32):
        T = [tuple(x ^ v for x in range(n)) for v in range(1, n)]
        # exact edge marginal: each pair {x,y} lies in exactly one translation
        cnt = {}
        for t in T:
            for e in edges_of(t):
                cnt[e] = cnt.get(e, 0) + 1
        assert len(cnt) == n * (n - 1) // 2 and set(cnt.values()) == {1}
        mx = max(cap(a, b) for a in T for b in T)
        cov2 = sum(1 for (a, b) in itertools.combinations(range(n), 2)
                   for (c, e) in itertools.combinations(range(n), 2)
                   if len({a, b, c, e}) == 4 and (a ^ b) == (c ^ e))
        tot2 = sum(1 for (a, b) in itertools.combinations(range(n), 2)
                   for (c, e) in itertools.combinations(range(n), 2)
                   if len({a, b, c, e}) == 4)
        print(f"[3] N={n}: translation law exact on single edges, max cross cap {mx}; "
              f"covers {cov2}/{tot2} ordered two-edge pins")
        assert mx == 4


if __name__ == "__main__":
    part1(); part2(); part3()
