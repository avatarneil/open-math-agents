"""Checks for HelfgottIndependentSeedDeficit.html.

1. The coset-seed translation law on F_2^n is exact through ordered 3-tuples
   and not through 4-tuples (exact rational enumeration, N = 16).
2. Every pair of supported images fails (all pairs at N = 16, random pairs at N = 64).
3. Seed completion refines components (random instances).
4. The two-sided product cap: root location and a rational certificate.
Run: python3 HelfgottIndependentSeedDeficit.py
"""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, log, exp
import random


def structures(n, s):
    """Yield (u, T): nonzero translation u and seed set T = union of s/2 <u>-cosets."""
    N = 1 << n
    for u in range(1, N):
        cosets = sorted({min(x, x ^ u) for x in range(N)})
        for pick in combinations(cosets, s // 2):
            T = frozenset(y for c in pick for y in (c, c ^ u))
            yield u, T


def tuple_prob(xs, ys, u, T, s):
    """Exact P(a(x_i) = y_i) for the uniform compatible bijection given (u, T).

    Source: labels 0..s-1 are the seed; pairs are (s+2i, s+2i+1)."""
    k = 0
    used_edges = {}
    for x, y in zip(xs, ys):
        if x < s:
            if y not in T:
                return F(0)
            k += 1
        else:
            if y in T:
                return F(0)
            p, side = (x - s) // 2, (x - s) % 2
            e = min(y, y ^ u)
            orient = (y == e) ^ side  # which orientation this forces
            if p in used_edges:
                if used_edges[p] != (e, orient):
                    return F(0)
            else:
                if any(v[0] == e for v in used_edges.values()):
                    return F(0)
                used_edges[p] = (e, orient)
    return k, len(used_edges)


def source_types(s, t):
    """Unordered source tuples up to automorphism (ordering is absorbed by ranging over all targets)."""
    S = [0, 1, 2]
    P = lambda i, side: s + 2 * i + side
    if t == 3:
        cands = [S[:3], S[:2] + [P(0, 0)], [S[0], P(0, 0), P(0, 1)], [S[0], P(0, 0), P(1, 0)],
                 [P(0, 0), P(0, 1), P(1, 0)], [P(0, 0), P(1, 0), P(2, 0)]]
    else:
        cands = [[P(0, 0), P(0, 1), P(1, 0), P(1, 1)]]
    return [c for c in cands if sum(x < s for x in c) <= s]


def exact_law_check(n=4, s=4, t=3):
    N = 1 << n
    m = (N - s) // 2
    structs = list(structures(n, s))
    w = F(1, len(structs))
    # representative source labels: three seed labels and three whole pairs
    worst_hi, worst_lo = F(0), None
    for xs in source_types(s, t):
        for ys in permutations(range(N), t):
            tot = F(0)
            for u, T in structs:
                r = tuple_prob(xs, ys, u, T, s)
                if r == 0:
                    continue
                k, j = r
                falling_s = 1
                for i in range(k):
                    falling_s *= s - i
                falling_m = 1
                for i in range(j):
                    falling_m *= m - i
                tot += F(1, falling_s * falling_m * 2 ** j)
            tot *= w
            uni = 1
            for i in range(t):
                uni *= N - i
            ratio = tot * uni
            worst_hi = max(worst_hi, ratio)
            worst_lo = ratio if worst_lo is None else min(worst_lo, ratio)
    return worst_lo, worst_hi


def components(N, edges):
    parent = list(range(N))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for a, b in edges:
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[ra] = rb
    sizes = {}
    for x in range(N):
        r = find(x)
        sizes[r] = sizes.get(r, 0) + 1
    return sizes, find


def image_edges(u, T, N):
    Ts = sorted(T)
    edges = list(zip(Ts, Ts[1:]))  # a connected (path) seed image; any connected graph works
    edges += [(x, x ^ u) for x in range(N) if x not in T and x < (x ^ u)]
    return edges


def failure_check():
    n, s = 4, 2
    N = 16
    structs = list(structures(n, s))
    worst = 0
    for (u, T), (v, T2) in product(structs, structs):
        sizes, _ = components(N, image_edges(u, T, N) + image_edges(v, T2, N))
        worst = max(worst, max(sizes.values()))
        assert max(sizes.values()) <= max(4, 4 * s)
    rng = random.Random(1)
    n, N = 6, 64
    for s in (2, 8, 14):
        cos_cache = {}
        for _ in range(3000):
            pair = []
            for _side in range(2):
                u = rng.randrange(1, N)
                cosets = sorted({min(x, x ^ u) for x in range(N)})
                pick = rng.sample(cosets, s // 2)
                pair.append((u, frozenset(y for c in pick for y in (c, c ^ u))))
            sizes, _ = components(N, image_edges(*pair[0], N) + image_edges(*pair[1], N))
            big = max(sizes.values())
            assert big <= max(4, 4 * s)
            if 4 * s <= 0.9 * N:
                assert big <= 0.9 * N
    return worst


def completion_check():
    rng = random.Random(7)
    for _ in range(500):
        N = rng.choice([20, 30, 40])
        s = rng.choice([2, 4, 6, 8])
        C = list(range(s))
        seed = list(zip(C, C[1:]))  # connected seed
        seedm = [(C[i], C[i + 1]) for i in range(0, s, 2)]  # completion matching
        pairs = [(s + 2 * i, s + 2 * i + 1) for i in range((N - s) // 2)]
        a = list(range(N)); rng.shuffle(a)
        b = list(range(N)); rng.shuffle(b)
        img = lambda p, E: [(p[x], p[y]) for x, y in E]
        _, f1 = components(N, img(a, seed + pairs) + img(b, seed + pairs))
        _, f2 = components(N, img(a, seedm + pairs) + img(b, seedm + pairs))
        for x in range(N):
            for y in range(N):
                if f2(x) == f2(y):
                    assert f1(x) == f1(y)


def product_cap():
    eta = F(1, 16) * F(1, 17)  # Bhatia-Davis: var of a mean-zero variable in [-1/17, 1/16]
    assert F(16, 17) - 1 == F(-1, 17)

    # float root of 10(1+eta) r^101 = ((1-eta)^100/(1+eta))^(1/99)
    e = float(eta)
    target = (100 * log(1 - e) - log(1 + e)) / 99
    ln_r = (target - log(10) - log(1 + e)) / 101
    root = 1 - exp(ln_r)
    # rational certificate at rho = 2.2613%: raise to the 99th power
    r = 1 - F(22613, 1000000)
    lhs = (10 * (1 + eta)) ** 99 * r ** (101 * 99)
    rhs = (1 - eta) ** 100 / (1 + eta)
    assert lhs < rhs
    return eta, root


if __name__ == "__main__":
    for s in (2, 4, 6):
        lo, hi = exact_law_check(4, s, 3)
        assert lo == hi == 1, (s, lo, hi)
        print(f"N=16 s={s}: every ordered 3-tuple has exactly uniform probability")
    lo, hi = exact_law_check(4, 4, 4)
    assert lo == 0 and hi > 2
    print(f"N=16 s=4 at width 4: ratios range over [{lo}, {hi}] (not admissible)")
    print("largest component over all 14400 supported pairs at N=16, s=2:", failure_check())
    completion_check()
    print("seed completion refines components on 500 random instances")
    eta, root = product_cap()
    print(f"relative two-sided error eta = {eta}; product cap root rho = {100*root:.5f}%")
    print("rational certificate: positive success limit at rho = 2.2613% verified")
