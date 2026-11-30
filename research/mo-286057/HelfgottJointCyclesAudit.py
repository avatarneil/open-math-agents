#!/usr/bin/env python3
"""Independent exact finite checks for HelfgottJointMacroscopicCycles.html.

Run with Python 3, using only the standard library. Blue matchings are
enumerated as edge sets, and their profiles are found by graph traversal.
The design sampler is reconstructed from signed partition coefficients.
All probability, moment, and truncation comparisons use exact rationals.
The checks cover finite cases; the limiting arguments require a proof.
"""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import comb, factorial, prod


@cache
def partitions(n, cap=None):
    if n == 0:
        return ((),)
    return tuple(
        (j,) + rest
        for j in range(min(n, cap or n), 0, -1)
        for rest in partitions(n - j, j)
    )


@cache
def h(n):
    return Q(comb(2 * n, n), 4**n) if n >= 0 else Q(0)


@cache
def weight(profile):
    return Q(1, prod((2 * j)**c * factorial(c)
                     for j, c in Counter(profile).items()))


@cache
def beta(n):
    return sum((-1)**len(p) * weight(p) for p in partitions(n))


def multiplicity(profile):
    return prod(factorial(c) for c in Counter(profile).values())


def ordered_marks(counts, lengths):
    return prod(
        prod(counts[j] - i for i in range(c)) if counts[j] >= c else 0
        for j, c in Counter(lengths).items()
    )


def scale(m, a, u):
    return 2 * (m - u) * h(m - u) * prod(2 * j for j in a)


def kernel_over_scale(m, a, u, counts):
    return sum(
        Q(m - sum(a) - r, m - r)
        * ordered_marks(counts, (*a, m - sum(a) - r)) * h(u - r)
        for r in range(u + 1)
    )


def direct_design(m, a, u):
    """Extract residual coefficients by expanding uniform binomial moments."""
    law = {}
    for r in range(u + 1):
        for p in partitions(r):
            coefficient = sum(
                (-1)**len(extra) * weight(extra) * h(m - r - j)
                for j in range(u - r + 1)
                for extra in partitions(j)
            )
            p_full = tuple(sorted((*p, *a, m - sum(a) - r), reverse=True))
            assert p_full not in law
            law[p_full] = weight(p) * coefficient / h(m)
            assert law[p_full] > 0
    assert sum(law.values()) == 1
    return law


def blue_matchings(vertices):
    if not vertices:
        yield ()
        return
    v, *rest = vertices
    for i, w in enumerate(rest):
        for matching in blue_matchings(rest[:i] + rest[i + 1:]):
            yield ((v, w), *matching)


def components(m, blue):
    neighbor = dict(blue)
    neighbor.update({w: v for v, w in blue})
    unseen = set(range(2 * m))
    lengths = []
    while unseen:
        stack = [unseen.pop()]
        size = 0
        while stack:
            v = stack.pop()
            size += 1
            for w in (v ^ 1, neighbor[v]):
                if w in unseen:
                    unseen.remove(w)
                    stack.append(w)
        assert size % 2 == 0
        lengths.append(size // 2)
    return tuple(sorted(lengths, reverse=True))


def admissible_designs(m):
    for u in range((m + 1) // 2):
        for total in range(m - 2 * u):
            for a in partitions(total):
                if all(j > u for j in a):
                    yield a, u


def check_designs():
    cases = edges = tied = matching_count = 0
    for m in range(1, 7):
        profiles = defaultdict(list)
        for blue in blue_matchings(list(range(2 * m))):
            profiles[components(m, blue)].append(blue)
        n = sum(map(len, profiles.values()))
        matching_count += n
        assert profiles.keys() == set(partitions(m))
        for p, matchings in profiles.items():
            assert Q(len(matchings), n) == weight(p) / h(m)

        for a, u in admissible_designs(m):
            law = direct_design(m, a, u)
            edge_counts = defaultdict(Counter)
            for p, matchings in profiles.items():
                density = scale(m, a, u) * kernel_over_scale(m, a, u, Counter(p))
                assert density == law.get(p, 0) / Q(len(matchings), n)
                assert density <= factorial(len(a) + 1) * (2 * m)**(len(a) + 1)
                if density and m - sum(a) - sum(j for j in p if j <= u) in a:
                    tied += 1
                if p in law:
                    for matching in matchings:
                        for order in range(1, u + 1):
                            edge_counts[p].update(combinations(matching, order))
            all_edges = tuple(combinations(range(2 * m), 2))
            for order in range(1, u + 1):
                target = Q(1, prod(2 * m - 2 * i - 1 for i in range(order)))
                for prescribed in combinations(all_edges, order):
                    if len({v for e in prescribed for v in e}) != 2 * order:
                        continue
                    probability = sum(
                        law[p] * Q(edge_counts[p][prescribed], len(profiles[p]))
                        for p in law
                    )
                    assert probability == target, (m, a, u, prescribed)
                    edges += 1
            cases += 1
    return matching_count, cases, edges, tied


def candidate_prefixes(m, delta):
    for s in range(1, (m + 1) // 2):
        if s >= delta * m:
            for prefix in partitions(m - s):
                if prefix[-1] > s:
                    yield prefix, s


def check_inversion():
    comparisons = truncations = coefficients = 0
    for m in range(4, 19):
        profiles = [(p, Counter(p)) for p in partitions(m)]
        for delta in (Q(1, 6), Q(1, 4)):
            for k in range(1, m + 1):
                candidates = [(p, s) for p, s in candidate_prefixes(m, delta)
                              if len(p) == k]
                if not candidates:
                    continue
                cutoffs = range(1, int(delta * m / 2) + 1)
                for t in cutoffs:
                    coefficient_l1 = sum(
                        Q(m - s, p[-1]) * abs(beta(s - u))
                        / (multiplicity(p) * scale(m, p[:-1], u))
                        for p, s in candidates for u in range(t, s + 1)
                    )
                    # 2 sqrt(2) / delta times m ** (k - 1/2).
                    assert coefficient_l1**2 <= 8 * m**(2 * k - 1) / delta**2
                    coefficients += 1
                for profile, counts in profiles:
                    dropped_l1 = {t: Q(0) for t in cutoffs}
                    for p, s in candidates:
                        a, last = p[:-1], p[-1]
                        terms = [
                            Q(m - s, last) * beta(s - u)
                            * kernel_over_scale(m, a, u, counts) / multiplicity(p)
                            for u in range(s + 1)
                        ]
                        assert sum(terms) == int(profile[:k] == p), (m, p, profile)
                        comparisons += 1
                        for t in cutoffs:
                            dropped_l1[t] += abs(sum(terms[:t]))
                    for t, error in dropped_l1.items():
                        # Worst over all eligible prefix tests with |F| <= 1.
                        # Bound is 4 sqrt(2) delta**(-k - 3/2) sqrt(t/m).
                        assert error**2 <= Q(32 * t, m) / delta**(2 * k + 3)
                        truncations += 1
    return comparisons, truncations, coefficients


def main():
    for n in range(19):
        assert sum(beta(j) * h(n - j) for j in range(n + 1)) == (n == 0)
        assert sum(weight(p) for p in partitions(n)) == h(n)
        assert h(n)**2 <= Q(1, n + 1)
        if n:
            assert h(n)**2 >= Q(1, 4 * n)
            assert sum(h(j) for j in range(n))**2 <= 4 * n
    matchings, designs, edges, tied = check_designs()
    comparisons, truncations, coefficients = check_inversion()
    print(f"{matchings} blue matchings, {designs} designs, {edges} edge marginals")
    print(f"{tied} nonzero design/profile cases where the last mark repeats")
    print(f"{comparisons} pointwise inversions, {truncations} deletion bounds, "
          f"{coefficients} coefficient bounds")


if __name__ == "__main__":
    main()
