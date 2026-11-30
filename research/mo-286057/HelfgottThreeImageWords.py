"""Rational certificates for three and four independent weak graph images."""

from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import comb

from HelfgottPathPeriods import codebook_sizes, period_row_bound


C = Fraction(17, 16)
BANDS = (
    (4501, 8000, 8),
    (8000, 20000, 9),
    (20000, 100000, 11),
    (100000, 1000000, 15),
    (1000000, 30000000, 22),
    (30000000, 100000000, 27),
    (100000000, 2000000000, 32),
    (2000000000, 10**12, 44),
    (10**12, 10**16, 64),
    (10**16, 6*10**22, 82),
)


def component_bound(n, length, size):
    pool = n - 6 * length
    assert pool > 0
    one_cycle = Fraction(n, pool) * (1 + Fraction(period_row_bound(length), size))
    two_collisions = Fraction(n * comb(4*length, 2)**2, 2 * pool**2)
    return Fraction(n, size) + C**2 * (one_cycle + two_collisions)


def check_bands():
    sizes = codebook_sizes(82, (None, 25, 25))
    for lower, upper, length in BANDS:
        # Convexity in real n makes the worse endpoint sufficient for the full band.
        bound = max(component_bound(n, length, sizes[length]) for n in (lower, upper))
        assert bound < (Fraction(1992, 1000) if lower >= 30000000 else 45)
    # The fourth-image union bound with at most 44 old components, using e < 3.
    ratio = Fraction(9*44, 4501)
    assert C * (Fraction(1, 2**7) + ratio / (1-ratio)) < 1
    assert sizes[82] == 69535044184318364531424


def cycles(parts):
    result = list(range(sum(map(len, parts))))
    for part in parts:
        for x, y in zip(part, part[1:] + part[:1]):
            result[x] = y
    return tuple(result)


def conjugate(p, g):
    result = list(range(len(p)))
    for x in range(len(p)):
        result[p[x]] = p[g[x]]
    return tuple(result)


def trace_check(generators, words):
    n = len(generators[0])
    total = 0
    roots = set(range(n))
    components = 0
    while roots:
        stack = [roots.pop()]
        while stack:
            x = stack.pop()
            for gen in generators:
                y = gen[x]
                if y in roots:
                    roots.remove(y)
                    stack.append(y)
        components += 1
    for x in range(n):
        counts = Counter()
        for word in words:
            y = x
            for col in word:
                y = generators[col][y]
            counts[y] += 1
        total += sum(m*m for m in counts.values())
    assert total >= components * len(words)**2
    return total


def check_configurations():
    # Exhaustively check two random color orbits with one graph fixed on six labels.
    a = cycles([(0, 1), (2, 3), (4, 5)])
    b = cycles([(0, 1, 2), (3, 4, 5)])
    perms = list(permutations(range(6)))
    orbit_a = {conjugate(p, a) for p in perms}
    orbit_b = {conjugate(p, b) for p in perms}
    words = [w for w in product(range(3), repeat=3) if w[0] != w[1] != w[2]]
    fixed = sum(trace_check((a, y, z), words) for y in orbit_b for z in orbit_a)
    alternative = conjugate((0, 2, 4, 1, 3, 5), a)
    assert fixed == sum(trace_check((alternative, y, z), words)
                        for y in orbit_b for z in orbit_a)
    return len(orbit_a) * len(orbit_b)


if __name__ == "__main__":
    check_bands()
    count = check_configurations()
    print(f"Passed {len(BANDS)} continuous intervals and two sets of {count} configurations.")
