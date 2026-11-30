"""Exact checks for the planted-cut partition join construction."""

from fractions import Fraction
from math import comb, factorial
from itertools import permutations
from collections import Counter


def closed_probability(n, d):
    if d % 2:
        return Fraction(0)
    return Fraction(comb(n // 2, d // 2), comb(n, d))


def mixed_cut_bound(n, uniform_count, planted_count, minimum=2):
    """Expected number of shared closed cuts with size in [minimum, n/2]."""
    m = n // 2
    return sum(
        comb(m, a) * comb(m, d - a)
        * closed_probability(n, d)**uniform_count
        * (closed_probability(m, a) * closed_probability(m, d - a))**planted_count
        for d in range(minimum, m + 1, 2)
        for a in range(d + 1)
    )


def check_tuple_formula():
    n = 8
    m = n // 2
    count = Counter()
    total = 0
    for image in permutations(range(n)):
        if any((image[i] < m) != (image[i + 1] < m) for i in range(0, n, 2)):
            continue
        total += 1
        count.update((image[:3],))
    assert total == comb(m, m // 2) * factorial(m)**2
    for targets in permutations(range(n), 3):
        if (targets[0] < m) != (targets[1] < m):
            expected = 0
        elif (targets[0] < m) == (targets[2] < m):
            expected = Fraction(1, 6 * 4 * 3 * 2)
        else:
            expected = Fraction(1, 3 * 4 * 3 * 4)
        assert Fraction(count[targets], total) == expected


if __name__ == "__main__":
    check_tuple_formula()
    for n in range(8, 101, 4):
        m = n // 2
        for d in range(2, m + 1, 2):
            b = comb(n, d)
            for a in range(d + 1):
                h = comb(m, a) * comb(m, d - a)
                pu = closed_probability(n, d)
                pp = closed_probability(m, a) * closed_probability(m, d - a)
                assert h <= b and b * pu**2 <= 1 and h * pp**2 <= 1
                for u, p in [(1, 2), (2, 1), (3, 0)]:
                    assert b * (h * pu**u * pp**p)**2 <= 1
    for n in (32, 128, 512):
        print(n, [f"{float(mixed_cut_bound(n, u, 3-u)):.5g}" for u in (1, 2, 3)],
              "half-size cut bounds",
              [f"{float(mixed_cut_bound(n, u, 3-u, n//2)):.5g}" for u in (1, 2, 3)])
