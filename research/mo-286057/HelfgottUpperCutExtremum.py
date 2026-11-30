"""Exact edge and tuple ratios for a fixed balanced cut in a perfect matching."""
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import prod


@lru_cache(maxsize=None)
def falling(n, length):
    return prod(range(n - length + 1, n + 1))


def closed_ratio(n, widths, counts):
    """The two counts in widths are singletons and complete pairs in a tuple."""
    half = n // 2
    singles, doubles = widths
    left_singles, left_doubles = counts
    pairs = singles + doubles
    points = singles + 2 * doubles
    left_pairs = left_singles + left_doubles
    left_points = left_singles + 2 * left_doubles
    num = falling(half//2, left_pairs) * falling(half//2, pairs-left_pairs) * falling(n, points)
    den = falling(half, pairs) * falling(half, left_points) * falling(half, points-left_points)
    return Fraction(num, den)


def crossing_ratio(n, singles, doubles, left_singles):
    # Independently orient source pairs, then use independent bijections in the halves.
    half = n // 2
    left = left_singles + doubles
    points = singles + 2 * doubles
    return Fraction(falling(n, points), 2**(singles+doubles)
                    * falling(half, left) * falling(half, points-left))


def check(n, k, cap):
    budget = 2 * k
    extremum = prod(Fraction(n-2*i-1, n//2-2*i-1) for i in range(k))
    p = cap / extremum
    assert 0 < p < 1
    highest = 0
    # Checking the maximum width suffices by summing over disjoint extensions.
    for doubles in range(k+1):
        singles = budget - 2*doubles
        for left_singles, left_doubles in product(range(singles+1), range(doubles+1)):
            q = p * closed_ratio(n, (singles, doubles), (left_singles, left_doubles))
            f = (1-p) * crossing_ratio(n, singles, doubles, left_singles)
            highest = max(highest, q+f if doubles == 0 else max(q, f))
    assert highest == cap
    return extremum


if __name__ == "__main__":
    for k in (2, 3, 4, 5):
        for cap in (3 * 2**(k-2), 2**k):
            check(10000, k, cap)
    # Largest ratios for full 50-pair prescriptions at the actual budget.
    n = 10**9
    ratio = check(n, 50, 2**50)
    assert ratio == closed_ratio(n, (0, 50), (0, 50))
    assert 2500 < n * (ratio / 2**50 - 1) < Fraction(250001, 100)
    print("Nine exhaustive cylinder-type maxima, including width 100, and the asymptotic coefficient passed.")
