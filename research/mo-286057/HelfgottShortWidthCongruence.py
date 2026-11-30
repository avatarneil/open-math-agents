"""Exact arithmetic checks for HelfgottShortWidthCongruence.html."""

from fractions import Fraction
from math import comb, factorial

from HelfgottBinarySubspaceProduct import partitions, pattern_counts, uniform_type_prob


def verify_zero_residue():
    for t, h in [(4, 2), (5, 2), (6, 3), (7, 3)]:
        m = t * (t + 2)
        mean = sum(Fraction(1, 2 * j) for j in range(1, h + 1))
        lower = mean - mean**2 * (1 + Fraction(h, m - 2 * h)) / 2
        upper = Fraction(1, 2) - Fraction(3, 8 * (t + 1))
        assert lower > upper
        print(f"t={t}: zero-residue bounds {lower} > {upper}")


def central(n):
    return Fraction(comb(2 * n, n), 4**n)


def exact_profile_weights(m, t):
    if t == 1:
        assert m >= 2 and m % 2 == 0
        weight = Fraction(m, 2 * (2 * m - 1))
        yield (2,) * (m // 2), 1 - weight
        yield (2,) * ((m - 2) // 2) + (1, 1), weight
        return

    q = t + 1
    signed = [Fraction(1)] + [central(u) - central(u - 1) for u in range(1, q)]
    for mass in range(q):
        factor = sum(signed[u] * central(m - mass - u) for u in range(q - mass))
        factor /= central(m)
        blocks, extra = divmod(m - mass, q)
        assert blocks >= extra and factor > 0
        filler = (q + 1,) * extra + (q,) * (blocks - extra)
        for short in partitions(mass):
            weight = factor
            for j in set(short):
                count = short.count(j)
                weight /= (2 * j)**count * factorial(count)
            yield filler + short, weight


def verify_cross_pins(m, t):
    reference = {}
    for widths in partitions(m):
        weight = uniform_type_prob(widths, m)
        for pattern, count in pattern_counts(widths, t).items():
            reference[pattern] = reference.get(pattern, 0) + weight * count

    actual = {}
    for widths, weight in exact_profile_weights(m, t):
        assert sum(widths) == m
        assert max(widths) <= (2 if t == 1 else t + 2)
        for pattern, count in pattern_counts(widths, t).items():
            actual[pattern] = actual.get(pattern, 0) + weight * count

    assert actual == reference
    print(f"m={m}, t={t}: all {len(reference)} cross-pin pattern means match exactly")


if __name__ == "__main__":
    verify_zero_residue()
    verify_cross_pins(m=4, t=1)
    verify_cross_pins(m=8, t=2)
