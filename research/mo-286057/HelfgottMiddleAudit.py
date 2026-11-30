"""Recompute the six interval bounds with exact rationals.

Use the author's search only to select a witness, then verify that witness
against independently transcribed formulas and check upward rounding.
"""

from fractions import Fraction
from math import comb

import HelfgottMiddleExpansion as author


FIRST = 4501
LAST = 10**9
C = Fraction(17, 16)


def pair_sum_upper():
    even_floor = FIRST - 1
    return C * sum(
        Fraction(comb(2 * k, k), 4**k)
        * (1 + Fraction(2 * k + 1, even_floor - 2 * k))
        for k in range(1, 51)
    ) / (1 - Fraction(50, even_floor - 99))


def score_terms(lower, upper, cutoff, depth):
    assert 100 < cutoff <= lower // 2
    assert 6 * ((depth + 1) // 2) <= 100
    labels_per_color = 3 * ((depth + 1) // 2)
    single_pool = lower - labels_per_color + 1
    double_pool = lower - 2 * labels_per_color + 1
    assert double_pool > 0
    rank_exponent = Fraction(comb(2 * depth, 2), single_pool)
    assert rank_exponent < 1
    rejections = sum(
        (step - 1) + (step // 2 if step < depth else 0)
        for step in range(1, depth + 1)
    )
    max_large = upper // 101
    candidates = 2**60 * sum(
        comb(max_large, count)
        for count in range(min(max_large, cutoff // 101) + 1)
    )
    return (
        C**2 * Fraction(lower, double_pool),
        C**2 * Fraction(upper, 3 * 2 ** (depth - 1)) / (1 - rank_exponent),
        2 * C**2 * Fraction(lower * rejections, single_pool * (cutoff + 1)),
        2 * 8 * C / (lower - 1),
        Fraction(2 * 8, 61),
        2 * C * candidates * Fraction(cutoff, lower)**49,
    )


def main():
    pair_bound = pair_sum_upper()
    assert pair_bound < 8
    lower = FIRST
    worst = 0
    blocks = 0
    while lower <= LAST:
        upper = min(LAST, lower + lower // 20)
        reported, cutoff, depth = min(
            (author.interval_bound(lower, upper, cutoff, depth), cutoff, depth)
            for cutoff in range(800, min(4900, lower // 2) + 1, 100)
            for depth in range(13, 33)
        )
        terms = score_terms(lower, upper, cutoff, depth)
        scaled = [term * 10**9 for term in terms]
        rounded = sum(-(-term.numerator // term.denominator) for term in scaled)
        assert sum(terms) <= Fraction(rounded, 10**9) < 2
        assert rounded == reported, (lower, upper, cutoff, depth)
        worst = max(worst, rounded)
        lower = upper + 1
        blocks += 1
    assert lower == LAST + 1
    print(f"Two-color small-component expectation bound: {float(pair_bound):.9f}")
    print(f"Verified {blocks} intervals end to end. Worst score: {worst}/1000000000.")


if __name__ == "__main__":
    main()
