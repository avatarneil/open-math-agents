"""Exact arithmetic certificate for the weighted all-order image schedule."""

from fractions import Fraction
from math import comb

from HelfgottFourFullRange import KAPPA, LENGTH, M, MIN_N, bell, chain_bound
from HelfgottPathPeriods import codebook_sizes
from HelfgottThreeImageAudit import pooled_bound


A = Fraction(107, 100)
B = Fraction(1063, 1000)
Y = Fraction(17, 20)
S = 6699 * 10**20
SEED_ORDER = 10**30
STANDARD = (4, Fraction(5))
IMPROVED = (1000, Fraction(2131, 1000))


def seed_density(n):
    return Fraction(M, M - 1) * (Fraction(1, M) + Fraction(12, 5 * n))


def cutoff_ratio(extra_images, multiplier):
    """Return the numerator and denominator of the raw order cutoff."""
    assert extra_images >= 1
    exponent = 26**extra_images
    multiplier_power = (exponent - 26) // 25
    numerator = Y.numerator * S**exponent * multiplier.denominator**multiplier_power
    denominator = Y.denominator * multiplier.numerator**multiplier_power
    return numerator, denominator


def threshold(extra_images, multiplier=STANDARD[1]):
    """Return the inclusive integer order cutoff."""
    numerator, denominator = cutoff_ratio(extra_images, multiplier)
    return numerator // denominator


def verify():
    assert sum(codebook_sizes(102, (None, 25, 25))) == M
    assert pooled_bound(MIN_N, 101, M) - Fraction(MIN_N, M) < Fraction(6, 5)
    tuple_loss = 1 / (1 - Fraction(comb(LENGTH, 2), MIN_N))
    cyclic = 1 + 2 * seed_density(MIN_N) * (chain_bound(0) + 4 * LENGTH**2)
    cyclic += sum(Fraction(chain_bound(k), MIN_N**k) for k in range(1, 6))
    cyclic += Fraction(bell(LENGTH), MIN_N**6)
    assert KAPPA * tuple_loss * cyclic < A
    assert KAPPA * tuple_loss < B
    assert A + B * Y < 2

    assert seed_density(SEED_ORDER) <= Fraction(1, S)
    assert SEED_ORDER * seed_density(MIN_N)**26 <= Y
    assert SEED_ORDER <= threshold(1)
    for plateau, multiplier in (STANDARD, IMPROVED):
        assert plateau > 2 * A
        assert multiplier * (plateau - 2 * A) >= 2 * B * plateau
        assert multiplier * plateau**25 <= MIN_N**25
        assert plateau**26 <= Y * MIN_N**25
        assert multiplier < S**25

    # For integer L and U, L <= floor(num/den) < U iff
    # L*den <= num < U*den. Avoid large divisions when testing brackets.
    for multiplier, extra, power, lower, upper in (
        (STANDARD[1], 1, 617, 254, 255),
        (STANDARD[1], 2, 16086, 137, 138),
        (STANDARD[1], 3, 418273, 159, 160),
        (IMPROVED[1], 2, 16095, 587, 588),
        (IMPROVED[1], 3, 418533, 164, 165),
    ):
        numerator, denominator = cutoff_ratio(extra, multiplier)
        unit = 10**power
        assert lower * unit * denominator <= numerator < upper * unit * denominator
        print(f"Verified {3 + extra} images, D={multiplier}: "
              f"{lower}*10^{power} <= threshold < {upper}*10^{power}")


if __name__ == "__main__":
    verify()
