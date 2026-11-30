"""Exact checks for the all-order schedule from the corrected count recurrence."""
from fractions import Fraction as Q

from HelfgottFourFullRange import KAPPA, LENGTH, M, MIN_N, bell, chain_bound

A = Q(107, 100)
B = 18_000_000
C = Q(199, 100)
D = 39_000_000
SEED_DENOMINATOR = 6699 * 10**20
SEED_ORDER = 10**30


def seed_density(n):
    return Q(1, M) + Q(6, 5 * n)


def threshold(extra_images):
    """Largest integer allowed by the closed-form threshold."""
    exponent = 26**extra_images
    numerator = C.numerator * SEED_DENOMINATOR**exponent
    denominator = C.denominator * D**((exponent - 1) // 25)
    return numerator // denominator


def verify():
    tuple_loss = 1 / (1 - Q(4950, MIN_N))
    unicyclic_coefficient = 2 * (chain_bound(0) + 4 * LENGTH**2)
    higher_excess = sum(Q(chain_bound(k), MIN_N**k) for k in range(1, 6))
    higher_excess += Q(bell(LENGTH), MIN_N**6)
    assert KAPPA * tuple_loss * (
        1 + unicyclic_coefficient * seed_density(MIN_N) + higher_excess
    ) < A
    assert KAPPA * tuple_loss * 2**24 < B

    assert seed_density(SEED_ORDER) <= Q(1, SEED_DENOMINATOR)
    assert A + B * SEED_ORDER * seed_density(MIN_N)**26 < C < 2
    assert D * (C - A) >= B * C
    assert D * C**25 <= MIN_N**25
    assert D < SEED_DENOMINATOR**25

    first_threshold = threshold(1)
    assert SEED_ORDER <= first_threshold
    for extra_images, lower, upper in (
        (1, 15 * 10**611, 16 * 10**611),
        (2, 52 * 10**15900, 53 * 10**15900),
        (3, 5 * 10**413429, 6 * 10**413429),
    ):
        assert lower <= threshold(extra_images) < upper
        print(f"Verified the threshold bracket for {3 + extra_images} images.")


if __name__ == "__main__":
    verify()
