"""Exact integer certificate for the middle-range three-image theorem.

See HelfgottMiddleExpansion.html for the proof. The check bounds every
integer in each interval [lower, upper] at once, rounding rational terms up.
"""

from math import comb
from fractions import Fraction


GRID = 10**9
SMALL_COMPONENT_CAP = 60


def rounded(numerator, denominator):
    return (GRID * numerator + denominator - 1) // denominator


def small_pair_component_bound():
    """Uniform bound for the expected number of two-color components <=100."""
    n = 4500  # smallest even integer <= any vertex count being certified
    central = sum(
        Fraction(comb(2 * k, k), 4**k) * (1 + Fraction(2 * k + 1, n - 2 * k))
        for k in range(1, 51)
    )
    return Fraction(17, 16) * central / (1 - Fraction(50, n - 99))


def interval_bound(lower, upper, size, length):
    """Return an upper bound times GRID for E[score] + 2 P(exception)."""
    color_cap = (length + 1) // 2
    pool = lower - 3 * color_cap + 1
    joint_pool = lower - 6 * color_cap + 1
    exposures = length * (2 * length - 1)
    bad_slots = length * (length - 1) // 2 + sum(j // 2 for j in range(1, length))
    words = 3 * 2**(length - 1)
    assert 6 * color_cap <= 100 and size <= lower // 2 and pool > exposures

    # x/(x-a) decreases in x; exp(z) <= 1/(1-z) for 0 <= z < 1.
    kernel = rounded(17**2 * lower, 16**2 * joint_pool)
    kernel += rounded(17**2 * upper * pool, 16**2 * words * (pool - exposures))
    deficit = rounded(2 * 17**2 * lower * bad_slots, 16**2 * pool * (size + 1))

    small = rounded(17, lower - 1)  # twice (17/16) * 8/(lower-1)
    overcrowding = rounded(16, SMALL_COMPONENT_CAP + 1)
    large_count = upper // 101
    choices = sum(comb(large_count, j)
                  for j in range(min(large_count, size // 101) + 1))
    large = rounded(2 * 17 * 2**SMALL_COMPONENT_CAP * choices * size**49,
                    16 * lower**49)
    return kernel + deficit + small + overcrowding + large


def certify(first=4501, last=1_000_000_000):
    assert first >= 4501 and small_pair_component_bound() < 8
    lower = first
    blocks = 0
    worst = (0, None)
    while lower <= last:
        upper = min(last, lower * 21 // 20)
        bound, size, length = min(
            (interval_bound(lower, upper, size, length), size, length)
            for size in range(800, min(4900, lower // 2) + 1, 100)
            for length in range(13, 33)
        )
        assert bound < 2 * GRID, (lower, upper, bound, size, length)
        worst = max(worst, (bound, (lower, upper, size, length)))
        lower = upper + 1
        blocks += 1
    print(f"Certified every N in [{first:,}, {last:,}] across {blocks} blocks.")
    print(f"Worst upper bound: {worst[0]}/{GRID}, at (N_min, N_max, s, d)={worst[1]}.")


if __name__ == "__main__":
    certify()
