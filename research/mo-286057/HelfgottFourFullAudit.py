"""Independent, exact arithmetic checks for the weighted fourth-image trace."""

from fractions import Fraction
from functools import cache
from math import comb, factorial

N0 = 583 * 10**21
KAPPA = Fraction(17, 16)
STEPS = 100


@cache
def word_count(last, remaining_one, remaining_two):
    """Count all admissible continuations, including the empty continuation."""
    total = 1
    if last != 0:
        total += word_count(0, remaining_one, remaining_two)
    if last != 1 and remaining_one:
        total += word_count(1, remaining_one - 1, remaining_two)
    if last != 2 and remaining_two:
        total += word_count(2, remaining_one, remaining_two - 1)
    return total


M = word_count(-1, 25, 25)


def off_diagonal_bound(n):
    length = 101
    denominator = n - 6 * length
    slot_pairs = comb(4 * length, 2)
    exceptional_periods = 2 * (length + 1)**2 * ((length + 1)**2 + slot_pairs)
    return KAPPA**2 * (
        Fraction(n * (M + exceptional_periods), denominator * M)
        + Fraction(n * slot_pairs**2, 2 * denominator**2)
    )


def compositions(total):
    """Ordered compositions of a positive surplus, by choosing separators."""
    for separators in range(1 << (total - 1)):
        previous = 0
        parts = []
        for gap in range(1, total):
            if separators & (1 << (gap - 1)):
                parts.append(gap - previous)
                previous = gap
        yield (*parts, total - previous)


@cache
def rank_weight(excess):
    total = 0
    for leaves in range(3):
        surplus = 2 * excess + leaves
        if surplus == 0:
            continue
        for surplus_list in compositions(surplus):
            chains = len(surplus_list) + leaves + excess
            pairings = factorial(2 * chains) // (2**chains * factorial(chains))
            total += pairings * comb(STEPS, chains) * (surplus + 1)**(surplus + 1)
    return 4 * STEPS * total


def bell_number(size):
    # Count partitions with each possible number of blocks via Stirling numbers.
    row = [1]
    for _ in range(size):
        row = [0] + [
            row[k - 1] + (k * row[k] if k < len(row) else 0)
            for k in range(1, len(row) + 1)
        ]
    return sum(row)


def tree_bound(n, threshold):
    count_density = Fraction(1, M) + Fraction(threshold, n)
    weight_density = Fraction(M, M - 1) * (
        Fraction(1, M) + Fraction(2 * threshold, n)
    )
    return n * count_density**2 * weight_density**24


def success_bound(lower, upper, threshold):
    """Bound success uniformly over the entire closed interval."""
    tuple_loss = 1 / (1 - Fraction(comb(STEPS, 2), lower))
    unicyclic = 2 * (Fraction(1, M) + Fraction(threshold, lower)) * (
        rank_weight(0) + 4 * STEPS**2
    )
    complex_cycles = sum(Fraction(rank_weight(k), lower**k) for k in range(1, 6))
    complex_cycles += Fraction(bell_number(STEPS), lower**6)
    trees = max(tree_bound(endpoint, threshold) for endpoint in (lower, upper))
    trace_bound = KAPPA * tuple_loss * (1 + unicyclic + complex_cycles + trees)
    return (1 - Fraction(6, 5 * threshold)) * (2 - trace_bound)


def verify():
    assert M == 669955523203566169623898
    assert off_diagonal_bound(N0) < Fraction(6, 5)
    assert tuple(rank_weight(k) for k in range(6)) == (
        4472888310000,
        2750719538331765990000,
        3842693663798735389938287070000,
        9078275663729194129297444640489790510000,
        31124971446027332622034126557950261445499083540000,
        140828331070746532390566217496812773366284831262491874900000,
    )
    split = 10**30
    low_bound = success_bound(N0, split, 200_000)
    for exponent, multiplier, floor in (
        (507, 1, "0.93247"),
        (619, 1, "0.58339"),
        (618, 25, "0.05223"),
        (617, 264, "0.00265"),
    ):
        upper = multiplier * 10**exponent
        high_bound = success_bound(split, upper, 10**8)
        joint_bound = min(low_bound, high_bound)
        assert joint_bound > Fraction(floor)
        print(f"Through {multiplier} × 10^{exponent}: "
              f"probability > {floor} (bound {float(joint_bound):.12f})")


if __name__ == "__main__":
    verify()
