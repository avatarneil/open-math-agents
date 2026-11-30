"""Certify intervals for connectivity after three independent graph images."""

from fractions import Fraction
from math import comb

from HelfgottSingleLapSplit import U
from HelfgottThreeConnectedCutoff import (
    CAP, LOCAL_RATIO, N0, P, higher, loss, survival_score,
)


def short_mass_mean(order):
    choices = order - 99
    first = Fraction(300, choices)
    second = comb(100, 2) * Fraction(303, choices) ** 2
    return CAP * order * (first + second)


def neighborhood_failure(order, short_cap):
    addresses = 101 * short_cap
    replays = addresses + comb(addresses, 2)
    return CAP * Fraction(8 * (short_cap + 8 * 203) * replays, order - 7)


def interval_probability(left, right, short_cap):
    eligible = 1 - short_mass_mean(left) / short_cap
    clean = 1 - neighborhood_failure(left, short_cap)
    extra_score = survival_score(LOCAL_RATIO)
    base_score = survival_score(Fraction(short_cap, left))
    expected_score = Fraction(right, P) + CAP * loss(left) * (U + higher(left))
    conditional = clean * (1 + base_score / extra_score) - expected_score / extra_score
    assert eligible > 0 and conditional > 0
    return eligible * conditional


def main():
    assert short_mass_mean(N0) < 319
    intervals = (
        (N0, 10**30, 125_000),
        (10**30, 10**40, 1_000_000),
        (10**40, 48 * 10**49, 100_000_000),
    )
    for left, right, cap in intervals:
        probability = interval_probability(left, right, cap)
        assert probability > Fraction(9, 10)
        print(f"[{left}, {right}]  probability >= {float(probability):.10f}")


if __name__ == "__main__":
    main()
