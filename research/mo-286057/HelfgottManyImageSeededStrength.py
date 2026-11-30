#!/usr/bin/env python3
"""Check the scalar cutoff arithmetic in HelfgottManyImageSeededStrength.html."""

from math import log, log1p, sqrt


def leading_exponent(strength: int, stages: int) -> float:
    return (strength // 4) ** stages * log(strength)


def rounded_strength(density_log: float, stages: int) -> int:
    """Find the first multiple of four on the sufficient side."""
    low, high = 24, 25
    while leading_exponent(4 * high, stages) < density_log:
        high *= 2
    while high - low > 1:
        middle = (low + high) // 2
        if leading_exponent(4 * middle, stages) >= density_log:
            high = middle
        else:
            low = middle
    return 4 * high


def uncapped_cutoff(strength: int, stages: int) -> int:
    """Use exact integers for the modest-size examples below."""
    half_walk = strength // 4
    cutoff = strength + 2
    for _ in range(stages - 1):
        cutoff = cutoff**2 * (cutoff - 1) ** (half_walk - 1) // 2
    return cutoff


def check_example() -> None:
    stages = 2
    order_log = 10**12
    density_log = sqrt(order_log)
    strength = rounded_strength(density_log, stages)
    half_walk = strength // 4
    cutoff = uncapped_cutoff(strength, stages)
    cutoff_log = log(cutoff)
    marked_exponent = half_walk * log(cutoff - 1)
    margin = marked_exponent - density_log
    history_bound = (1 + log(strength)) ** 2
    log_q = log(half_walk**3 + half_walk * history_bound)
    log_threshold = (log_q + margin) / 2

    assert leading_exponent(strength - 4, stages) < density_log
    assert cutoff_log < order_log / 10
    assert margin > log_q
    assert order_log - density_log - cutoff_log > log_threshold

    # A seed near the scale of u can lose nearly ln(u) in the unseeded test.
    log_ratio = 3 * log(half_walk)
    unseeded_order_log = density_log + cutoff_log + log_ratio
    log_diagonal = unseeded_order_log - (
        2 * cutoff_log + (half_walk - 1) * log(cutoff - 1)
    )
    assert log_ratio < log_threshold
    assert abs(log_diagonal - (-margin + log_ratio + log1p(-1 / cutoff))) < 1e-8
    assert log_diagonal < 0

    print(f"r=4, ln(N)={order_log:g}, L={density_log:g}, K={strength}")
    print(f"ln(u)={cutoff_log:.6f}, marked margin={margin:.6f}")
    print(f"near-cutoff seed: ln(N/P(u))={log_diagonal:.6f}")


def check_clipping() -> None:
    strength, stages = 400, 2
    half_walk = strength // 4
    order, cap = 10**1000, 10**100
    order_log = log(order)
    assert cap**10 == order
    assert strength + 2 < cap < uncapped_cutoff(strength, stages)
    log_diagonal = order_log - 2 * log(cap) - (half_walk - 1) * log(cap - 1)
    assert log_diagonal < -order_log
    print(f"clipped r=4: ln(N/P(U))={log_diagonal:.6f}")


def check_fixed_stages() -> None:
    for stages in (2, 3, 4, 5):
        for strength in (100, 400, 1_000):
            half_walk = strength // 4
            a = half_walk + 1
            # ln(floor(P/2)) >= a ln(u) - 2 for every u >= K+2.
            # The final ln(u-1) correction costs less than one in A.
            geometric_sum = (a ** (stages - 1) - 1) / (a - 1)
            lower_exponent = (
                half_walk * (a ** (stages - 1) * log(strength + 2)
                             - 2 * geometric_sum) - 1
            )
            history_bound = (1 + log(strength)) ** 2
            log_q = log(half_walk**3 + half_walk * history_bound)
            assert lower_exponent > leading_exponent(strength, stages) + log_q
    print("fixed-stage lower margins checked for r=4 through r=7")


if __name__ == "__main__":
    check_example()
    check_clipping()
    check_fixed_stages()
