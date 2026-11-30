"""Exact arithmetic checks for the thin-entrance audit."""

from fractions import Fraction
from itertools import product


def cap_excess_upper(width):
    """Round the cap excess upward to a multiple of 10^-15."""
    denominator = 10**15
    copies = 100 // width
    lower, upper = 0, denominator // 16
    while lower < upper:
        middle = (lower + upper) // 2
        if 16 * (denominator + middle)**copies >= 17 * denominator**copies:
            upper = middle
        else:
            lower = middle + 1
    return Fraction(upper, denominator)


def verify_floor(kappa, failure_bound):
    a = {width: cap_excess_upper(width) for width in (3, 6, 51, 99)}
    lower3 = 1 - a[3]**2
    bad = 1 + kappa * a[3] - (1 - a[51]**2)**2 / (1 + kappa * a[99])
    variance = 1 + kappa * a[6] - lower3**2

    gap = lower3 * failure_bound - bad
    assert gap > 0
    assert gap**2 > variance * failure_bound * (1 - failure_bound)
    # The squared gap divided by p(1-p) increases for p > bad / lower3.
    return 1 - 10 * failure_bound


def verify_entrance_overlaps():
    # Cost exponents in N, d, s before substituting N = nd and s = eta*n.
    expected = {
        (1, 0, 0): (0, -1, 0),
        (0, 1, 0): (-1, 0, 0),
        (0, 0, 1): (0, 0, -1),
        (1, 1, 0): (0, -1, 0),
        (1, 0, 1): (0, -1, -1),
        (0, 1, 1): (0, -1, -1),
        (1, 1, 1): (1, -2, -1),
    }
    for (left, middle, right), exponents in expected.items():
        pair_touched = bool(left or middle)
        old_turn_touched = bool(middle or right)
        assert exponents == (
            left + middle + right - pair_touched - old_turn_touched,
            -left - (middle and right),
            -right,
        )


def verify_bridge_overlaps(length):
    # State records the previous edge, number of pins, runs, touched endpoints,
    # touched old turns and double-pinned old and seed turns, and seed singles.
    states = {(0, 0, 0, 0, 0, 0, 0, 0)}
    for edge in range(length):
        next_states = set()
        for state, pin in product(states, (0, 1)):
            prev, pins, runs, ends, old, old_double, seed_double, seed_single = state
            next_states.add((
                pin,
                pins + pin,
                runs + (pin and not prev),
                ends + (pin if edge in (0, length - 1) else 0),
                old + (edge % 2 == 1 and bool(pin or prev)),
                old_double + (edge % 2 == 1 and pin and prev),
                seed_double + (edge > 0 and edge % 2 == 0 and pin and prev),
                seed_single + (edge > 0 and edge % 2 == 0 and pin != prev),
            ))
        states = next_states

    for _, pins, runs, ends, old, old_double, seed_double, seed_single in states:
        assert pins == old + old_double
        assert old + seed_single + seed_double + ends - pins == runs
        assert seed_single <= 2 * runs - ends
        if 0 < pins < length:
            assert ends <= runs
            assert runs > ends or ends + seed_double > 0
        elif pins == length:
            assert (ends, runs, seed_double, seed_single) == (2, 1, length // 2 - 1, 0)


if __name__ == "__main__":
    verify_entrance_overlaps()
    verify_bridge_overlaps(48)
    for name, kappa, failure_bound in (
        ("Upper-only", Fraction(1), Fraction("0.085219504")),
        ("Two-sided", Fraction(1, 16), Fraction("0.013580993")),
    ):
        floor = verify_floor(kappa, failure_bound)
        print(f"{name}: certified limiting success floor {float(floor):.8%}")
