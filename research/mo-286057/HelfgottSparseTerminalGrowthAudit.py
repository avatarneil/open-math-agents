"""Rational certificates for the sparse terminal walk and capture audit."""

from fractions import Fraction

CAP = Fraction(17, 16)
ROOT_UPPER = 1 + Fraction(121323, 10**8)


def disconnected_upper(turns: int, load: int) -> Fraction:
    assert 1 <= turns <= 25 and load > 1
    return 1 - Fraction(load - 1, load) ** (2 * turns) / CAP


def variance_upper(load: int) -> Fraction:
    assert ROOT_UPPER**50 > CAP
    return ROOT_UPPER - 1 + Fraction(1, load)


def certify_original() -> None:
    missed = Fraction(734, 10_000)
    delta = disconnected_upper(25, 10_000)
    v = variance_upper(10_000)
    assert missed > delta
    assert (missed - delta) ** 2 > v * missed


def certify_run_counts() -> None:
    """Check the local parity counts for every possible shared run."""
    for turns in range(1, 26):
        edges = 2 * turns
        for first in range(edges):
            for stop in range(first + 1, edges + 1):
                touched_turns = range(max(1, first), min(edges, stop + 1))
                touched_seeds = sum(position % 2 == 0 for position in touched_turns)
                pinned_old = sum(position % 2 == 1 for position in range(first + 1, stop))
                endpoints = int(first == 0) + int(stop == edges)
                assert len(touched_turns) == stop - first + 1 - endpoints
                if endpoints == 0:
                    assert touched_seeds - pinned_old <= 1
                else:
                    assert touched_seeds - pinned_old == 1 - endpoints


def certify_capture(turns: int, load: int, floor: Fraction) -> None:
    """Exclude a limiting failure probability at least 1 - floor."""
    p = 1 - floor
    v = variance_upper(load)
    delta = disconnected_upper(turns, load)
    quadratic = Fraction(9, 50)
    linear = Fraction(12, 25)
    # The lower bound is increasing in sqrt(p) from this test point on.
    assert (2 * quadratic) ** 2 * p > linear**2 * v
    gap = quadratic * (p - v) - delta
    assert gap > 0 and gap**2 > linear**2 * v * p


if __name__ == "__main__":
    certify_original()
    certify_run_counts()
    print("Original proof: strict floor above 26.6% at load 10,000.")
    cases = [
        (25, 500, Fraction(2, 100)),
        (25, 866, Fraction(266, 1000)),
        (25, 1000, Fraction(31, 100)),
        (9, 500, Fraction(36, 100)),
        (1, 44, Fraction(0)),
        (1, 82, Fraction(266, 1000)),
        (1, 100, Fraction(32, 100)),
    ]
    for turns, load, floor in cases:
        certify_capture(turns, load, floor)
        print(f"{turns:2} turns, load {load:4}: strict floor above {float(floor):.1%}.")
