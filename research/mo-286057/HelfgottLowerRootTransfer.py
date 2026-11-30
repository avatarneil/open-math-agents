"""Verify the window count and the finite lower-only bounds."""

from fractions import Fraction
from itertools import combinations


def check_windows():
    splits = range(0, 100, 3)
    assert len(splits) == 34

    for split in splits:
        red_steps = (split + 1) // 2 + (100 - split) // 2
        assert red_steps == 50

    for red_distance in range(1, 104):
        for blue_distance in range(1, 105 - red_distance):
            misses = sum(
                split < red_distance and 100 - split < blue_distance
                for split in splits
            )
            assert misses <= 1

    # Check geometry directly on cycles near the threshold, using every
    # two-mark pattern. Extra marks with the same nearest pair cannot help
    # a window miss.
    for order in (104, 106, 108):
        for first, second in combinations(range(order), 2):
            red_run = first
            blue_run = order - 1 - second
            surviving_order = 1 + red_run + blue_run
            if surviving_order >= 104:
                continue
            misses = sum(
                split <= red_run and 100 - split <= blue_run
                for split in splits
            )
            assert misses <= 1


def check_constants():
    order = 10**8
    lower = Fraction(15, 16)
    rho = Fraction(1, 4265)
    matching_factor = 1 - Fraction(50, order - 99)
    uniform_hit = 100 * (rho + Fraction(3, order))
    weak_hit = 1 - lower**2 * (1 - uniform_hit)
    sparse = matching_factor * lower**2 / 6 - Fraction(34, 33) * weak_hit
    p = 3 * rho
    two_triples = 1 - (1 - p)**50 - 50 * p * (1 - p)**49
    dense = lower * (
        two_triples - Fraction(2450, order - 98) - Fraction(6325, order)
    )

    assert sparse > Fraction("0.00048644")
    assert dense > Fraction("0.00047331")
    assert min(sparse, dense) > Fraction("0.00047")
    print(f"Sparse: {float(sparse):.12f}. Dense: {float(dense):.12f}.")


if __name__ == "__main__":
    check_windows()
    check_constants()
