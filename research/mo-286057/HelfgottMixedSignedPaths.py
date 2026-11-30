"""Rational certificates for two images with cells of unequal sizes.

For every geometric interval find one admissible odd walk length; every asserted
probability bound is evaluated with exact fractions, using interval endpoints.
"""

from fractions import Fraction as F
from itertools import product
from math import comb, prod


DISTORTION = F(17, 16)
HALF = F(1, 2)
BAD_COLLISION_MASS = F(41, 50)


def lower_bound(left, right, width, pair_fractions, mean_reciprocals, length):
    """Lower bound for the giant probability throughout [left, right]."""
    first_steps = (length + 1) // 2
    second_steps = length // 2
    assert 4 * second_steps <= 100
    pool = left - width * first_steps
    joint_pool = left - 2 * width * first_steps
    if joint_pool <= 0:
        return F(0)

    # One fresh colored cell at each step of a surviving path. Its partner
    # draws exclude the current label and all cells previously seen in that color.
    marked_sum = (width - 1) * sum(
        (width - 1) * i - 2 * (i // 2) for i in range(length)
    )
    exponent = F(marked_sum, pool)
    subdivisions = 1
    while exponent > F(subdivisions, 8):
        subdivisions *= 2
    rank_factor = (1 - exponent / subdivisions) ** (-subdivisions)
    rewards = [
        min(1, HALF * (1 + min(1, F(q) * left / pool)), F(gamma) * left / pool)
        for q, gamma in zip(pair_fractions, mean_reciprocals)
    ]
    trace = DISTORTION * (
        F(left, joint_pool)
        + right * rank_factor * rewards[0] ** first_steps * rewards[1] ** second_steps
    )
    loss_count = second_steps + (width - 2) * sum(i // 2 for i in range(1, length))
    surviving = max(0, 1 - DISTORTION * loss_count / pool)
    return (surviving**2 / trace - BAD_COLLISION_MASS) / (1 - BAD_COLLISION_MASS)


def verify_interval(start, end, width, qs, gammas, threshold):
    left = start
    blocks = 0
    length = 11
    worst = F(1)
    while left <= end:
        right = min(end, 21 * left // 20)
        # Start at the preceding successful length. The choice of search order
        # has no effect on the independent rational certificate for a block.
        for candidate in sorted(range(3, 52, 2), key=lambda d: abs(d - length)):
            bound = lower_bound(left, right, width, qs, gammas, candidate)
            if bound > threshold:
                worst = min(worst, bound)
                length = candidate
                break
        else:
            raise AssertionError((left, right, width, qs, threshold))
        blocks += 1
        left = right + 1
    print(f"{start} through {end}, {blocks} intervals, probability > {float(threshold):.3f}")
    assert worst > threshold


def check_known_paths():
    """Enumerate the paths in first-exposed cells on mixed tiny instances."""
    cases = [
        (((0, 1), (2, 3, 4), (5, 6, 7, 8)), ((0, 2, 5), (1, 3, 6), (4, 7, 8))),
        (((0, 1, 2, 3, 4), (5, 6), (7, 8)), ((1, 4), (0, 3, 5), (2, 6, 7, 8))),
    ]
    checked = 0
    for partitions in cases:
        cells = [{x: cell for cell in side for x in cell} for side in partitions]
        for length, root in product(range(1, 6), range(9)):
            def paths(x, labels, used, probability, allowed=None):
                if len(used) == length:
                    yield x, used, probability
                    return
                color = len(used) % 2
                cell = cells[color][x]
                key = color, cell
                if key in used or (allowed is not None and key not in allowed):
                    return
                for y in cell:
                    if y not in labels:
                        yield from paths(
                            y, labels | {y}, used | {key}, probability / (len(cell) - 1), allowed
                        )

            for y, exposed, _ in paths(root, {root}, frozenset(), F(1)):
                vertices = {v for _, cell in exposed for v in cell}
                rank = sum(len(cell) for _, cell in exposed) - len(vertices) - length + 1
                one_path = prod(F(1, len(cell) - 1) for _, cell in exposed)
                known_mass = F(0)
                for z, used, mass in paths(root, {root}, frozenset(), F(1), exposed):
                    if z == y:
                        assert used == exposed and mass == one_path
                        known_mass += mass
                assert one_path <= known_mass <= (2**rank) * one_path
                checked += 1
    print(f"Checked {checked} mixed-cell simple paths")


def marked_limit(visits, needed, marked_fraction, size_factor):
    """Asymptotic probability bound when a >= size_factor * N**(1/needed)."""
    tail = sum(
        comb(visits, i) * marked_fraction**i * (1 - marked_fraction)**(visits - i)
        for i in range(needed)
    )
    surviving = max(0, 1 - DISTORTION * tail)
    # At the true uniform survival A0 the fresh trace contribution is <= c*A0
    # in the limit. The squared-mass ratio increases with A0.
    trace = DISTORTION * (1 - tail + F(1, size_factor**needed))
    return (surviving**2 / trace - BAD_COLLISION_MASS) / (1 - BAD_COLLISION_MASS)


if __name__ == "__main__":
    check_known_paths()
    verify_interval(10_000, 3 * 10**14, 5, (0, 0), (HALF, HALF), F(1, 25))
    verify_interval(70_000, 8_000_000, 5, (0, 1), (HALF, F(1)), F(1, 10))
    verify_interval(100_000, 200_000, 5, (HALF, HALF), (F(3, 4), F(3, 4)), F(1, 25))
    verify_interval(20_000, 3 * 10**23, 7, (0, 0), (F(1, 3), F(1, 3)), F(1, 50))
    verify_interval(20_000, 6 * 10**29, 9, (0, 0), (F(1, 4), F(1, 4)), F(1, 10))
    for visits, needed, density, lower in [
        (26, 2, F(1, 7), F("0.05231")),
        (26, 2, F(1, 6), F("0.30330")),
        (26, 2, F(1, 5), F("0.48826")),
        (26, 3, F(1, 4), F("0.51602")),
        (26, 5, F(1, 3), F("0.46280")),
        (26, 10, F(3, 5), F("0.62694")),
        (51, 3, F(1, 8), F("0.44553")),
    ]:
        assert marked_limit(visits, needed, density, 10) > lower
        print(f"{visits} visits, {needed} marked, density {density}: limit > {float(lower):.5f}")
