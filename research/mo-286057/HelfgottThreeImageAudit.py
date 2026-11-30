"""Exact endpoints for pooling all capped path lengths in the large-range proof."""

from fractions import Fraction
from math import comb

from HelfgottPathPeriods import codebook_sizes


def pooled_bound(n, max_length, size):
    pool = n - 6 * max_length
    assert pool > 0
    slot_sum = comb(4 * max_length, 2)

    # Charge ordered pairs to a longer word. For each such word, fix the common
    # prefix and suffix lengths and the other word's length. Each compatible
    # proper period determines the other word when both cores are nonempty.
    proper_periods = 2 * (max_length + 1)**4

    # If a core is empty, the two boundaries determine the shorter word.
    # The nonempty reduced residue needs at least one collision to close.
    empty_cores = 2 * (max_length + 1)**2

    one_collision = Fraction(n, pool) * (
        1 + Fraction(proper_periods + empty_cores * slot_sum, size)
    )
    two_collisions = Fraction(n * slot_sum**2, 2 * pool**2)
    return Fraction(n, size) + Fraction(17, 16)**2 * (
        one_collision + two_collisions
    )


if __name__ == "__main__":
    max_length = 101
    sizes = codebook_sizes(max_length + 1, (None, 25, 25))
    assert sizes[-1] == 0
    size = sum(sizes)
    assert size == 669955523203566169623898
    # As in the fixed-length certificate, convexity makes the endpoint tests
    # sufficient. This interval overlaps the audited fixed-length range.
    for n in (6 * 10**22, 583 * 10**21):
        bound = pooled_bound(n, max_length, size)
        assert bound < 2
        print(f"N={n}, upper bound={float(bound):.12f}")
