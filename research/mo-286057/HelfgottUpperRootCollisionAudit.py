"""Exact cutoff checks for the upper-only fixed-root transfer."""

from fractions import Fraction

CAP = Fraction(17, 16)
RHO = Fraction(1, 1500)
GOAL = Fraction(37, 1000)
DENSE_LIMIT = 1 - CAP * (1 - 3 * RHO) ** 50
SPARSE_LIMIT = Fraction(11, 96) - 103 * CAP ** 2 * RHO


def weighted_hazard(j: int) -> int:
    """Bound the collision weight times the number of eligible mates."""
    opposite_cells = j // 2 + 1
    pair_stubs = 2 * opposite_cells - j
    low_triple = 32 * (pair_stubs + min(4, opposite_cells))
    high_triple = 3 * opposite_cells - j
    return max(low_triple, high_triple)


def dense(n: int) -> Fraction:
    collision = sum(
        Fraction(weighted_hazard(j), n - j) for j in range(1, 100)
    )
    return DENSE_LIMIT - CAP * (
        Fraction(2450, n - 98) + Fraction(6325, n) + collision
    )


def sparse(n: int) -> Fraction:
    return SPARSE_LIMIT - Fraction(11, 96) * Fraction(50, n - 99) - (
        103 * CAP ** 2 * Fraction(3, n)
    )


def main() -> None:
    hazard_total = sum(map(weighted_hazard, range(1, 100)))
    assert sum(3 * (j // 2 + 1) - j for j in range(1, 100)) == 2697
    assert hazard_total == 17120
    assert min(dense(10**8), sparse(10**8)) > GOAL
    target_order = 10**8
    unweighted_dense = DENSE_LIMIT - CAP * (
        Fraction(2450, target_order - 98) + Fraction(6325, target_order)
        + Fraction(32 * 2697, target_order - 99)
    )
    assert unweighted_dense > GOAL
    original_order = 2**115
    original_dense = DENSE_LIMIT - CAP * (
        Fraction(2450, original_order - 98)
        + Fraction(6325, original_order)
        + Fraction(25_000 * 2**91, original_order - 91)
    )
    assert min(original_dense, sparse(original_order)) > GOAL
    assert DENSE_LIMIT > SPARSE_LIMIT > Fraction(370651, 10**7)

    # Both bounds increase with n, so binary search gives the first integer
    # certified by these formulas.
    lower, upper = 104, 10**8
    assert min(dense(lower), sparse(lower)) <= GOAL
    while upper - lower > 1:
        mid = (lower + upper) // 2
        if min(dense(mid), sparse(mid)) > GOAL:
            upper = mid
        else:
            lower = mid
    assert dense(lower) <= GOAL < min(dense(upper), sparse(upper))
    assert upper == 16_122_717
    print(f"Weighted hazard numerator sum: {hazard_total}")
    print(f"First certified order: {upper:,}")
    for n in (upper, 17_000_000, 10**8):
        print(f"N={n:,} dense={float(dense(n)):.12f} sparse={float(sparse(n)):.12f}")


if __name__ == "__main__":
    main()
