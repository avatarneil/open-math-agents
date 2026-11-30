"""Exact checks for the sharper strict-90% two-support bound."""

from fractions import Fraction
from math import comb, prod

from HelfgottGiantDesign import cutoff_density
from MatchingAssociationBounds import hook_dim, partitions, verify, zonal_spherical


def h(n):
    return Fraction(comb(2 * n, n), 4**n)


def trace_formula(m, r):
    giant = m - r
    density = 2 * giant * h(giant)
    return density**2 / (2 * h(m)) * sum(
        h(r - u) * h(u)**2 / (giant + u) for u in range(r + 1)
    )


def two_row_dimension(n, k):
    return comb(n, k) - comb(n, k - 1)


def check_trace():
    for m in range(2, 10):
        profiles, spherical = zonal_spherical(m)
        class_size = verify(m, profiles, spherical)
        total = prod(range(1, 2 * m, 2))
        for r in range((m - 1) // 2 + 1):
            density = {p: cutoff_density(m, r, m - p[0]) for p in profiles}
            trace = sum(class_size[p] * density[p]**2 for p in profiles) / total
            assert trace == trace_formula(m, r)

    for m in range(2, 501):
        side = (m + 9) // 10
        assert 10 * (m - side + 1) > 9 * m
        assert 10 * max(side, m - side) <= 9 * m
        harmonic = sum(Fraction(1, k) for k in range(1, side + 1))
        assert trace_formula(m, side - 1) <= 26 * harmonic + 52


def check_dimensions():
    count = 0
    for m in range(5, 36):
        n = 2 * m
        first_surviving_tail = 2 * ((m + 9) // 10)
        for profile in partitions(m):
            tail = n - 2 * profile[0]
            if first_surviving_tail <= tail <= n // 5:
                diagram = tuple(2 * part for part in profile)
                assert hook_dim(diagram) >= two_row_dimension(n, tail)
                assert two_row_dimension(n, tail) >= two_row_dimension(
                    n, first_surviving_tail
                )
                count += 1
    return count


if __name__ == "__main__":
    check_trace()
    count = check_dimensions()
    print(f"Exact trace identity for 24 kernels, strict-cut and trace bounds "
          f"through m=500, and {count} near-edge dimension checks passed.")
