#!/usr/bin/env python3
"""Exact checks for the simultaneous-path product witness."""
from fractions import Fraction
from math import comb, factorial, prod

from MatchingAssociationBounds import verify, zonal_spherical


def matching_count(width):
    return prod(range(1, 2 * width, 2))


def hamilton_eigenvalue(shape):
    return prod(
        2 * column - row
        for row, length in enumerate(shape)
        for column in range(length)
        if row or column
    )


def check_small(width, budget, pin_coefficient, diagonal_coefficient, column_coefficient):
    shapes, spherical = zonal_spherical(width)
    counts = verify(width, shapes, spherical)
    space_size = matching_count(width)
    pin_probability = Fraction(matching_count(width - budget), space_size)
    pin_mean = comb(width, budget) * pin_probability
    hamilton_degree = hamilton_eigenvalue((width,))

    for shape in shapes:
        if shape == (width,):
            continue
        pin_eigenvalue = sum(
            counts[profile] * comb(profile.count(1), budget) * spherical[shape][profile]
            for profile in shapes
        ) / (space_size * pin_mean)
        hamilton_ratio = Fraction(abs(hamilton_eigenvalue(shape)), hamilton_degree)
        column = column_coefficient if shape == (1,) * width else 0
        assert hamilton_ratio <= pin_coefficient * pin_eigenvalue + diagonal_coefficient + column

    ratio = Fraction(17, 15)
    variance = (ratio - 1) * (1 - 1 / ratio)
    assert budget >= width // 2
    color_mean = Fraction(4**width, comb(2 * width, width))
    column_bound = (1 + variance) * color_mean * space_size / factorial(width + 1)
    diagonal_bound = ratio * matching_count(width - budget) - 1
    cost = (
        pin_coefficient * variance
        + diagonal_coefficient * diagonal_bound
        + column_coefficient * column_bound
    )
    assert cost < 1
    lower = Fraction(hamilton_degree, space_size) * (1 - cost)
    print(f"N={2 * (width + 1)}, B={budget + 1}, charge={cost}, conditional bound={lower}")


def check_206():
    width, original_budget = 102, 50
    invisible = (51,) + (1,) * 51
    assert width - invisible[0] > original_budget
    cap = 2 * (width + 1) - 2 * original_budget - 1
    assert cap == 105
    min_diagonal = Fraction(abs(hamilton_eigenvalue(invisible)), hamilton_eigenvalue((width,)))
    charge = min_diagonal * (matching_count(width - original_budget + 1) - 1)
    assert charge > 10**39
    print(f"N=206, top cap={cap}, minimum diagonal charge at this mode ≈ {float(charge):.3g}")


if __name__ == "__main__":
    check_small(5, 2, Fraction(75, 368), Fraction(1, 32), Fraction(1, 32))
    check_small(6, 3, Fraction(5, 32), Fraction(1, 80), Fraction(3, 160))
    check_small(7, 3, Fraction(245, 1472), Fraction(1, 192), Fraction(1, 96))
    check_206()
