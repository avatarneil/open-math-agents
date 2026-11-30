"""Exact arithmetic for the localized iid parity restriction."""
from fractions import Fraction
from math import comb, prod


def check(n=206, prescribed=41, strength=50, epsilon=Fraction(1, 16)):
    m = n // 2
    residual = m - prescribed
    atom_cap = (1 + epsilon) / (1 - epsilon) / prod(
        2 * (m - i) - 1 for i in range(prescribed, strength)
    )
    uniform_color_mean = Fraction(4**residual, comb(2 * residual, residual))
    diagonal_cap = 2**residual * atom_cap
    weighted_fraction = Fraction(1, 2) - diagonal_cap / uniform_color_mean

    assert n == 206 and prescribed == 41
    assert diagonal_cap < Fraction(3, 2)
    assert weighted_fraction > Fraction(39, 100)
    print(f'Residual widths: {residual}')
    print(f'Weighted diagonal cap: {float(diagonal_cap):.9f}')
    print(f'Uniform mean of the residual two-color kernel: {float(uniform_color_mean):.9f}')
    print(f'Lower bound for weighted distinct pairs with matching parity: {float(weighted_fraction):.9f}')


if __name__ == '__main__':
    check()
