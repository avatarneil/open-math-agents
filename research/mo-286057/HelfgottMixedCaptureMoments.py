"""Exact checks for the width-100 mixed-moment direct-capture certificate."""

from fractions import Fraction as F
from math import comb, factorial, prod

ROOTS = (2, 3, 5, 6, 10, 11)
COEFFICIENTS = (19800, -16200, 6300, -1500, 232, -22, 1)
WIDTH = 100
POWER = 19
A_LINEAR, A_POLY = 240000, 94
D_LINEAR, D_POLY = 250000, 142
L, U = F(15, 16), F(17, 16)


def falling(x, order):
    return prod(x - offset for offset in range(order))


def occupancy_poly(x):
    return prod(x - root for root in ROOTS)


def geometric_cross_sum(a, d):
    return sum(a**k * d ** (POWER - 1 - k) for k in range(POWER))


def verify_polynomials():
    differences = tuple(
        sum((-1) ** (j - i) * comb(j, i) * occupancy_poly(i) for i in range(j + 1))
        for j in range(len(ROOTS) + 1)
    )
    assert differences == tuple(c * factorial(j) for j, c in enumerate(COEFFICIENTS))
    assert all(ROOTS[j + 1] == ROOTS[j] + 1 for j in range(0, len(ROOTS), 2))
    for x in range(1000):
        pol = occupancy_poly(x)
        assert 6300 * falling(x, 2) + 232 * falling(x, 4) <= A_LINEAR * x + A_POLY * pol
        assert 1500 * falling(x, 3) + 22 * falling(x, 5) <= D_LINEAR * x + D_POLY * pol
    # At x >= 1000, every factor x - root is at least x/2.
    assert 1000 >= 2 * max(ROOTS)
    assert A_POLY * 1000**2 >= 64 * (6300 + 232)
    assert D_POLY * 1000 >= 64 * (1500 + 22)
    assert 6 + 5 * (POWER - 1) <= WIDTH
    assert 5 * (POWER + 1) <= WIDTH


def verify_probability(load, claimed_probability):
    constant = COEFFICIENTS[0]
    cap = F(constant, 10)
    h = 16200 * load - F(9, 10) * constant
    assert h > 0
    a = 6300 * load**2 + 232 * load**4
    d = h + 1500 * load**3 + 22 * load**5
    gap = L * d**POWER + (1 - L) * h**POWER - U * (
        a**POWER + load**6 * geometric_cross_sum(a, d)
    )
    a_cap = A_LINEAR * load + A_POLY * cap
    d_cap = h + D_LINEAR * load + D_POLY * cap
    maximum = cap * geometric_cross_sum(a_cap, d_cap)
    assert gap > claimed_probability * maximum > 0
    print(f"Load {load}, exact limiting probability bound > {claimed_probability}")


if __name__ == "__main__":
    verify_polynomials()
    verify_probability(F(651, 200), F(1, 10**23))
    verify_probability(F(163, 50), F(1, 10**22))
