"""Rational checks for the width-congruence audit."""

from fractions import Fraction as F
from itertools import product
from math import comb, factorial


def ratios(m, t):
    values = [F(1)]
    for i in range(t):
        values.append(values[-1] * F(2 * (m - i), 2 * (m - i) - 1))
    return values


def gap(m, epsilon, residue):
    """Event lower bound, decreasing in error and increasing in m at fixed residue."""
    r = residue
    R = ratios(m, 50)
    lo, hi = 1 - epsilon, 1 + epsilon
    mass = hi * sum(R[1:]) / 2
    if r == 0:
        lam = sum(F(1, 2 * j) for j in range(1, 9))
        bonferroni = sum(
            (-1)**(k + 1) * lam**k / factorial(k)
            * (lo if k % 2 else hi * R[8 * k])
            for k in range(1, 7)
        )
        return bonferroni - mass / 51
    if r == 1:
        low_branch = hi * (R[1] / 2 + R[3] / 48) - lo / 8
    else:
        low_branch = hi * R[r] * F(comb(2 * r, r), 4**r)
    return 1 - (mass + 51 * low_branch) / (51 + r)


def small_order_gap(m, epsilon):
    """Second certificate for m < 102, with 1 <= r <= 25."""
    r = m % 51
    assert 52 <= m < 102 and 1 <= r <= 25
    R = ratios(m, 50)
    mass = sum(R[1:]) / 2
    positive = m * sum(R[1:r + 1]) / 2 + r * mass
    cross = sum(
        R[i + j] / 4 + (i * R[i] / 2 if i == j else 0)
        for i in range(1, r + 1) for j in range(1, 51 - r)
    )
    return 1 - ((1 + epsilon) * positive - (1 - epsilon) * cross) / (r * m)


def small_strength_checks():
    for t, tail, lower in ((2, 3, [-2, -1, -1]), (3, 5, [-2, -15, -2, -1])):
        q = t + 1
        # For x >= tail each row is nonnegative. Reducing y,z mod q
        # only decreases the polynomials, and preserves the residue.
        for x, y, z in product(range(tail), range(q), range(q if t == 3 else 1)):
            polynomials = (
                [2*y+x*(x-3), F(y, 2)+x-1, y+x*(x-1)-1] if t == 2 else
                [z-x+x*y+comb(x, 3),
                 15*z+(x-1)*(x-3)*(x-5),
                 z+2*y+x*(x-1)-2,
                 z+x*y+comb(x, 3)-1]
            )
            assert polynomials[(x+2*y+3*z) % q] >= 0
            assert all(value >= bound for value, bound in zip(polynomials, lower))
    R = ratios(4, 2)
    assert 3 * R[2] / (4 * R[1]) < 1
    assert R[2] / 8 + R[1] / 2 < 1 and R[2] / 2 < 1
    R = ratios(5, 3)
    assert F(5, 8) * R[3] < R[1]
    assert F(21, 8) * R[3] + F(15, 2) * R[1] - F(3, 2) < 15
    assert R[3] / 6 + 3 * R[2] / 4 < 2 and 5 * R[3] / 16 < 1


def verify():
    small_strength_checks()
    for epsilon, floors in [
        (F(0), (2451, 1285, 1649)),
        (F(1, 256), (2319, 1241, 1617)),
        (F(1, 16), (335, 587, 1127)),
    ]:
        at_large_order = [gap(2600, epsilon, r) for r in range(51)]
        group_minima = [*at_large_order[:2], min(at_large_order[2:])]
        assert all(value > F(floor, 10000) for value, floor in zip(group_minima, floors))
        print(epsilon, [float(value) for value in group_minima])
    # One first admissible m per residue suffices by monotonicity. Only
    # those at 52, 53 and 54 require the small-order certificate.
    for m in range(52, 103):
        residue = m % 51
        if m <= 54:
            assert small_order_gap(m, F(1, 256)) > 0
            m += 51
        assert gap(m, F(1, 256), residue) > 0
    print("All m >= 52 exclude cap 51 at relative error 1/256.")


if __name__ == "__main__":
    verify()
