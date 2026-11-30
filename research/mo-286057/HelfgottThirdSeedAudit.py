"""Exact arithmetic checks for the third-image audit."""

from fractions import Fraction as Q
from math import comb, factorial, prod

LOWER, UPPER = Q(15, 16), Q(17, 16)


def quadratic_ratio(load):
    a = load // Q(9, 10)
    return (2 * a * load - Q(9, 10) * a * (a + 1)) / load**2


def quartic(x):
    return prod(x - root for root in (3, 4, 7, 8))


def quartic_gap(load):
    h = 420 * load - Q(9, 10) * 672
    full = h + 16 * load**3
    upper = 114 * load**2 + load**4
    assert h > 0
    return LOWER + (1 - LOWER) * (h / full)**25 - UPPER * (upper / full)**25


def check_probability(load, bound):
    gap = quartic_gap(load)
    assert gap > 0
    assert gap**33 > bound**8 * UPPER**25
    print(f"load {load}: probability > {bound} (certified)")


def main():
    coefficients = [
        sum((-1)**(k - i) * comb(k, i) * quartic(i) for i in range(k + 1))
        // factorial(k)
        for k in range(5)
    ]
    assert coefficients == [672, -420, 114, -16, 1]

    assert quadratic_ratio(Q("9.0509943235"))**50 < UPPER
    assert quadratic_ratio(Q("9.0509943236"))**50 > UPPER
    for load, bound in [(10, "0.4148"), (12, "0.7476"), (15, "0.8842")]:
        assert 1 - UPPER / quadratic_ratio(Q(load))**50 > Q(bound)

    load, delta = Q(7, 3), Q(1, 320)
    exp_lower = sum((-load)**k / factorial(k) for k in range(16))
    assert 2 * delta < load * exp_lower
    assert exp_lower + delta > Q(1, 10)
    assert (1 + 2 * delta / load**2)**50 < UPPER

    check_probability(Q(29, 8), Q(5, 10**9))
    check_probability(Q(15, 4), Q(3, 10**6))
    check_probability(Q(4), Q(4, 10**5))


if __name__ == "__main__":
    main()
