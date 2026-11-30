"""Rational certificates for direct capture of a partition by a weak random seed."""
from fractions import Fraction as F
from math import comb, factorial, prod


LOWER, UPPER = F(15, 16), F(17, 16)
ROOTS = (1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14)
LOAD = F(4983, 2000)
STENCIL = [F(0), F(0)] + [
    F(value, 10**14) for value in (
        376446993986, -498449331096, 389706577020, -257680401115,
        121029975432, -53284612253, 17899005989, -5902765357,
        1544122420, -406869193, 87191552,
    )
]


def falling(x, j):
    return prod(x - i for i in range(j))


def mass_shift(x):
    return sum((-1)**(j-x) * comb(j, x) * STENCIL[j]
               for j in range(x, len(STENCIL)))


def histogram_certificate():
    exp_lower = sum((-LOAD)**j / factorial(j) for j in range(36))
    degree = len(STENCIL) - 1
    for x in range(degree + 1):
        mass_lower = exp_lower * LOAD**x / factorial(x) + mass_shift(x)
        assert mass_lower > (F(10001, 100000) if x == 0 else 0)
    for j in range(101):
        change = sum(falling(x, j) * mass_shift(x) for x in range(degree + 1))
        assert change == (factorial(j)*STENCIL[j] if j <= degree else 0)
        if j:
            ratio = 1 + change/LOAD**j
            assert ratio > 0 and LOWER**j < ratio**100 < UPPER**j


def root_interval(value, order):
    lo, hi = F(0), F(2)
    for _ in range(54):
        mid = (lo + hi) / 2
        if mid**order <= value:
            lo = mid
        else:
            hi = mid
    return lo, hi


def missed_upper(load, gap=F(0), reserve_moment=False):
    def majorant(x):
        return F(prod(t-x for t in ROOTS), prod(ROOTS))
    bound = F(0)
    for j in range(len(ROOTS) + 1):
        c = sum((-1)**(j-k)*comb(j, k)*majorant(k) for k in range(j+1)) / factorial(j)
        if j < 2:
            factor = 1
        elif c > 0:
            factor = root_interval(UPPER, 100//j)[1]
        else:
            factor = root_interval(LOWER-gap, 100//j-int(reserve_moment))[0]
        bound += c * load**j * factor
    return bound


def upper_only_certificate():
    lo, hi = F(90509943235, 10**10), F(90509943236, 10**10)
    for load, above in [(lo, False), (hi, True)]:
        r2 = (20*load-99) / load**2
        assert (r2**50 > UPPER) == above
        # This histogram has 10% empties, with other occupancies 10 or 11.
        eleven = load - 9
        ten = F(9, 10) - eleven
        ratios = [(ten*falling(10, j) + eleven*falling(11, j))/load**j
                  for j in range(1, 101)]
        assert ratios[:2] == [1, r2]
        assert all(b <= a for a, b in zip(ratios[1:], ratios[2:]))


if __name__ == "__main__":
    histogram_certificate()
    upper_only_certificate()
    for load, gap, reserve, bound in [
        (F(1247,500), F(0), False, F(999959,10**7)),
        (F(5,2), F(1,500), False, F(99935,10**6)),
        (F(251,100), F(1,500), True, F(99750,10**6)),
    ]:
        assert missed_upper(load, gap, reserve) < bound
    print("Proved width-100 ratios, upper-only cutoff bracket, and three polynomial bounds.")
