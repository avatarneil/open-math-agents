"""Exact rational bounds for the finite donor entrance audit."""

from fractions import Fraction
from functools import cache
from math import factorial, isqrt, prod

F = Fraction
GRID = 10**15
U = F(17, 16)
MARK = F(1, 20)


@cache
def cap(width):
    copies = 100 // width
    assert copies >= 1
    lo, hi = 0, GRID // 16
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if (1 + F(mid, GRID)) ** copies >= U:
            hi = mid
        else:
            lo = mid
    return F(hi, GRID)


def sqrt_upper(value):
    scaled = value * GRID**2
    return F(isqrt(scaled.numerator // scaled.denominator) + 1, GRID)


def polynomial(x, roots):
    return prod(F((x - t) * (x - t - 1), t * (t + 1)) for t in roots)


def polynomial_mean(mean, roots, k):
    values = [polynomial(x, roots) for x in range(2 * len(roots) + 1)]
    bound = values[0]
    for j in range(1, len(values)):
        values = [right - left for left, right in zip(values, values[1:])]
        term = values[0] * F(mean**j, factorial(j))
        bound += term * (1 + k * cap(j) if term >= 0 else 1 - cap(j)**2)
    return bound


def load(delta, k):
    q = 1 - MARK
    bounds = [delta]
    for j in range(1, 51):
        theta = q**j
        variance = k * cap(2 * j) + 2 * cap(j)**2
        bounds.append(theta * delta + min(theta, 1 - theta) * sqrt_upper(delta * variance))
    return sum(min(bounds[:min(i, 50) + 1]) for i in range(101))


def certify(mean, k, d, link, roots, fractional, claimed):
    epsilon = polynomial_mean(mean, roots, k)
    beta = mean * (1 + k * cap(1) - (1 - cap(1 + d)**2)**2 / (1 + k * cap(1 + 2*d)))
    eta = 1 - (1 - cap(link)**2)**2 / (1 + k * cap(2*link))
    # P(t_min)=0 gives c >= 1/t_min. For n >= t_min, c*n >= 1.
    c = max((1 - polynomial(x, roots)) / x for x in range(1, min(roots) + 1))
    if not fractional:
        c = F(1)
    delta = epsilon + c * beta
    outside = (1 + k / 16) * (1 - MARK)**101 + MARK * load(delta, k)
    floor = 1 - eta - 10 * outside
    if claimed is not None:
        assert floor > claimed
    print(f"lambda={mean}, k={k}, d={d}, link={link}, c={c}, roots={roots}")
    for name, value in (("epsilon", epsilon), ("beta", beta), ("eta", eta),
                        ("delta", delta), ("outside", outside), ("floor", floor)):
        print(f"  {name:8s} {float(value): .10f}")


if __name__ == "__main__":
    for mean, k, d, roots, claimed in [
        (5, F(1), 1, (3, 7, 12), F(157, 10000)),
        (6, F(1), 1, (4, 8, 14), F(697, 10000)),
        (7, F(1), 1, (5, 10, 18), F(933, 10000)),
        (5, F(1, 16), 1, (3, 6, 11), F(581, 1000)),
        (5, F(1, 16), 3, (3, 6, 11), F(5705, 10000)),
        (5, F(1), 3, (3, 7, 12), None),
        (7, F(1), 3, (5, 10, 18), None),
    ]:
        certify(mean, k, d, d, roots, False, claimed)

    certify(5, F(1), 2, 3, (3, 7, 12), True, F(102, 10000))
    certify(5, F(1), 3, 3, (3, 7, 12), True, None)
    certify(7, F(1), 3, 3, (5, 10, 21), True, F(839, 10000))
    certify(5, F(1, 16), 49, 49, (3, 7, 12), True, F(3269, 10000))
