"""Rational probability floors for the first-hit load audit."""
from fractions import Fraction as Q
from functools import cache
from math import isqrt

EPS = Q(1, 16)
GRID = 10**10


@cache
def root_upper(value, degree):
    """Upper bound on value**(1/degree) for 1 <= value <= 2."""
    assert 1 <= value <= 2
    lo, hi = GRID - 1, 2 * GRID
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if Q(mid, GRID)**degree >= value:
            hi = mid
        else:
            lo = mid
    return Q(hi, GRID)


def excess(width):
    return root_upper(1 + EPS, 100 // width) - 1


def sqrt_upper(value):
    scaled = value * GRID**2
    return Q(isqrt(scaled.numerator // scaled.denominator) + 1, GRID)


def bridge(p, both, multiple, upper_only):
    mean = multiple**(51 if both else 26) * p**(49 if both else 24)
    lower = 1 - excess(50)**2
    upper = 1 + (1 if upper_only else EPS) * excess(100)
    return 1 - lower**2 / (upper + lower / mean)


def cost(w):
    assert w >= 2
    return w*w / (2*(w-1))


def floor(p, both, multiple, m, penalty, upper_only=False):
    step = 1 if both else 2
    assert 2*m*step <= 100
    visits = 101 if both else 51
    eta = EPS**2 if not upper_only else EPS
    second = 1 if upper_only else EPS
    shore_weight = p/2 if both else p
    q = 1-p
    baseline, deviation = shore_weight, Q(0)
    for j in range(1, m+1):
        repetitions = visits-m if j == m else 1
        theta = q**j
        scale = min(theta, 1-theta)
        variance_ratio = second*excess(2*j*step) + 2*excess(j*step)**2
        baseline += shore_weight*repetitions*theta
        deviation += shore_weight*repetitions*scale*sqrt_upper(variance_ratio)
    traffic = second*excess(2) + 2*excess(1)**2 if both else 0
    per_shore = cost(10*(baseline + penalty))*bridge(p, both, multiple, upper_only)
    per_shore += 10*deviation**2/(4*penalty)
    return 1 - 10*(1+eta)*q**visits - (2 if both else 1)*per_shore - traffic


if __name__ == "__main__":
    rows = [
        (True, "0.02323", 50, 50, "0.238", False, "0.00072"),
        (True, "0.02335", 50, 50, "0.239", False, "0.01218"),
        (False, "0.04545", 25, 25, "0.467", False, "0.00243"),
        (False, "0.04565", 25, 25, "0.467", False, "0.01237"),
        (True, "0.036", 65, 50, "0.253", True, "0.01983"),
        (False, "0.070", 30, 25, "0.497", True, "0.06086"),
    ]
    for both, p, c, m, t, upper_only, target in rows:
        result = floor(Q(p), both, c, m, Q(t), upper_only)
        assert result > Q(target)
        print(f"{'two shores' if both else 'one shore'}, p={p}, C={c}, m={m}, "
              f"upper_only={upper_only}: {float(result):.9%} > {float(Q(target)):.5%}")
