"""Rational certificate for the reciprocal-anchor bounds at lambda=5."""
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial, isqrt, prod

U = Q(17, 16)
P = Q(1, 20)
GRID = 10**15


@lru_cache(None)
def cap(h):
    """Upper bound on (17/16)^(1/floor(100/h)) - 1."""
    lo, hi = 0, GRID // 16
    copies = 100 // h
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if Q(GRID + mid, GRID)**copies >= U:
            hi = mid
        else:
            lo = mid
    return Q(hi, GRID)


def sqrt_upper(x):
    scaled = x * GRID**2
    return Q(isqrt(scaled.numerator // scaled.denominator) + 1, GRID)


def empty_bound(roots, width, k):
    degree = 2 * len(roots)
    values = [
        prod(Q((x - t) * (x - t - 1), t * (t + 1)) for t in roots)
        for x in range(degree + 1)
    ]
    bound = values[0]
    for j in range(1, degree + 1):
        values = [b - a for a, b in zip(values, values[1:])]
        term = values[0] * 5**j / factorial(j)
        a = cap(width * j)
        bound += term * (1 + k * a if term >= 0 else 1 - a**2)
    return bound


def load(delta, k):
    """Sum the 101 unconditional first-hit load bounds for one shore."""
    candidates = [delta]
    q = 1 - P
    for j in range(1, 51):
        theta = q**j
        variance = k * cap(2*j) + 2 * cap(j)**2
        candidates.append(theta * delta + min(theta, 1 - theta) *
                          sqrt_upper(delta * variance))
    return sum(min(candidates[:min(i, 50) + 1]) for i in range(101))


def certify(k, left_roots, right_roots, claimed):
    left = empty_bound(left_roots, 2, k)
    right = empty_bound(right_roots, 1, k)
    missed = (1 + k / 16) * (1 - P)**101
    outside = missed + P / 2 * (load(left, k) + load(right, k))
    success = 1 - 10 * outside
    assert success > claimed
    print(f"k={k}: left={float(left):.10f}, right={float(right):.10f}, "
          f"miss={float(missed):.10f}, outside={float(outside):.10f}, "
          f"success={float(success):.10f}")


if __name__ == "__main__":
    certify(Q(1), (4, 8, 13), (3, 7, 12), Q(929, 10000))
    certify(Q(1, 16), (3, 6, 11), (3, 6, 11), Q(5835, 10000))
