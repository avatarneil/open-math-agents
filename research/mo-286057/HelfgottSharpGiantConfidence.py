"""Exact numerical checks for the worst-case giant-component failure exponent."""

from fractions import Fraction as F
from itertools import combinations


DEGREE = 50


def odds(s):
    return ((1 + s) ** DEGREE - (1 - s) ** DEGREE) / 2**DEGREE


def root_bracket(epsilon, steps=84):
    def residual(s):
        return (1 + s) ** DEGREE - (1 + epsilon) * (1 + odds(s))

    lo, hi = F(0), F(1, DEGREE - 1)
    assert residual(lo) < 0 < residual(hi)
    for _ in range(steps):
        mid = (lo + hi) / 2
        if residual(mid) < 0:
            lo = mid
        else:
            hi = mid
    return tuple(odds(s) / (1 + odds(s)) for s in (lo, hi))


def log_interval(z, terms=30):
    """Positive atanh series with a geometric upper bound on its remainder."""
    assert 1 <= z <= 2
    w = (z - 1) / (z + 1)
    total = 2 * sum(w ** (2 * j + 1) / (2 * j + 1) for j in range(terms))
    rem = 2 * w ** (2 * terms + 1) / ((2 * terms + 1) * (1 - w * w))
    return total, total + rem


def rate_bounds(lo, hi):
    k = 0
    while 2**k * lo < 1:
        k += 1
    assert 2**k * hi < 2
    l2, u2 = log_interval(F(2))
    lower = k * l2 - log_interval(2**k * hi)[1]
    upper = k * u2 - log_interval(2**k * lo)[0]
    return 1 / upper, 1 / lower


def check_constant(epsilon, p_bounds, coefficient_bounds):
    lo, hi = map(F, p_bounds)
    p_lo, p_hi = root_bracket(epsilon)
    assert lo < p_lo <= p_hi < hi
    c_lo, c_hi = rate_bounds(lo, hi)
    assert F(coefficient_bounds[0]) < c_lo < c_hi < F(coefficient_bounds[1])
    print(f"epsilon={epsilon}, p in {p_bounds}, coefficient in {coefficient_bounds}")


def check_cut_reduction():
    # A two-cycle, a three-cycle, and a four-cycle on nine labels.
    mate = (1, 0, 3, 4, 2, 6, 7, 8, 5)
    n = len(mate)
    checked = 0
    for k in range(1, n // 2 + 1):
        b = F(k, n)
        weight = b / (1 - b)
        for members in combinations(range(n), k):
            cut = set(members)
            outgoing = sum(mate[v] not in cut for v in cut)
            assert outgoing == sum(mate[v] in cut for v in range(n) if v not in cut)
            x = F(outgoing, n)
            cross, internal = x / (b * (1 - b)), (b - x) / b**2
            assert 0 <= cross <= 2
            assert 2 - cross == 1 - weight + weight * internal
            assert (2 - cross) ** DEGREE <= 1 - weight + weight * internal**DEGREE
            checked += 1
    print(f"Checked the pointwise cut inequalities on {checked} mixed-component cuts.")


if __name__ == "__main__":
    check_constant(F(1, 16), ("1.0781845977578871e-16", "1.0781845977578873e-16"),
                   ("0.0271989813474514", "0.0271989813474515"))
    check_constant(F(1, 100), ("1.7677371622719436e-17", "1.7677371622719440e-17"),
                   ("0.0259240321234104", "0.0259240321234106"))
    check_cut_reduction()
