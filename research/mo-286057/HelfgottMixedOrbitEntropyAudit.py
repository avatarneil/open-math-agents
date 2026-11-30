"""Rational certificates for the mixed orbit entropy audit."""
from fractions import Fraction as Q


def unit_log_bounds(x):
    """Enclose log(x) on [1, 2] using 24 terms of the atanh series."""
    assert 1 <= x <= 2
    z = (x - 1) / (x + 1)
    partial = 2 * sum(z ** (2 * k + 1) / (2 * k + 1) for k in range(24))
    tail = 2 * z ** 49 / (49 * (1 - z * z))
    return partial, partial + tail


def log_bounds(x):
    if x < 1:
        lo, hi = log_bounds(1 / x)
        return -hi, -lo
    exponent = 0
    while x > 2:
        x /= 2
        exponent += 1
    lo, hi = unit_log_bounds(x)
    lo2, hi2 = unit_log_bounds(Q(2))
    return lo + exponent * lo2, hi + exponent * hi2


def entropy_bounds(x):
    xlo, xhi = log_bounds(x)
    ylo, yhi = log_bounds(1 - x)
    return -x * xhi - (1 - x) * yhi, -x * xlo - (1 - x) * ylo


def margin_bounds(a, w, x):
    """Enclose (a-1/2) H(0.1) - M_a(w)."""
    pi = Q(1, 10)
    y = (pi - w * x) / (1 - w)
    assert 0 < x < 1 and 0 < y < 1
    hxlo, hxhi = entropy_bounds(x)
    hylo, hyhi = entropy_bounds(y)
    hlo, hhi = entropy_bounds(pi)
    phi_lo = a * w * hxlo + (1 - w) * hylo / 3
    phi_hi = a * w * hxhi + (1 - w) * hyhi / 3
    dxlo, dxhi = log_bounds((1 - x) / x)
    dylo, dyhi = log_bounds((1 - y) / y)
    slope_lo = a * w * dxlo - w * dyhi / 3
    slope_hi = a * w * dxhi - w * dylo / 3
    # A feasible point lower-bounds M. Its tangent upper-bounds M,
    # and all feasible points differ from x by at most 1.
    upper_M = phi_hi + max(abs(slope_lo), abs(slope_hi))
    return (a - Q(1, 2)) * hlo - upper_M, (a - Q(1, 2)) * hhi - phi_lo


if __name__ == "__main__":
    checks = [
        ("0.99", "0.15", "0.290989591511", "0.00062057067", "0.00062057068"),
        ("1", "0.15920993", "0.290213679862", "0.0000000010", "0.0000000012"),
        ("1", "0.15920994", "0.290213677328", "-0.0000000021", "-0.0000000018"),
        ("1", "0.159210", "0.290213662120", "-0.0000000214", "-0.0000000212"),
    ]
    for a, w, x, lower, upper in checks:
        lo, hi = margin_bounds(Q(a), Q(w), Q(x))
        assert Q(lower) < lo <= hi < Q(upper), (a, w, float(lo), float(hi))
        print(f"a={a}, w={w}: margin in ({lower}, {upper})")
