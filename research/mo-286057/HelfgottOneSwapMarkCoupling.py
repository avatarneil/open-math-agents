"""Exact integer checks for the one-swap mark coupling audit."""
from fractions import Fraction
from math import comb


def binomial_cdf_numerator(n, radius, numerator, denominator):
    return sum(
        comb(n, j) * numerator**j * (denominator - numerator)**(n - j)
        for j in range(radius + 1)
    )


def certify_profile(n, denominator, target):
    """Certify F(r+1) >= target wherever F(r) = 1/2."""
    scale = denominator**n
    for radius in range(n - 1):
        lo, hi = 0, denominator
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if 2 * binomial_cdf_numerator(n, radius, mid, denominator) <= scale:
                hi = mid
            else:
                lo = mid
        cdf = binomial_cdf_numerator(n, radius + 1, hi, denominator)
        assert cdf * target.denominator >= scale * target.numerator, (n, radius, hi)
    print(f"Certified n={n}, {n - 1} radii, F(r+1) >= {target} at F(r)=1/2.")


def certify_obstruction():
    n, r, numerator, denominator = 183, 90, 494546, 1000000
    scale = denominator**n
    a = binomial_cdf_numerator(n, r, numerator, denominator)
    b = binomial_cdf_numerator(n, r + 1, numerator, denominator)
    assert 2 * a < scale < 2 * b
    deficit = Fraction(scale - 17 * (b - a), 16 * scale)
    assert deficit > Fraction(1, 12000)
    print(f"Certified n={n} obstruction, limiting defect >= {float(deficit):.10g}.")


if __name__ == "__main__":
    certify_profile(100, 10000, Fraction(23, 40))
    certify_profile(182, 1000000, Fraction(19, 34))
    certify_obstruction()
