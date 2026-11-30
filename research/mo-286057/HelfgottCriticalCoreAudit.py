"""Independent rational certificates for the critical-scale probability bounds."""

from decimal import Decimal, localcontext
from fractions import Fraction
from math import comb

ETA = Fraction(1, 256)
SCALE = 10**12


def split_cap(delta):
    """Bound the larger root using a rational grid and the quadratic sign."""
    variance = ETA * Fraction(101, 99)
    low, high = int(2 * delta * SCALE), SCALE
    assert (1 - 2 * delta) ** 2 >= variance and 1 > 2 * delta
    while high - low > 1:
        middle = (high + low) // 2
        bound = Fraction(middle, SCALE)
        if bound >= 2 * delta and (bound - 2 * delta) ** 2 >= bound * variance:
            high = middle
        else:
            low = middle
    return Fraction(high, SCALE)


def certificate(rho, both):
    if both:
        mean = 1000**51 * (rho / 26) ** 49
        visits = 101
    else:
        mean = 20000**26 * (rho / 25) ** 24 / 26**25
        visits = 51
    delta = 1 - (1 - ETA) ** 2 * mean / ((1 + ETA) * (mean + 1))
    masses = [
        comb(visits, hits) * rho**hits * (1 - rho) ** (visits - hits)
        for hits in range(visits + 1)
    ]
    assert sum(masses) == 1
    exterior, threshold = min(
        ((1 + ETA) * sum((threshold - hits) * masses[hits]
                         for hits in range(threshold)) / threshold
         + delta * visits * rho / threshold, threshold)
        for threshold in range(1, visits + 1)
    )
    split = split_cap(delta) if both else Fraction(0)
    return mean, delta, threshold, exterior, split, 1 - 10 * exterior - split


if __name__ == "__main__":
    cases = (
        ("0.027", True, "0.014388405"),
        ("0.03", True, "0.148551232"),
        ("0.1", True, "0.666172653"),
        ("0.051", False, "0.001320125"),
        ("0.052", False, "0.031781107"),
        ("0.06", False, "0.215493341"),
    )
    print("rho both mean delta threshold exterior split probability")
    with localcontext() as context:
        context.prec = 14
        for density, both, floor in cases:
            result = certificate(Fraction(density), both)
            assert result[-1] > Fraction(floor)
            print(density, both, *(
                Decimal(value.numerator) / Decimal(value.denominator)
                for value in result
            ))
