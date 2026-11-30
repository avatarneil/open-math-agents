"""Exact probability and width checks for the long-entrance certificate."""

from fractions import Fraction as Q

UPPER = Q(17, 16)
GRID = 10**12


def excess_bounds(width):
    """Bracket the cap excess on a rational grid."""
    replicas = 100 // width
    lo, hi = 0, GRID // 16
    while lo < hi:
        mid = (lo + hi) // 2
        if (1 + Q(mid, GRID)) ** replicas >= UPPER:
            hi = mid
        else:
            lo = mid + 1
    return Q(max(0, lo - 1), GRID), Q(lo, GRID)


def certificate(j, k, two_sided, load=None, optimistic=False):
    """Return bounds for the mean, failed-entrance mass and variance."""
    h = 2 * j - 1
    assert max(2 * h, h + 4 * k) <= 100
    index = int(not optimistic)

    def excess(width):
        return excess_bounds(width)[index]

    cap_slope = Q(1, 16) if two_sided else Q(1)

    def lower(width):
        return 1 - excess(width) ** 2

    def upper(width):
        return 1 + cap_slope * excess(width)

    mean = lower(h)
    failed_mass = upper(h) - lower(h + 2 * k) ** 2 / upper(h + 4 * k)
    variance = upper(2 * h) - mean**2
    if load is not None:
        variance += upper(h) / load
    return mean, failed_mass, variance


def passes(bounds, p):
    mean, failed_mass, variance = bounds
    margin = mean * p - failed_mass
    return margin > 0 and margin**2 > variance * p * (1 - p)


def certified_floor(bounds):
    """Largest certified floor on a grid of 0.01 percentage point."""
    lo, hi = 0, 10_000
    while lo < hi:
        mid = (lo + hi + 1) // 2
        p = (1 - Q(mid, 10_000)) / 10
        if passes(bounds, p):
            lo = mid
        else:
            hi = mid - 1
    return Q(lo, 100)


def check_widths():
    """Verify the depth limits of this specific variance certificate."""
    for two_sided in (False, True):
        for j in range(1, 26):
            h = 2 * j - 1
            for k in range(1, (100 - h) // 4 + 1):
                expected = two_sided or (
                    j <= 13 and k <= (24, 24, 23, 23, 20, 9, 9, 8, 8, 7, 6, 5, 4)[j - 1]
                )
                assert passes(certificate(j, k, two_sided), Q(1, 10)) == expected, (j, k)
                assert passes(certificate(j, k, two_sided, optimistic=True), Q(1, 10)) == expected


if __name__ == "__main__":
    check_widths()
    for k, upper_only, two_sided in ((1, "11.559", "9.140"), (23, "225.812", "11.638")):
        assert passes(certificate(3, k, False, Q(upper_only)), Q(1, 10))
        assert passes(certificate(3, k, True, Q(two_sided)), Q(1, 10))

    for j, k in ((3, 1), (3, 23), (6, 9), (13, 4), (25, 12)):
        for load in (None, 16, 1024):
            results = [
                certified_floor(certificate(j, k, two_sided, load))
                for two_sided in (False, True)
            ]
            print(j, k, load, *(f"{float(result):.2f}%" for result in results))

    for j, k in ((3, 1), (3, 23), (6, 9), (13, 4), (25, 12)):
        for two_sided in (False, True):
            mean, failed_mass, variance = certificate(j, k, two_sided)
            diagonal = certificate(j, k, two_sided, 1)[2] - variance
            p = Q(1, 10)
            room = (mean * p - failed_mass) ** 2 / (p * (1 - p)) - variance
            if passes((mean, failed_mass, variance), p):
                print("critical load", j, k, two_sided, f"{float(diagonal / room):.6f}")
