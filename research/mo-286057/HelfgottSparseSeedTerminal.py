"""Exact rational certificate for the sparse-seed capture probability."""

from fractions import Fraction

CAP = Fraction(17, 16)
LOAD = 10_000
ROOT_UPPER = 1 + Fraction(121323, 10**8)
MISSED_UPPER = Fraction(734, 10_000)


def certify() -> Fraction:
    assert ROOT_UPPER**50 > CAP
    variance_upper = ROOT_UPPER - 1 + Fraction(1, LOAD)
    disconnected = 1 - Fraction(LOAD - 1, LOAD)**50 / CAP

    # The positive root of (x - disconnected)^2 = variance * x
    # lies below MISSED_UPPER when the polynomial is positive there
    # and MISSED_UPPER exceeds disconnected.
    assert MISSED_UPPER > disconnected
    assert (MISSED_UPPER - disconnected)**2 > variance_upper * MISSED_UPPER
    return 1 - 10 * MISSED_UPPER


if __name__ == "__main__":
    print(f"Limiting inferior capture probability exceeds {float(certify()):.1%}.")
