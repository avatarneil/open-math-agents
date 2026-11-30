"""Check the strengthened fixed-root bounds with exact rational arithmetic."""

from fractions import Fraction


def mismatch_bound_at_minimum_n(fraction, minimum_n):
    """Evaluate g_n where the cap is inactive and g_n decreases with n."""
    assert 0 <= fraction <= 1 - Fraction(1, minimum_n)
    return 2 * fraction - fraction**2 + fraction * (1 - fraction) / (minimum_n - 1)


def main():
    order = 10**8
    minimum_n = order // 2 - 50
    kappa = Fraction(17, 16)
    theta = 1 - 1 / kappa
    assert (1 - (10 + 2 * kappa) * theta) / 6 == Fraction(13, 272)
    assert (6 - 5 * kappa) / 6 == Fraction(11, 96)

    upper_mass = Fraction("0.134")
    weight = 2 - kappa
    upper_disagreement = (2 * upper_mass + kappa - 1) / weight
    upper_failures = 2 * (upper_mass + kappa - 1) / weight
    assert upper_failures + mismatch_bound_at_minimum_n(
        upper_disagreement, minimum_n
    ) < 1

    h = Fraction("0.19098")
    assert 2 * h + mismatch_bound_at_minimum_n(2 * h, minimum_n) < 1
    lower = Fraction(15, 16)
    rho = Fraction(1, 2210)
    matching_factor = 1 - Fraction(50, order - 99)
    weak_hit = 1 - lower**2 + 100 * lower**2 * (rho + Fraction(3, order))
    sparse = h * matching_factor * lower**2 - Fraction(34, 33) * weak_hit
    p = 3 * rho
    two_triples = 1 - (1 - p)**50 - 50 * p * (1 - p)**49
    dense = lower * (
        two_triples - Fraction(2450, order - 98) - Fraction(6325, order)
    )
    assert sparse > Fraction("0.00211280")
    assert dense > Fraction("0.00194421")
    assert min(sparse, dense) > Fraction("0.00194")
    print(f"Sparse: {float(sparse):.12f}. Dense: {float(dense):.12f}.")


if __name__ == "__main__":
    main()
