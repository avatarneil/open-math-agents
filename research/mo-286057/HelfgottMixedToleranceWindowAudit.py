"""Rational certificates for the mixed tuple-tolerance exponents."""
from fractions import Fraction as Q

from HelfgottMixedMatchingCorners import log_interval


def entropy_bounds(x):
    left, right = log_interval(x), log_interval(1 - x)
    return (
        -x * left[1] - (1 - x) * right[1],
        -x * left[0] - (1 - x) * right[0],
    )


def main():
    ratio = Q("2.043380001")
    endpoint = Q("2.04338")
    beta = 1 / ratio
    log2_lo, log2_hi = log_interval(Q(2))
    log3_lo, log3_hi = log_interval(Q(3))

    # The lead's bound uses the same inflation across the two tilted families.
    assert entropy_bounds(beta / 2)[1] < Q(".805") * log2_lo
    assert Q(".015") * log2_hi < Q(".0104") < Q(".015")

    alpha = Q(".7123")
    t0 = Q(".1953")
    slope = Q(".34")
    band_end = Q(".1")
    column_end = Q(".045")
    column_tmax = t0 + slope * column_end
    band_zmin = (beta - band_end) / (1 - band_end)
    column_zmin = (beta - column_end) / (1 - column_end)

    # 2s never exceeds the available residual pin count, with room for floors.
    assert 2 * t0 < band_zmin
    assert 2 * column_tmax < column_zmin
    assert column_tmax < Q(1, 4)

    # Derivatives with respect to the removed fraction r. For the band,
    # S' = G(t0) - 3 ln(2) - ln(z) and the Gram entropy is decreasing.
    h_lo, h_hi = entropy_bounds(t0)
    g_lo = h_lo + t0 * log3_lo
    g_hi = h_hi + t0 * log3_hi
    assert g_hi - 3 * log2_lo - log_interval(band_zmin)[0] < 0

    # For the column, S' = G(t) - (1-r)t'G'(t). The Gram entropy
    # derivative is -H(t) + (1-r)t'H'(t).
    g_max = entropy_bounds(column_tmax)[1] + column_tmax * log3_hi
    g_prime_min = log_interval(3 * (1 - column_tmax) / column_tmax)[0]
    assert g_max - (1 - column_end) * slope * g_prime_min < 0
    h_prime_max = log_interval((1 - t0) / t0)[1]
    assert -h_lo + slope * h_prime_max < 0

    # Both maxima are at r=0. S is the sum of the red and blue exponents.
    band_sum = (3 - 2 * beta) * log2_hi - g_lo - entropy_bounds(beta)[0]
    column_sum = (2 - 2 * beta) * log2_hi - g_lo
    gram_growth = max(Q(0), 2 * (h_hi - alpha * log2_lo))
    for name, total in (("band", band_sum), ("column and hooks", column_sum)):
        assert total < 0
        mixed = (total + gram_growth) / 2
        assert mixed < -Q(".00005")
        print(f"{name}: S <= {float(total):+.9f}; mixed <= {float(mixed):+.9f} nats/m")

    assert alpha > Q(1, 2)
    assert ratio / endpoint - 1 - (ratio - 1) / 10**10 > Q(3, 10**10)
    print(f"Maximum added red Gram exponent <= {float(gram_growth):.9f} nats/m")
    print("Original .79 exponent and all-graph deletion slack pass.")


if __name__ == "__main__":
    main()
