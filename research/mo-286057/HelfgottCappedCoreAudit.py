"""Rational checks for the capped-core lower bounds."""

from fractions import Fraction
from math import comb


ETA = Fraction(1, 256)
LOWER, UPPER = 1 - ETA, 1 + ETA
TRAFFIC = ETA * Fraction(101, 99)


def bound(density, shores, prefactor, layered):
    if prefactor is None:
        inverse_mean = 0
    elif shores == 2:
        layer_divisor = 26 if layered else 1
        inverse_mean = 1 / (prefactor**51 * (density / layer_divisor)**49)
    else:
        left_divisor, right_divisor = (25, 26) if layered else (1, 1)
        inverse_mean = right_divisor**25 / (prefactor**26 * (density / left_divisor)**24)

    miss = 1 - LOWER**2 / (UPPER * (1 + inverse_mean))
    visits = (51, 50) if shores == 2 else (51,)
    total = sum(visits)
    results = []
    for threshold in range(1, total + 1):
        weights = [10 * count * density / threshold for count in visits]
        if min(weights) < 2:
            break
        penalty = sum(weight**2 / (2 * (weight - 1)) for weight in weights)
        hinge = sum(
            Fraction(threshold - count, threshold) * comb(total, count)
            * density**count * (1 - density)**(total - count)
            for count in range(threshold)
        )
        result = 1 - 10 * UPPER * hinge - miss * penalty
        if shores == 2:
            result -= TRAFFIC
        results.append((result, threshold))
    return max(results)


if __name__ == "__main__":
    for density, shores, prefactor, layered, floor in [
        ("0.0245", 2, 1000, True, "0.01916"),
        ("0.048", 1, 20000, True, "0.03431"),
        ("0.0245", 2, 42, False, "0.01754"),
        ("0.048", 1, 21, False, "0.01069"),
        ("0.0243", 2, 50, False, "0.00342"),
        ("0.0472", 1, 25, False, "0.00055"),
    ]:
        result, threshold = bound(Fraction(density), shores, prefactor, layered)
        print(density, shores, prefactor, layered, float(result), threshold)
        assert result > Fraction(floor) and threshold == 1

    for shores, prefactor, low, high in [
        (2, 1000, "0.02426249", "0.02426250"),
        (1, 20000, "0.04717820", "0.04717821"),
        (2, None, "0.02425768", "0.02425769"),
        (1, None, "0.04717820", "0.04717821"),
    ]:
        lower, lower_threshold = bound(Fraction(low), shores, prefactor, True)
        upper, upper_threshold = bound(Fraction(high), shores, prefactor, True)
        assert lower < 0 < upper and lower_threshold == upper_threshold == 1
        print(shores, prefactor, low, high)
