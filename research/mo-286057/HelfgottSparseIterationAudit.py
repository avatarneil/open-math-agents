"""Certify the sharpened three-image bounds in the independent audit."""

from fractions import Fraction
from math import comb


def binomial_tail(trials, threshold, probability):
    return sum(
        comb(trials, count) * probability**count * (1 - probability)**(trials - count)
        for count in range(threshold, trials + 1)
    )


lower = Fraction(255, 256)
upper = Fraction(257, 256)
delta = 1 - lower**2 / upper
kappa = Fraction(17, 16)
no_giant = Fraction(82, 100)

rows = [
    # Marked percentage, records, growth degree, required visits, coverage per mille,
    # exponent denominator, and certified giant probability per 10,000.
    (1, 101, 51, 13, 610, 663, 50),
    (2, 101, 51, 20, 842, 1020, 15),
    (3, 101, 51, 22, 909, 1122, 190),
    (3, 51, 26, 17, 754, 442, 110),
]

for percent, records, degree, visits, coverage_milli, denominator, floor in rows:
    rho = Fraction(percent, 100)
    coverage = Fraction(coverage_milli, 1000)
    short_mass = upper * (1 - rho)**records + records * rho * delta
    coverage_probability = 1 - short_mass / (1 - coverage)
    survival = binomial_tail(26, visits, coverage)
    mass = max(1 - kappa * (1 - survival), (2 - kappa) * survival)
    conditional_probability = (mass**2 / (kappa * survival) - no_giant) / (1 - no_giant)
    joint = coverage_probability * conditional_probability
    assert degree * visits == denominator
    assert coverage_probability > 0 and conditional_probability > 0
    assert joint > Fraction(floor, 10_000)
    print(
        f"1/{denominator}: coverage {float(coverage_probability):.6%}, "
        f"conditional giant {float(conditional_probability):.6%}, "
        f"joint lower bound {float(joint):.6%}"
    )
