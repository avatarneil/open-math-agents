"""Verify the strict numerical margins in HelfgottSparseCoreIteration.html."""

from fractions import Fraction as Q
from math import comb

lower, upper = Q(255, 256), Q(257, 256)
delta = 1 - lower**2 / upper
kappa = Q(17, 16)
no_giant_mass = Q(82, 100)

rows = [
    (Q(1, 100), 101, Q(60, 100), 11, 51, 561, Q(61, 1000), Q(26, 1000)),
    (Q(2, 100), 101, Q(82, 100), 18, 51, 918, Q(144, 1000), Q(45, 1000)),
    (Q(3, 100), 101, Q(90, 100), 21, 51, 1071, Q(183, 1000), Q(44, 1000)),
    (Q(3, 100), 51, Q(74, 100), 15, 26, 390, Q(114, 1000), Q(50, 1000)),
]

for rho, visits, coverage, required, growth, denominator, coverage_floor, giant_floor in rows:
    exterior = upper * (1 - rho)**visits + visits * rho * delta
    coverage_probability = 1 - exterior / (1 - coverage)
    missed = sum(
        comb(26, count) * coverage**count * (1 - coverage)**(26 - count)
        for count in range(required)
    )
    surviving = 1 - kappa * missed
    assert surviving > 0
    conditional_giant = (surviving**2 / kappa - no_giant_mass) / (1 - no_giant_mass)
    assert growth * required == denominator
    assert coverage_probability > coverage_floor
    assert coverage_probability * conditional_giant > giant_floor
    assert 1 - 10 * (1 - coverage)**51 > Q(99, 100)
    print(
        f"1/{denominator}: coverage {float(coverage_probability):.6%}, "
        f"conditional giant {float(conditional_giant):.6%}, "
        f"joint lower bound {float(coverage_probability * conditional_giant):.6%}"
    )
