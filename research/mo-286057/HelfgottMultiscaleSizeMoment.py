"""Rational checks for HelfgottMultiscaleSizeMoment.html."""
from fractions import Fraction as Q
from math import isqrt


def cap(width):
    return Q(1, 16 * (100 // width))


def sqrt_upper(value):
    scale = 10**9
    return Q(isqrt(value.numerator * scale**2 // value.denominator) + 1, scale)


coverage = [Q(4, 100), Q(5, 100)]
minimum_endpoint = Q(3, 10000)
large_size = [Q(2, 5), Q(9, 25)]
large_mass_loss = [Q(1, 10000), Q(2, 10000)]
mean_power = [size - loss for size, loss in zip(large_size, large_mass_loss)]

for length in (4, 5):
    roles = [position % 2 for position in range(length + 1)]
    mean_exponent = (
        2 * minimum_endpoint + sum(mean_power[s] for s in roles[1:-1]) - 1
    )
    assert mean_exponent > 0
    overlap_exponents = []
    for mask in range(1, (1 << length) - 1):
        edges = [(mask >> index) & 1 for index in range(length)]
        exponent = sum(edges) - minimum_endpoint * (edges[0] + edges[-1])
        for position, shore in enumerate(roles[1:-1], 1):
            incident = edges[position - 1] + edges[position]
            if incident == 1:
                exponent += large_size[shore] - 1 - mean_power[shore]
            elif incident == 2:
                exponent -= 1 + mean_power[shore]
        assert exponent < 0
        overlap_exponents.append(exponent)
    print(f"length {length}: mean power {mean_exponent}, "
          f"worst proper overlap power {max(overlap_exponents)}")

miss = Q(17, 16) * sum(
    (1 - coverage[s])**51 * (1 - coverage[1 - s])**50 for s in (0, 1)
) / 2
outside = miss
for shore, length in enumerate((4, 5)):
    delta = 1 - (1 - cap(length)**2)**2 / (1 + cap(2 * length))
    for time in range(101):
        theta = Q(1)
        best = delta
        for lookback in range(1, min(time, 50) + 1):
            theta *= 1 - coverage[(shore + lookback) % 2]
            variance_factor = cap(2 * lookback) + 2 * cap(lookback)**2
            bound = theta * delta + min(theta, 1 - theta) * sqrt_upper(
                variance_factor * delta
            )
            best = min(best, bound)
        outside += coverage[shore] * best / 2

assert miss < Q(10140847, 10**9)
assert outside < Q(27175, 10**6)
assert 1 - 10 * outside > Q(7282, 10**4)
print(f"missed fraction upper bound {float(miss):.10f}")
print(f"outside fraction upper bound {float(outside):.10f}")
print(f"strict giant probability lower bound {float(1 - 10 * outside):.10f}")
