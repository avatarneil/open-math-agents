"""Exact exponent and probability checks for the multiscale size audit."""

from fractions import Fraction as Q
from itertools import product
from math import isqrt


def overlap_powers(length, sizes, losses, endpoint, logarithmic=False):
    """Return (N power, log N power) in lexicographic asymptotic order."""
    for edges in product((0, 1), repeat=length):
        count = sum(edges)
        if count in (0, length):
            continue
        ends = edges[0] + edges[-1]
        n_power = Q(count) - (0 if logarithmic else endpoint * ends)
        log_power = -endpoint * ends if logarithmic else Q(0)
        for index in range(1, length):
            shore = index % 2
            incidence = edges[index - 1] + edges[index]
            if incidence == 1:
                n_power -= 1
            elif incidence == 2:
                n_power -= 1 + sizes[shore]
            if incidence:
                if logarithmic:
                    log_power += losses[shore]
                else:
                    n_power += losses[shore]
        yield n_power, log_power


def check_profile(sizes, losses, endpoint, logarithmic, expected_means, worst):
    for size, loss in zip(sizes, losses):
        row = (size - 1, loss) if logarithmic else (size - 1 + loss, 0)
        assert row < (0, 0)
    for length, expected in zip((4, 5), expected_means):
        n_power = Q(-1) + (0 if logarithmic else 2 * endpoint)
        log_power = 2 * endpoint if logarithmic else Q(0)
        for position in range(1, length):
            shore = position % 2
            n_power += sizes[shore]
            if logarithmic:
                log_power -= losses[shore]
            else:
                n_power -= losses[shore]
        assert (n_power, log_power) == expected > (0, 0)
        maximum = max(overlap_powers(length, sizes, losses, endpoint, logarithmic))
        assert maximum == worst < (0, 0)
        print(f"length {length}: mean {expected}, worst overlap {maximum}")


def a(width):
    return Q(1, 16 * (100 // width))


def sqrt_upper(value):
    scale = 10**9
    return Q(1 + isqrt(value.numerator * scale**2 // value.denominator), scale)


def coverage_bound(marks):
    complements = tuple(1 - p for p in marks)
    miss = Q(17, 32) * sum(
        complements[s]**51 * complements[1 - s]**50 for s in (0, 1)
    )
    outside = miss
    for shore, length in enumerate((4, 5)):
        delta = 1 - (1 - a(length)**2)**2 / (1 + a(2 * length))
        for time in range(101):
            theta = Q(1)
            best = delta
            for j in range(1, min(50, time) + 1):
                theta *= complements[(shore + j) % 2]
                variance = a(2 * j) + 2 * a(j)**2
                score = theta * delta + min(theta, 1 - theta) * sqrt_upper(
                    delta * variance
                )
                best = min(best, score)
            outside += marks[shore] * best / 2
    return miss, outside


if __name__ == "__main__":
    sizes = (Q(2, 5), Q(9, 25))
    check_profile(sizes, (Q(1, 10000), Q(2, 10000)), Q(3, 10000), False,
                  ((Q(1201, 10000), 0), (Q(13, 25), 0)), (Q(-1, 10000), 0))
    check_profile(sizes, (Q(1, 3), Q(1, 2)), Q(1), True,
                  ((Q(3, 25), Q(2, 3)), (Q(13, 25), Q(1, 3))), (0, Q(-1, 2)))
    check_profile((Q(2, 5),) * 2, (Q(1, 2),) * 2, Q(1), True,
                  ((Q(1, 5), Q(1, 2)), (Q(3, 5), 0)), (0, Q(-1, 2)))

    for marks, floor in (((Q(4, 100), Q(5, 100)), Q(72825, 100000)),
                         ((Q(5, 100),) * 2, Q(75, 100))):
        miss, outside = coverage_bound(marks)
        probability = 1 - 10 * outside
        assert probability > floor
        print(f"p={marks}: miss <= {float(miss):.10f}, "
              f"outside <= {float(outside):.10f}, success >= {float(probability):.10f}")
