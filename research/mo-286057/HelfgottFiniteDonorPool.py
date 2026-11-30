"""Exact probability certificates for the finite reciprocal donor pool."""

from math import factorial, prod

from HelfgottReciprocalAnchorAudit import P, Q, cap, load


def empty_bound(mean, roots, k):
    degree = 2 * len(roots)
    values = [
        prod(Q((x - t) * (x - t - 1), t * (t + 1)) for t in roots)
        for x in range(degree + 1)
    ]
    bound = values[0]
    for j in range(1, degree + 1):
        values = [right - left for left, right in zip(values, values[1:])]
        term = values[0] * Q(mean**j, factorial(j))
        bound += term * (1 + k * cap(j) if term >= 0 else 1 - cap(j)**2)
    return bound


def certify(mean, k, width, roots, claimed):
    empty = empty_bound(mean, roots, k)
    bad_hits = mean * (
        1 + k * cap(1) - (1 - cap(1 + width)**2)**2 / (1 + k * cap(1 + 2 * width))
    )
    unlinked = 1 - (1 - cap(width)**2)**2 / (1 + k * cap(2 * width))
    outside = (1 + k / 16) * (1 - P)**101 + P * load(empty + bad_hits, k)
    success = 1 - unlinked - 10 * outside
    assert success > claimed
    print(
        f"mean={mean}, k={k}, width={width}: empty={float(empty):.10f}, "
        f"bad_hits={float(bad_hits):.10f}, unlinked={float(unlinked):.10f}, "
        f"outside={float(outside):.10f}, success={float(success):.10f}"
    )


if __name__ == "__main__":
    certify(5, Q(1), 1, (3, 7, 12), Q(157, 10000))
    certify(6, Q(1), 1, (4, 8, 14), Q(697, 10000))
    certify(7, Q(1), 1, (5, 10, 18), Q(933, 10000))
    certify(5, Q(1, 16), 1, (3, 6, 11), Q(581, 1000))
    certify(5, Q(1, 16), 3, (3, 6, 11), Q(5705, 10000))
