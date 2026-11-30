"""Exact lower bounds for a strict 90% component in two independent images."""

from fractions import Fraction as Q
from itertools import product
from math import comb


def pair_cost(weight):
    assert weight >= 2
    return weight**2 / (2 * (weight - 1))


def success_bound(rho, both, multiple, threshold):
    visits = [51, 50] if both else [51]
    h = sum(visits)
    eta = Q(1, 256)
    if both:
        mean = multiple**51 * (rho / 26)**49
    else:
        mean = multiple**26 * (rho / 25)**24 / 26**25
    delta = 1 - (1 - eta)**2 / ((1 + eta) * (1 + 1 / mean))
    deficit = sum(Q(threshold - x, threshold) * comb(h, x) * rho**x
                  * (1 - rho)**(h-x) for x in range(threshold))
    cost = sum(pair_cost(10 * n * rho / threshold) for n in visits)
    traffic = eta * Q(101, 99) if both else Q(0)
    return 1 - 10 * (1 + eta) * deficit - cost * delta - traffic


def replica_excess(width):
    """Round the upper replica factor upward using integer powers alone."""
    replicas = 100 // width
    scale = 10**9
    lo, hi = 0, scale // 16
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if 16 * (scale + mid)**replicas >= 17 * scale**replicas:
            hi = mid
        else:
            lo = mid
    return Q(hi, scale)


def simple_path_bound(rho, both, multiple, length, threshold):
    eps = Q(1, 16)
    assert 2 <= length <= 50 and length % 2 == 0
    if both:
        mean = multiple**(length + 1) * rho**(length - 1)
    else:
        mean = multiple**(length//2 + 1) * rho**(length//2 - 1)
    mean_ratio = 1 - replica_excess(length)**2
    second_ratio = 1 + eps * replica_excess(2 * length)
    miss = 1 - mean_ratio**2 / (second_ratio + mean_ratio / mean)
    visits = [51, 50] if both else [51]
    cost = sum(pair_cost(10 * n * rho / threshold) for n in visits)
    total = sum(visits)
    deficit = sum(Q(threshold-x, threshold) * comb(total, x) * rho**x
                  * (1-rho)**(total-x) for x in range(threshold))
    traffic = eps * replica_excess(2) + 2 * replica_excess(1)**2 if both else 0
    return 1 - 10*(1+eps**2)*deficit - cost*miss - traffic


def partitions(total, ceiling):
    if not total:
        yield ()
    for part in range(min(total, ceiling), 0, -1):
        for rest in partitions(total-part, part):
            yield (part, *rest)


def finite_checks():
    for partition in partitions(16, 16):
        p = 1 - Q(partition[0], 16)
        disconnected = 1 - sum(Q(size, 16)**2 for size in partition)
        for weight in [Q(2), Q(7, 3), Q(3), Q(16, 3), Q(51, 4), Q(32)]:
            assert min(1, weight * p) <= pair_cost(weight) * disconnected
    for i, j in product(range(21), repeat=2):
        p, q = Q(i, 20), Q(j, 20)
        v = max(0, 1 - p - q)**2
        assert min(1, 2*p + 2*q) + v >= 1


if __name__ == "__main__":
    finite_checks()
    rows = [
        (True, 243, 1, 3063), (True, 245, 1, 19162),
        (True, 250, 1, 57757), (True, 270, 1, 191932),
        (True, 300, 1, 343853), (True, 1000, 4, 812716),
        (False, 475, 1, 13625), (False, 480, 1, 34313),
        (False, 510, 1, 146869),
    ]
    for both, basis_points, threshold, floor_ppm in rows:
        rho = Q(basis_points, 10000)
        bound = success_bound(rho, both, 1000 if both else 20000, threshold)
        assert Q(floor_ppm, 10**6) < bound < Q(floor_ppm+1, 10**6)
        print(f"{'both' if both else 'one'}: {basis_points} basis points; "
              f"success > {floor_ppm}/1000000")
    for rho, both, multiple, length, threshold, floor in [
        ("0.02335", True, 50, 50, 1, "0.00221"),
        ("0.0245", True, 42, 50, 1, "0.1006"),
        ("0.03", True, 40, 50, 1, "0.4431"),
        ("0.04565", False, 25, 50, 1, "0.00255"),
        ("0.048", False, 21, 50, 1, "0.08575"),
        ("0.0229", True, 65, 24, 1, "0.001"),
        ("0.02265", True, 80, 6, 1, "0.0005"),
        ("0.02261", True, 300, 2, 1, "0.0005"),
        ("0.0444", False, 120, 6, 1, "0.001"),
        ("0.0443", False, 500, 2, 1, "0.001"),
    ]:
        result = simple_path_bound(Q(rho), both, multiple, length, threshold)
        print(f"length={length}, both={both}, C={multiple}, rho={rho}, "
              f"probability > {int(result * 10**8)}/10^8")
        assert result > Q(floor)
