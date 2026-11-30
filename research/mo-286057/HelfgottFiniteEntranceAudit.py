"""Independent rational cuts and an exhaustive eight-port asymmetric check."""

from fractions import Fraction
from itertools import permutations

F = Fraction
UPPER = F(17, 16)
SCALE = 10**13


def upper_excess(width):
    replicas = 100 // width
    low, high = 0, SCALE // 16
    while low < high:
        midpoint = (low + high) // 2
        if (1 + F(midpoint, SCALE)) ** replicas >= UPPER:
            high = midpoint
        else:
            low = midpoint + 1
    return F(low, SCALE)


def bounds(h, bridge, load, two_sided, reverse=False):
    def lower(width):
        return 1 - upper_excess(width) ** 2

    def upper(width):
        slope = F(1, 16) if two_sided else 1
        return 1 + slope * upper_excess(width)

    assert 2 * h <= 100
    assert 2 * bridge + (0 if reverse else h) <= 100
    if reverse:
        failed = 1 - lower(bridge) ** 2 / upper(2 * bridge)
    else:
        failed = upper(h) - lower(h + bridge) ** 2 / upper(h + 2 * bridge)
    variance = upper(2 * h) - lower(h) ** 2
    if load is not None:
        variance += upper(h) / load
    return lower(h), failed, variance


def strict_cut(moment_bounds, floor_basis_points):
    mean, failed, variance = moment_bounds
    p = (1 - F(floor_basis_points, 10_000)) / 10
    margin = mean * p - failed
    return margin > 0 and margin**2 > variance * p * (1 - p)


def check_floors():
    rows = (
        (5, 2, 16, False, 2046, 3973),
        (5, 46, None, False, 825, 8578),
        (5, 46, 1024, False, 628, 8341),
        (11, 18, None, False, 3119, 9441),
        (11, 18, 1024, False, 2993, 9310),
        (25, 8, 1024, False, 23, 9073),
        (49, 24, 1024, False, None, 7306),
        (5, 50, 16, True, None, 3039),
        (5, 50, 1024, True, 1606, 9065),
        (5, 50, None, True, 1796, 9250),
    )
    for h, bridge, load, reverse, upper, both in rows:
        for two_sided, floor in enumerate((upper, both)):
            moments = bounds(h, bridge, load, two_sided, reverse)
            if floor is None:
                assert not strict_cut(moments, 0)
            else:
                assert strict_cut(moments, floor)
    for two_sided, sufficient_load in enumerate((F("90.012"), F("10.181"))):
        assert strict_cut(bounds(5, 50, sufficient_load, two_sided, True), 0)


def check_small_matching():
    # Old cells are pairs. Second-shore pairs 0 and 1 are designated seed
    # pieces, pairs 2 and 3 are exterior. The old root is old pair 0.
    n_ports = 8
    old_root = (0, 1)
    seed = range(4)
    count = diagonal = off_diagonal = 0
    has_connected_with_no_direct_contact = has_disconnected = False

    for match in permutations(range(n_ports)):
        inverse = {port: old for old, port in enumerate(match)}
        entrances = set()
        for start in old_root:
            exterior = match[start]
            if exterior in seed:
                continue
            arrive = inverse[exterior ^ 1]
            end = match[arrive ^ 1]
            if arrive not in old_root and end in seed:
                entrances.add((start, arrive, arrive ^ 1))

        reverse_total = 0
        for end in seed:
            middle = inverse[end] ^ 1
            exterior = match[middle]
            if exterior in seed:
                continue
            start = inverse[exterior ^ 1]
            if start // 2 != middle // 2:
                reverse_total += 1
                if start in old_root:
                    assert (start, middle, middle ^ 1) in entrances
        assert len(entrances) <= reverse_total <= len(seed)

        component = {inverse[0]}
        frontier = list(component)
        for old in frontier:
            for adjacent in (old ^ 1, inverse[match[old] ^ 1]):
                if adjacent not in component:
                    component.add(adjacent)
                    frontier.append(adjacent)
        has_connected_with_no_direct_contact |= (
            len(component) == n_ports and all(match[old] not in seed for old in old_root)
        )
        has_disconnected |= len(component) < n_ports

        size = len(entrances)
        count += size
        diagonal += size
        off_diagonal += size * (size - 1)

    outcomes = 40_320
    mean = F(count, outcomes)
    assert mean == F(2 * 6 * 4 * 4, 8 * 7 * 6)
    assert F(diagonal, outcomes) / mean**2 == 1 / mean
    assert off_diagonal > 0
    assert has_connected_with_no_direct_contact and has_disconnected
    print(f"Eight-port check: mean {mean}, normalized diagonal {1 / mean}")


if __name__ == "__main__":
    check_floors()
    check_small_matching()
    print("All strict rational cuts passed.")
