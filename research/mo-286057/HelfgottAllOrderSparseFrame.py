"""Finite checks for the all-order sparse-frame argument. Run with Python 3."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations, product
from math import isqrt, perm


def affine_maps(size):
    dimension = size.bit_length() - 1
    for basis in product(range(1, size), repeat=dimension):
        linear = [0]
        for vector in basis:
            linear += [point ^ vector for point in linear]
        if len(set(linear)) == size:
            for shift in range(size):
                yield tuple(point ^ shift for point in linear)


def inverse(mapping):
    return tuple(sorted(range(len(mapping)), key=mapping.__getitem__))


def cells(*parts):
    mapping = [0] * sum(map(len, parts))
    for part in parts:
        for point, next_point in zip(part, part[1:] + part[:1]):
            mapping[point] = next_point
    return tuple(mapping)


def span(points):
    if not points:
        return set()
    anchor = points[0]
    directions = {0}
    for point in points[1:]:
        directions |= {direction ^ point ^ anchor for direction in directions}
    return {anchor ^ direction for direction in directions}


def old_span(points, label, size):
    block = label // size
    return span([point for point in points if point // size == block])


def check_walk():
    n, size, steps = 9, 4, 4
    a = cells((0, 1), (2, 4), (3, 7), (5, 6, 8))
    b = cells((0, 5), (1, 4), (2, 3), (6, 7, 8))
    local = tuple(affine_maps(size))
    assert len(local) == 24
    exposures = defaultdict(Counter)
    padding = [0] * (steps + 1)
    successes = 0
    for first, second in product(local, repeat=2):
        g = first + tuple(4 + x for x in second) + (8,)
        h = inverse(g)
        for root in range(n):
            p, q = [root], [h[root]]
            stopped = root == 8
            padding[0] += stopped
            for t in range(1, steps + 1):
                if t % 2:
                    forced, other, mapping = p, q, h
                    point = a[p[-1]]
                else:
                    forced, other, mapping = q, p, g
                    point = b[q[-1]]
                counterpart = mapping[point]
                padding[t] += point == 8
                if not stopped:
                    stopped = point == 8 or point in old_span(forced, point, size)
                    if not stopped:
                        key = (t, tuple(p), tuple(q), point)
                        exposures[key][counterpart] += 1
                forced.append(point)
                other.append(counterpart)
            if not stopped:
                successes += 1
                assert len(set(p)) == steps + 1
    assert successes and all(count == len(local) ** 2 for count in padding)
    for (t, p, q, point), counts in exposures.items():
        block_start = (point // size) * size
        candidates = set(range(block_start, block_start + size))
        candidates -= old_span(q if t % 2 else p, point, size)
        assert counts.keys() == candidates
        assert len(set(counts.values())) == 1
    print(f"Verified {len(exposures)} adaptive exposure slices and uniform padding marginals.")


def check_directions():
    n, size = 7, 4
    base = cells((0, 1, 2), (3, 4), (5, 6))
    total = 0
    for mapping in permutations(range(n)):
        count = Counter(mapping[x] ^ mapping[y] for x, y in enumerate(base)
                        if mapping[x] < size and mapping[y] < size)
        total += sum(value ** 2 for value in count.values())
    disjoint = sum(len({x, y, u, v}) == 4
                   for x, y in enumerate(base) for u, v in enumerate(base))
    shared_bound = n + sum(base[y] == x for x, y in enumerate(base))
    distinct_targets = (size - 1) * size * (size - 2)
    expected = Fraction(disjoint * distinct_targets, perm(n, 4))
    expected += Fraction(shared_bound * size * (size - 1), perm(n, 2))
    assert Fraction(total, perm(n, n)) == expected
    print(f"Verified exact squared direction moment {expected} including the triple.")


def check_tuple_transport():
    n = 5
    even = [p for p in permutations(range(n))
            if sum(p[i] > p[j] for i in range(n) for j in range(i + 1, n)) % 2 == 0]
    frames = ((0, 1, 2, 3, 4), (1, 0, 2, 3, 4), (3, 1, 2, 0, 4))
    mixed = [tuple(g[x] for x in p) for p in even for g in frames]
    for source in permutations(range(n), 3):
        counts = Counter(tuple(p[x] for x in source) for p in mixed)
        assert len(counts) == perm(n, 3)
        assert set(counts.values()) == {len(frames)}
    assert len(set(mixed)) == 120
    print("Verified exact ordered triples for a mixture of fixed frame compositions.")


def check_parameters():
    for exponent in (256, 512, 1024):
        n = (1 << exponent) + (1 << (exponent - 2)) + 7
        size = 1 << (3 * exponent // 4)
        steps = exponent // 8
        # The moment bound is below 4N at these orders.
        expected_square = 2 * n + Fraction(
            17 * n * n * (n // size) * (size - 1) * size * (size - 2),
            16 * perm(n, 4))
        assert expected_square <= 4 * n
        delta_bound = 4 * (isqrt(n) + 1)
        seed_bound = Fraction((steps + 1) * (n % size), n)
        seed_bound += Fraction(steps * (1 << steps) * (steps + delta_bound),
                               size - (1 << steps))
        assert seed_bound < Fraction(1, 1 << (exponent // 16))
        print(f"Verified log₂ N ≈ {exponent} short-mass bound {float(seed_bound):.3g}.")


if __name__ == "__main__":
    check_walk()
    check_directions()
    check_tuple_transport()
    check_parameters()
