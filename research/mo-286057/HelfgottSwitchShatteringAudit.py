"""Exact checks for the fixed-order tree and changing-order K4 construction."""
from fractions import Fraction
from itertools import combinations, permutations, product
from random import Random

EDGES = tuple(combinations(range(4), 2))
TEMPLATES = {
    0: ((0, 5, 10, 15), 0),
    1: ((0, 0, 5, 10), 0),
    3: ((0, 2, 37, 7), 0),
    7: ((0, 0, 5, 10), 1),
    11: ((0, 0, 0, 5), 0),
    12: ((0, 5, 5, 0), 0),
    13: ((0, 2, 5, 37), 0),
    15: ((0, 0, 0, 5), 1),
    30: ((0, 5, 0, 5), 3),
    31: ((0, 0, 0, 5), 3),
    63: ((0, 0, 0, 0), 0),
}


def template_lookup():
    lookup = {}
    for trace, (positions, bits) in TEMPLATES.items():
        for perm in permutations(range(4)):
            p = tuple(positions[i] for i in perm)
            x = tuple((bits >> i) & 1 for i in perm)
            mask = 0
            for k, (i, j) in enumerate(EDGES):
                gap = abs(p[i] - p[j])
                distance = min(gap, 40 - gap)
                assert distance != 4
                mask |= (distance < 4 or x[i] != x[j]) << k
            if perm == tuple(range(4)):
                assert mask == trace
            lookup[mask] = (trace, p, x)
    assert set(lookup) == set(range(64))
    return lookup


def partners(order, x):
    m = len(order)
    y = [-1] * (2 * m)
    for i, j in zip(order, order[1:] + order[:1]):
        a, b = 2 * i + 1 - x[i], 2 * j + x[j]
        y[a], y[b] = b, a
    return y


def switch_profile(y, i, j):
    # Opposite labels in distinct pairs are joined by the switch.
    overrides = {2*i: 2*j+1, 2*i+1: 2*j, 2*j: 2*i+1, 2*j+1: 2*i}
    seen = set()
    sizes = []
    for v in range(len(y)):
        if v in seen:
            continue
        size = 0
        while v not in seen:
            w = overrides.get(v, v ^ 1)
            seen.update((v, w))
            size += 2
            v = y[w]
        sizes.append(size)
    return sorted(sizes)


def check_fixed():
    cases = 0
    for m in range(4, 10):
        order = list(range(m))
        for x in product(range(2), repeat=m):
            y = partners(order, x)
            for i, j in combinations(order, 2):
                expected = [2*m] if x[i] != x[j] else sorted((2*(j-i), 2*(m-j+i)))
                assert switch_profile(y, i, j) == expected
                cases += 1
    return cases


def check_packing(m, masks, lookup):
    groups = {}
    x = [0] * m
    points = [Fraction(0)] * m
    for block, mask in enumerate(masks):
        kind, p, bits = lookup[mask]
        groups.setdefault(kind, []).append((block, p))
        x[4*block:4*block+4] = bits
    for copies in groups.values():
        for k, (block, p) in enumerate(copies):
            for vertex, position in enumerate(p):
                points[4*block + vertex] = (Fraction(position, 40) + Fraction(k, len(copies))) % 1
    order = sorted(range(m), key=points.__getitem__)
    y = partners(order, x)
    ranks = {v: k for k, v in enumerate(order)}
    for block, mask in enumerate(masks):
        for k, (i, j) in enumerate(EDGES):
            i, j = 4*block+i, 4*block+j
            gap = abs(ranks[i] - ranks[j])
            giant = x[i] != x[j] or 10*min(gap, m-gap) < m
            assert giant == bool((mask >> k) & 1)
            if block < 8 or block == len(masks) - 1:
                profile = switch_profile(y, i, j)
                assert (10*max(profile) > 18*m) == giant
    return 6 * len(masks)


if __name__ == "__main__":
    lookup = template_lookup()
    print(f"Verified {check_fixed():,} explicit matching overlays and all {len(lookup)} K4 masks.")
    rng = Random(286057)
    count = 0
    for m in (4000, 4003):
        for masks in ([0] * (m//4), [63] * (m//4), [rng.randrange(64) for _ in range(m//4)]):
            count += check_packing(m, masks, lookup)
    print(f"Verified {count:,} giant tests in packed matching overlays.")
