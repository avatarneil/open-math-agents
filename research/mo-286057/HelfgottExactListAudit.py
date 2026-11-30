"""Exhaustive, rational checks for the four-tuple likely-cut argument."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import perm


def partitions(size):
    """Yield set partitions as restricted growth strings."""
    if size == 1:
        yield (0,)
        return
    for prefix in partitions(size - 1):
        for block in range(max(prefix) + 2):
            yield (*prefix, block)


def conjugate(successor, labels):
    result = [0] * len(labels)
    for source, target in enumerate(successor):
        result[labels[source]] = labels[target]
    return tuple(result)


def statistic(successor, atoms):
    sizes = Counter(atoms)
    arcs = Counter((atoms[u], atoms[v]) for u, v in enumerate(successor))
    weight = sum(
        Fraction(number**2, sizes[a] * sizes[b]) for (a, b), number in arcs.items()
    )
    joined = list(range(len(sizes)))
    for a, b in arcs:
        left, right = joined[a], joined[b]
        joined = [left if label == right else label for label in joined]
    return weight, len(set(joined))


def pattern_mean(successor, atoms):
    """Compute the uniform expectation by ordered source-arc collision types."""
    n = len(atoms)
    sizes = Counter(atoms)
    distinct, adjacent, reversed_arcs, identical = 0, 0, 0, 0
    for u, v in enumerate(successor):
        for x, y in enumerate(successor):
            if u == x:
                identical += 1
            elif u == y and v == x:
                reversed_arcs += 1
            elif u == y or v == x:
                adjacent += 1
            else:
                distinct += 1

    # Count target label assignments independently of the source patterns.
    diagonal = Fraction()
    for a, b in product(sizes, repeat=2):
        denominator = sizes[a] * sizes[b]
        choices = denominator if a != b else sizes[a] * (sizes[a] - 1)
        diagonal += Fraction(choices, denominator)
    reverse = sum(Fraction(s - 1, s) for s in sizes.values())
    chain = sum(Fraction(perm(s, 3), s**2) for s in sizes.values())
    disjoint = sum(
        Fraction(perm(sizes[a], 4) if a == b else perm(sizes[a], 2) * perm(sizes[b], 2),
                 sizes[a] * sizes[b])
        for a, b in product(sizes, repeat=2)
    )
    return (
        identical * diagonal / perm(n, 2)
        + reversed_arcs * reverse / perm(n, 2)
        + adjacent * chain / perm(n, 3)
        + distinct * disjoint / perm(n, 4)
    )


def uniform_checks():
    n = 6
    relabelings = tuple(permutations(range(n)))
    profiles = (
        (1, 0, 3, 2, 5, 4), (1, 2, 0, 4, 5, 3),
        (1, 0, 3, 4, 5, 2), (1, 2, 3, 4, 5, 0),
    )
    checked = 0
    for successor in profiles:
        outcomes = Counter(conjugate(successor, labels) for labels in relabelings)
        for atoms in partitions(n):
            total = Fraction()
            for outcome, count in outcomes.items():
                weight, components = statistic(outcome, atoms)
                assert weight >= components
                total += count * weight
            dimension = len(set(atoms))
            bound = (
                Fraction(n * n, (n - 2) * (n - 3))
                + Fraction(2 * n, (n - 1) * (n - 2))
                + Fraction(dimension**2 + dimension, n - 1)
            )
            assert total / len(relabelings) == pattern_mean(successor, atoms) <= bound
            checked += 1
    return checked


def closes(successor, mask):
    return all((mask >> u & 1) == (mask >> v & 1) for u, v in enumerate(successor))


def two_cycles_for_cut(n, mask):
    """Make one cycle on each side of a cut."""
    successor = [0] * n
    for bit in (0, 1):
        side = [u for u in range(n) if (mask >> u & 1) == bit]
        for u, v in zip(side, side[1:] + side[:1]):
            successor[u] = v
    return tuple(successor)


def cut_family_checks():
    n = 4
    cuts = range(1, 2 ** (n - 1))
    successors = [p for p in permutations(range(n)) if all(u != v for u, v in enumerate(p))]
    checked = 0
    for length in range(1, len(cuts) + 1):
        height = length.bit_length()
        inverse_slope = Fraction(length, height)
        if height > 1:
            inverse_slope = max(inverse_slope, Fraction(2 ** (height - 1) - 1, height - 1))
        for family in combinations(cuts, length):
            signatures = [tuple(mask >> u & 1 for mask in family) for u in range(n)]
            index = {signature: i for i, signature in enumerate(sorted(set(signatures)))}
            atoms = tuple(index[signature] for signature in signatures)
            for successor in successors:
                r = sum(closes(successor, mask) for mask in family)
                weight, components = statistic(successor, atoms)
                assert r <= 2 ** (components - 1) - 1
                assert r <= inverse_slope * (weight - 1)
                checked += 1
    return checked


def affine_checks():
    n = 8
    linear_maps = []
    for a, b, c in product(range(1, n), repeat=3):
        images = (0, a, b, a ^ b, c, a ^ c, b ^ c, a ^ b ^ c)
        if len(set(images)) == n:
            linear_maps.append(images)
    relabelings = [tuple(v ^ offset for v in linear) for linear in linear_maps for offset in range(n)]
    tuples = list(permutations(range(n), 3))
    for sources in tuples:
        counts = Counter(tuple(labels[i] for i in sources) for labels in relabelings)
        assert len(counts) == len(tuples)
        assert set(counts.values()) == {len(relabelings) // len(tuples)}
    four_ratios = set()
    for sources in ((0, 1, 2, 3), (0, 1, 2, 4)):
        images = {tuple(labels[i] for i in sources) for labels in relabelings}
        four_ratios.add(Fraction(perm(n, 4), len(images)))
    assert max(four_ratios) == n - 3

    base = tuple(u ^ 1 for u in range(n))
    outcomes = Counter(conjugate(base, labels) for labels in relabelings)
    assert outcomes == {tuple(u ^ shift for u in range(n)): n * len(linear_maps) // (n - 1)
                        for shift in range(1, n)}
    hyperplanes = [sum(1 << u for u in range(n) if bin(u & normal).count("1") % 2 == 0)
                   for normal in range(1, n)]
    old = [two_cycles_for_cut(n, mask) for mask in hyperplanes]
    products = []
    for mask in hyperplanes:
        old_mass = Fraction(sum(closes(s, mask) for s in old), len(old))
        final_mass = Fraction(sum(count for s, count in outcomes.items() if closes(s, mask)),
                              len(relabelings))
        products.append(old_mass * final_mass)
    common = Fraction(
        sum(count for o in old for s, count in outcomes.items()
            if any(closes(o, mask) and closes(s, mask) for mask in hyperplanes)),
        len(old) * len(relabelings),
    )
    assert max(products) == Fraction(3, 49)
    assert common == Fraction(3, 7)
    return len(relabelings), max(four_ratios), max(products), common


if __name__ == "__main__":
    print(f"Uniform checks across partition and cycle profiles: {uniform_checks()}")
    print(f"Cut-family and successor checks: {cut_family_checks()}")
    group_size, cap, max_product, probability = affine_checks()
    print(f"Affine relabelings: {group_size}, four-tuple cap: {cap}")
    print(f"Largest fixed-cut product: {max_product}, common-cut probability: {probability}")
