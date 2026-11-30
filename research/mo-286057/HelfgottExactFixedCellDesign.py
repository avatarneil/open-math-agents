"""Finite checks for the ambient pin space, exact restricted weights, and pair insertion."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import prod


def matchings(labels):
    if not labels:
        yield ()
        return
    x, *rest = labels
    for i, y in enumerate(rest):
        for remainder in matchings(rest[:i] + rest[i + 1:]):
            yield ((x, y),) + remainder


def overlay_profile(matching):
    """The anchor pairs consecutive labels. Profile sizes count anchor edges."""
    neighbor = {u: v for edge in matching for u, v in (edge, edge[::-1])}
    unseen = set(neighbor)
    widths = []
    while unseen:
        start = vertex = min(unseen)
        width = 0
        while True:
            unseen.remove(vertex)
            unseen.remove(vertex ^ 1)
            vertex = neighbor[vertex ^ 1]
            width += 1
            if vertex == start:
                break
        widths.append(width)
    return tuple(sorted(widths))


def ambient_diagonal():
    sample = list(matchings(list(range(6))))
    pins = list(combinations(range(6), 2))
    basis = []
    for pin in pins:
        column = [Fraction(pin in matching) for matching in sample]
        for vector, norm in basis:
            factor = sum(a*b for a, b in zip(vector, column)) / norm
            column = [a - factor*b for a, b in zip(column, vector)]
        norm = sum(a*a for a in column)
        if norm:
            basis.append((column, norm))
    diagonal = [len(sample) * sum(vector[i]**2 / norm for vector, norm in basis)
                for i in range(len(sample))]
    assert set(diagonal) == {len(basis)}
    print(f"Ambient reproducing kernel on {len(sample)} matchings: exact diagonal {len(basis)}.")


def check_pins(law, order):
    total = sum(law.values())
    assert total == 1
    singles = Counter()
    doubles = Counter()
    for matching, weight in law.items():
        for e in matching:
            singles[e] += weight
        for pin in combinations(matching, 2):
            doubles[tuple(sorted(pin))] += weight
    assert len(singles) == order * (order - 1) // 2
    assert len(doubles) == prod(range(order - 3, order + 1)) // 8
    assert set(singles.values()) == {Fraction(1, order - 1)}
    assert set(doubles.values()) == {Fraction(1, (order - 1)*(order - 3))}
    print(f"Order {order}: {len(singles)} one-edge and {len(doubles)} two-edge pins are exact.")


def capped_and_extended():
    weights = {(1, 1, 1, 1, 1, 1): Fraction(1, 396),
               (1, 1, 4): Fraction(5, 44),
               (1, 2, 3): Fraction(10, 33),
               (3, 3): Fraction(115, 198)}
    supports = {profile: [] for profile in weights}
    for matching in matchings(list(range(12))):
        profile = overlay_profile(matching)
        if profile in supports:
            supports[profile].append(matching)
    law = {matching: weights[profile] / len(family)
           for profile, family in supports.items() for matching in family}
    assert max(max(p) for p in weights) * 2 == 8
    check_pins(law, 12)

    extended = {}
    for matching, weight in law.items():
        move_weight = weight / 13
        extended[matching + ((12, 13),)] = move_weight
        for i, edge in enumerate(matching):
            remainder = matching[:i] + matching[i+1:]
            for x, y in (edge, edge[::-1]):
                result = tuple(sorted(remainder + ((x, 12), (y, 13))))
                assert result not in extended
                extended[result] = move_weight
    check_pins(extended, 14)
    assert max(max(overlay_profile(m)) for m in extended) <= 5
    print("Pair insertion extends the order-12 cap of eight labels to a cap of ten.")


if __name__ == "__main__":
    ambient_diagonal()
    capped_and_extended()
