"""Exact small-model checks for the matching pin and completion kernels."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb


def perfect_matchings(labels):
    if not labels:
        yield frozenset()
        return
    first, *rest = labels
    for mate in rest:
        remaining = [label for label in rest if label != mate]
        for matching in perfect_matchings(remaining):
            yield matching | {(first, mate)}


def one_edge_designs():
    # Each support is a 1-factorization of K_8. The second is a relabeling.
    first = frozenset(
        frozenset({frozenset((7, center))} |
                  {frozenset(((center + step) % 7, (center - step) % 7))
                   for step in (1, 2, 3)})
        for center in range(7)
    )
    for relabel in permutations(range(8)):
        second = frozenset(
            frozenset(frozenset(relabel[label] for label in edge) for edge in matching)
            for matching in first
        )
        if first.isdisjoint(second):
            return first, second
    raise AssertionError("Expected two disjoint 1-factorizations")


def pin_and_complete(law, uniform_space, edge_count):
    fibers = defaultdict(list)
    for matching in uniform_space:
        for pins in combinations(matching, edge_count):
            fibers[frozenset(pins)].append(matching)

    pin_count = comb(len(uniform_space[0]), edge_count)
    joint = defaultdict(Fraction)
    lifted = defaultdict(Fraction)
    redraw = defaultdict(Fraction)
    for pins, fiber in fibers.items():
        pin_mass = sum(law.get(matching, 0) for matching in fiber)
        if not pin_mass:
            continue
        for matching in fiber:
            original_mass = law.get(matching, 0)
            for completion in fiber:
                joint[matching, completion] += (
                    Fraction(original_mass, len(fiber))
                    / pin_count
                )
                redraw[matching, completion] += (
                    original_mass * law.get(completion, 0) / pin_mass
                    / pin_count
                )
            lifted[matching] += Fraction(pin_mass, len(fiber)) / pin_count
    for matching in uniform_space:
        assert lifted[matching] == sum(joint[start, matching] for start in uniform_space)
        assert sum(redraw[start, matching] for start in uniform_space) == law.get(matching, 0)
        assert sum(joint[matching, end] for end in uniform_space) == law.get(matching, 0)
    return fibers, lifted, redraw


def main():
    space = tuple(
        frozenset(map(frozenset, matching))
        for matching in perfect_matchings(list(range(8)))
    )
    assert len(set(space)) == len(space) == 105
    first, second = one_edge_designs()
    assert first.isdisjoint(second)
    for support in (first, second):
        law = dict.fromkeys(support, Fraction(1, 7))
        fibers, lifted, redraw = pin_and_complete(law, space, edge_count=1)
        assert all(len(support.intersection(fiber)) == 1 for fiber in fibers.values())
        assert all(value == Fraction(1, 105) for value in lifted.values())
        assert all(redraw[x, y] == 0 for x, y in product(space, repeat=2) if x != y)
        # Equal pin distributions, disjoint possible destinations in every pin fiber.
        assert all(sum(law.get(x, 0) for x in fiber) == Fraction(1, 7)
                   for fiber in fibers.values())
    print("Two disjoint exact one-edge designs. Completion is uniform and original redraw is identity.")


if __name__ == "__main__":
    main()
