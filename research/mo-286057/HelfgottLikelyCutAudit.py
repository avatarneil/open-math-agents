"""Exact checks for the likely-cut proof. Run with Python 3."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations
from math import perm


def check_constants():
    kappa = Fraction(17, 16)
    assert 5 * kappa / 9 == Fraction(85, 144) < Fraction(3, 5)
    assert (1 - Fraction(1, 100)) ** 50 > Fraction(1, 2)
    assert (1 - Fraction(1, 64)) ** 24 >= Fraction(5, 8)
    assert 64**25 > 8 * 3**25  # ln 64 - ln 8/25 > ln 3 > 1
    assert 8 * kappa < 2**49
    assert 2 * Fraction(3, 5) ** 8 < 1
    assert 2 ** 3 < 26


def check_disjoint_arc_mean():
    labels = range(6)
    atom = (0, 1, 2, 2, 3, 3)
    sizes = Counter(atom)
    images = tuple(permutations(labels))
    source_successors = (
        (1, 0, 3, 2, 5, 4),  # 2 + 2 + 2
        (1, 0, 3, 4, 5, 2),  # 2 + 4
        (1, 2, 0, 4, 5, 3),  # 3 + 3
        (1, 2, 3, 4, 5, 0),  # 6
    )
    for successor in source_successors:
        lists = [
            (left, right) for left, right in permutations(labels, 2)
            if len({left, successor[left], right, successor[right]}) == 4
        ]
        totals = Counter()
        for image in images:
            classes = [(atom[image[v]], atom[image[successor[v]]]) for v in labels]
            totals.update(classes[left] for left, right in lists
                          if classes[left] == classes[right])
        for head, tail in permutations(sizes, 2):
            expected = len(lists) * perm(sizes[head], 2) * perm(sizes[tail], 2)
            assert Fraction(totals[head, tail], len(images)) == Fraction(expected, perm(6, 4))
        assert all(totals[index, index] == 0 for index in sizes)


def check_tree_localization():
    # The length-four analog has two old departures per half.
    old = (0, 0, 1, 1, 1, 1)
    labels = range(6)

    @cache
    def check(right):
        incidence = [
            tuple(tuple(edge for edge in labels if side[edge] == block)
                  for block in range(max(side) + 1))
            for side in (old, right)
        ]
        position = (old, right)

        def paths(block, side=0, word=(), weight=Fraction(1)):
            if len(word) == 4:
                yield block, word, weight
                return
            choices = [edge for edge in incidence[side][block] if not word or edge != word[-1]]
            for edge in choices:
                yield from paths(position[1 - side][edge], 1 - side,
                                 word + (edge,), weight / len(choices))

        for root in range(2):
            words = tuple(paths(root))
            assert sum(weight for _, _, weight in words) == 1
            tree_weight = Fraction(0)
            for endpoint, word, forward in words:
                if len(set(word)) < 4:
                    continue
                backward, = (
                    weight for end, reverse, weight in paths(endpoint)
                    if end == root and reverse == word[::-1]
                )
                assert backward <= Fraction(1, 2)
                tree_weight += forward * backward
            assert tree_weight <= Fraction(1, 2)

    for partition in ((0, 0, 1, 1, 2, 2), (0, 0, 1, 1, 1, 1), (0, 0, 0, 1, 1, 1)):
        for assignment in set(permutations(partition)):
            check(assignment)
    assert check.cache_info().currsize == 125


def check_retained_signatures():
    labels = range(6)
    cuts = [set(side) for side in combinations(labels, 2)]
    for family in combinations(cuts, 4):
        signatures = Counter(tuple(v in side for side in family) for v in labels)
        retained = [signature for signature, count in signatures.items() if count >= 2]
        dropped = 6 - sum(signatures[signature] for signature in retained)
        columns = [tuple(signature[index] for signature in retained) for index in range(4)]
        for first, second in combinations(range(4), 2):
            if len(family[first] ^ family[second]) > dropped:
                assert columns[first] != columns[second]


if __name__ == "__main__":
    check_constants()
    check_disjoint_arc_mean()
    check_tree_localization()
    check_retained_signatures()
    print("Exact checks passed for constants, arc means, localization, and retained signatures.")
