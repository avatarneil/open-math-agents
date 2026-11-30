#!/usr/bin/env python3
"""Exact shared-pin marginal and coupling checks for k=3, m=6."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, perm, prod


def edge(a, b):
    return tuple(sorted((a, b)))


def matchings(vertices):
    if not vertices:
        yield ()
        return
    a, *rest = vertices
    for b in rest:
        for completion in matchings([v for v in rest if v != b]):
            yield ((a, b),) + completion


def check_frames(k):
    x, a, b, c, d = range(5)
    chain = tuple(range(5, 2 * k + 1))
    left = (x, b, a, *chain, d, c)
    right = (x, b, d, *reversed(chain), a, c)

    def pins(frame, color):
        return {edge(frame[i], frame[i + 1]) for i in range(color, 2 * k, 2)}

    assert set(left) == set(right) == set(range(2 * k + 1))
    assert len(set(left)) == len(left) == len(right)
    assert left[0] == right[0] == x and left[-1] == right[-1] == c
    assert pins(left, 0) == pins(right, 0)
    assert pins(left, 1) - pins(right, 1) == {edge(a, b), edge(c, d)}
    assert pins(right, 1) - pins(left, 1) == {edge(a, c), edge(b, d)}
    n = 2 * (k + 3)
    denominator = prod(range(n - 1, n - 2 * k, -2))
    assert Fraction(perm(n, 2 * k + 1), n * denominator**2) == prod(
        Fraction(n - 2 * i, n - 2 * i + 1) for i in range(1, k + 1)
    )


def check_natural_marginal():
    # Given the matching, relabeling reduces every case to this one.
    matching = tuple((2 * i, 2 * i + 1) for i in range(6))
    counts = Counter()
    for first, second, retained in permutations(matching, 3):
        outside = set(matching) - {first, second, retained}
        for fresh in combinations(sorted(outside), 2):
            pins = frozenset((retained, *fresh))
            for mark in first:
                counts[pins, mark] += 1
    expected = {
        (frozenset(pins), mark): 6
        for pins in combinations(matching, 3)
        for pair in set(matching) - set(pins)
        for mark in pair
    }
    assert counts == expected
    return len(counts), next(iter(counts.values()))


def check_coupling():
    # Fix original pins by relabeling. All residual completions occur
    # under any full-support law, even when their weights differ.
    retained = (4, 5)
    completions = tuple(map(set, matchings(range(6, 12))))
    pair_count = 0
    for left, right in product(completions, repeat=2):
        pair_count += 1
        mapping = {pair: pair for pair in left & right}
        moved = len(left - right)
        mapping.update(zip(sorted(left - right), sorted(right - left)))
        left_samples = list(combinations(sorted(left), 2))
        right_samples = [frozenset(mapping[pair] for pair in sample)
                         for sample in left_samples]
        assert Counter(right_samples) == Counter(
            map(frozenset, combinations(sorted(right), 2))
        )
        mismatches = sum(
            frozenset((retained, *sample)) != frozenset((retained, *image))
            for sample, image in zip(left_samples, right_samples)
        )
        assert mismatches == comb(3, 2) - comb(3 - moved, 2)
        assert Fraction(mismatches, len(left_samples)) <= 2 * Fraction(moved, 3)
    return pair_count


if __name__ == "__main__":
    for k in (2, 3, 4, 50):
        check_frames(k)
    outcomes, multiplicity = check_natural_marginal()
    pairs = check_coupling()
    old_denominator = 2 + 2 * 3 * Fraction(6 - 3, 6 - 2)
    assert old_denominator == Fraction(13, 2) > 6
    print(f"k=3, m=6: {outcomes} natural (R,a) outcomes, {multiplicity} choices each.")
    print(f"Checked both sample marginals and mismatch bound for {pairs} residual completion pairs.")
    print(f"Denominators: previous {old_denominator}, two fresh edges 6.")
    print("Checked blue-first/red-last frames and s for k=2, 3, 4, 50.")
