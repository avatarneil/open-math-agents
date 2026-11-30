#!/usr/bin/env python3
"""Exact finite checks for the single-discrepancy parity comparison."""

from collections import Counter
from itertools import combinations, product


def matchings(labels):
    if not labels:
        yield ()
        return
    first, *rest = labels
    for partner in rest:
        remaining = tuple(v for v in rest if v != partner)
        for tail in matchings(remaining):
            yield ((first, partner),) + tail


def components(edges, vertices):
    neighbors = {v: set() for v in vertices}
    for x, y in edges:
        neighbors[x].add(y)
        neighbors[y].add(x)
    unseen = set(vertices)
    while unseen:
        pending = {unseen.pop()}
        component = set()
        while pending:
            v = pending.pop()
            component.add(v)
            fresh = neighbors[v] & unseen
            unseen -= fresh
            pending |= fresh
        yield component


def check_lift():
    checked = 0
    for m in (2, 4, 6, 8):
        labels = tuple(range(m))
        fake, red_real, blue_real = m - 1, m - 1, m
        seen = list(matchings(labels))
        for red, blue in product(seen, repeat=2):
            blue_lift = tuple(
                tuple(blue_real if v == fake else v for v in edge) for edge in blue
            )
            actual = list(components(red + blue_lift, range(m + 1)))
            for cycle in components(red + blue, labels):
                if fake in cycle:
                    target = (cycle - {fake}) | {red_real, blue_real}
                else:
                    target = cycle
                assert any(target <= component for component in actual)
            checked += 1
    return checked


def check_uniform_projection():
    # A fixed deleted label belongs to the 5-block of a (2,5) partition.
    retained = tuple(range(6))
    deleted = 6
    counts = Counter()
    for pair in combinations(retained, 2):
        odd_block = {deleted} | (set(retained) - set(pair))
        rest = tuple(sorted(odd_block - {deleted}))
        for refinement in matchings(rest):
            counts[tuple(sorted((pair,) + refinement))] += 1
    assert set(counts) == set(matchings(retained))
    assert set(counts.values()) == {3}
    return len(counts)


def two_paths(length):
    red, blue = [], []
    for start in (0, length):
        stop = start + length
        red.append(tuple(range(start, start + 3)))
        red.extend((i, i + 1) for i in range(start + 3, stop, 2))
        blue.extend((i, i + 1) for i in range(start, stop - 3, 2))
        blue.append(tuple(range(stop - 3, stop)))
    return red, blue


def mask(labels):
    return sum(1 << v for v in labels)


def cardinality(bits):
    return bin(bits).count("1")


def parity_obstruction(length):
    red, blue = two_paths(length)
    masks = [tuple(map(mask, blocks)) for blocks in (red, blue)]
    edges = tuple((a, b) for block in red + blue for a, b in zip(block, block[1:]))
    assert sorted(map(len, components(edges, range(2 * length)))) == [length, length]
    minimum_shared = minimum_with_extra = 2 * length
    for deleted in range(1 << (2 * length)):
        wrong = [
            [block for block in color if cardinality(block & ~deleted) % 2]
            for color in masks
        ]
        size = cardinality(deleted)
        if all(not color for color in wrong):
            minimum_shared = min(minimum_shared, size)
        if all(len(color) == 1 for color in wrong):
            # Each odd retained block contains an available extra label.
            minimum_with_extra = min(minimum_with_extra, size)
    assert minimum_shared == 2 * (length - 4)
    assert minimum_with_extra == length - 4
    return minimum_shared, minimum_with_extra


if __name__ == "__main__":
    print(f"Checked the component lift on {check_lift():,} ordered matching pairs")
    print(f"Checked equal pairing fibers on all {check_uniform_projection()} matchings")
    for length in (7, 9):
        shared, extra = parity_obstruction(length)
        print(f"L={length}: exact minima {shared} shared and {extra} with extra labels")
