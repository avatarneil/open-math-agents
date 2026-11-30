#!/usr/bin/env python3
"""Recompute all three profiles for marked constructor outputs and check caps."""

from fractions import Fraction
from math import comb

from HelfgottRelativeLawFactorization import build, partitions, to_matchings


def overlay_profile(first, second, size):
    adjacency = {}
    for matching in (first, second):
        vertices = [vertex for edge in matching for vertex in edge]
        assert len(vertices) == len(set(vertices)) == 2 * size
        for left, right in matching:
            adjacency.setdefault(left, set()).add(right)
            adjacency.setdefault(right, set()).add(left)
    assert len(adjacency) == 2 * size

    components = {}
    for vertex in adjacency:
        if vertex in components:
            continue
        pending = [vertex]
        components[vertex] = vertex
        while pending:
            for neighbor in adjacency[pending.pop()]:
                if neighbor in components:
                    continue
                components[neighbor] = vertex
                pending.append(neighbor)

    counts = {}
    for root in components.values():
        counts[root] = counts.get(root, 0) + 1
    assert all(count % 2 == 0 for count in counts.values())
    return tuple(sorted((count // 2 for count in counts.values()), reverse=True))


def check_marked(size, p, q, s, t):
    realization, point = build(p, q, s, t)
    reference, first, second = to_matchings(realization)
    assert overlay_profile(reference, first, size) == p
    assert overlay_profile(reference, second, size) == q
    assert overlay_profile(first, second, size) == (size,)
    assert realization.adjacency(point) == (s, t)


def main():
    marked = 0
    for size in range(1, 12):
        profiles = list(partitions(size))
        for p in profiles:
            for q in profiles:
                if len(p) + len(q) > size + 1:
                    continue
                for s in set(p):
                    for t in set(q):
                        if size == 1 or (s, t) != (1, 1):
                            check_marked(size, p, q, s, t)
                            marked += 1
        for length in range(1, size + 1):
            actual = min(
                comb(p.count(1), 2) for p in profiles if len(p) >= length
            )
            assert actual == comb(max(0, 2 * length - size), 2)
    check_marked(106, (54,) + (1,) * 52, (53,) + (1,) * 53, 54, 53)
    check_marked(106, (2,) * 53, (53,) + (1,) * 53, 2, 53)
    assert Fraction(17 * comb(106, 2), 16 * 211 * 209) == Fraction(94605, 705584)
    print(f"{marked} marked realizations through m=11, two m=106 boundary cases, and exact caps passed")


if __name__ == "__main__":
    main()
