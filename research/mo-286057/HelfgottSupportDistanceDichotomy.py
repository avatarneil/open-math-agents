"""Finite checks for the deletion-ball comparison, using integer weights."""

from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb
from random import Random


@lru_cache(None)
def matchings(labels):
    if not labels:
        return (frozenset(),)
    first, *rest = labels
    return tuple(
        matching | {(first, partner)}
        for partner in rest
        for matching in matchings(tuple(label for label in rest if label != partner))
    )


def widths_by_edge(anchor, partner):
    mates = [dict(matching | {(y, x) for x, y in matching})
             for matching in (anchor, partner)]
    remaining = set(mates[0])
    components = []
    while remaining:
        stack = [remaining.pop()]
        vertices = set(stack)
        while stack:
            vertex = stack.pop()
            for mate in (mapping[vertex] for mapping in mates):
                if mate in remaining:
                    vertices.add(mate)
                    remaining.remove(mate)
                    stack.append(mate)
        components.append(frozenset(edge for edge in anchor if edge[0] in vertices))
    return components


def collision_count_bound(m, radius, width, derangements):
    return (m * (width - 1) // 2) * sum(
        comb(m - 2, k - 2) * derangements[k] for k in range(2, radius + 1)
    )


def main():
    m = 4
    space = matchings(tuple(range(2 * m)))
    partner = space[0]
    components = {anchor: widths_by_edge(anchor, partner) for anchor in space}
    potential = {anchor: sum(len(part) ** 2 for part in parts)
                 for anchor, parts in components.items()}
    width = {anchor: max(map(len, parts)) for anchor, parts in components.items()}
    derangements = {}
    for k in range(2, m + 1):
        subspace = matchings(tuple(range(2 * k)))
        baseline = subspace[0]
        derangements[k] = sum(not (point & baseline) for point in subspace)

    distance = {}
    collision = {}
    merge_checks = 0
    for anchor in space:
        for neighbor in space:
            marks = anchor - neighbor
            distance[anchor, neighbor] = len(marks)
            collision[anchor, neighbor] = any(
                len(marks & component) >= 2 for component in components[anchor]
            )
            if marks and not collision[anchor, neighbor]:
                assert potential[neighbor] > potential[anchor]
                merge_checks += 1
        counts = Counter(distance[anchor, neighbor] for neighbor in space)
        for k in range(2, m + 1):
            assert counts[k] == comb(m, k) * derangements[k]
        for radius in range(2, m + 1):
            assert sum(collision[anchor, neighbor] for neighbor in space
                       if distance[anchor, neighbor] <= radius) <= (
                collision_count_bound(m, radius, width[anchor], derangements)
            )

    rng = Random(286057)
    for trial in range(40):
        support = space if trial == 0 else rng.sample(space, rng.randrange(2, 55))
        weights = {anchor: rng.randrange(1, 8) for anchor in support}
        total, atom = sum(weights.values()), max(weights.values())
        for radius in range(2, m + 1):
            ball = {anchor: sum(weights[neighbor] for neighbor in support
                                if 0 < distance[anchor, neighbor] <= radius)
                    for anchor in support}
            close = sum(weights[anchor] * ball[anchor] for anchor in support)
            for cap in range(1, m + 1):
                wide_mass = sum(weights[anchor] * ball[anchor] for anchor in support
                                if width[anchor] > cap)
                bound = collision_count_bound(m, radius, cap, derangements)
                # Clear denominators of q/2 <= E[wide * ball] + a*bound.
                assert close <= 2 * (wide_mass + atom * bound * total)

    # Test the restricted-pool count for a complete internal family.
    h = 3
    outside = frozenset({(6, 7)})
    patch = tuple(anchor | outside for anchor in matchings(tuple(range(2 * h))))
    for anchor in patch:
        neighbors = [other for other in patch if distance[anchor, other] == 2]
        assert len(neighbors) == 2 * comb(h, 2)
        colliding = sum(collision[anchor, other] for other in neighbors)
        assert colliding <= collision_count_bound(h, 2, width[anchor], derangements)
    assert max(width[anchor] for anchor in patch) >= 1 + (h - 1) / 2
    print(f"{merge_checks:,} clean merges checked over {len(space) ** 2:,} ordered pairs.")
    print("Sphere counts, collision counts, weighted tails, and restricted pools pass.")


if __name__ == "__main__":
    main()
