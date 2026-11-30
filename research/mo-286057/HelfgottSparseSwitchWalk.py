"""Finite checks for the matching switch walk, using only the standard library."""
from collections import Counter
from itertools import combinations
from math import comb, log


def matchings(labels):
    if not labels:
        yield ()
        return
    first, *tail = labels
    for i, partner in enumerate(tail):
        for rest in matchings(tail[:i] + tail[i + 1 :]):
            yield ((first, partner), *rest)


def blocks(red, blue):
    red_partner = {u: v for a, b in red for u, v in ((a, b), (b, a))}
    token = {u: i for i, edge in enumerate(blue) for u in edge}
    remaining = set(range(len(blue)))
    result = []
    while remaining:
        component = {remaining.pop()}
        pending = list(component)
        while pending:
            i = pending.pop()
            for u in blue[i]:
                j = token[red_partner[u]]
                if j in remaining:
                    remaining.remove(j)
                    component.add(j)
                    pending.append(j)
        result.append(frozenset(component))
    return result


def walk_step(blue, u, v):
    def transpose(x):
        if x == u:
            return v
        if x == v:
            return u
        return x

    return tuple((transpose(a), transpose(b)) for a, b in blue)


def audit_transitions(m):
    labels = list(range(2 * m))
    blue = tuple((i, i + 1) for i in range(0, 2 * m, 2))
    profiles = set()
    for red in matchings(labels):
        before = blocks(red, blue)
        counts = Counter()
        position = {token: block for block in before for token in block}
        for u, v in combinations(labels, 2):
            first, second = position[u // 2], position[v // 2]
            after = blocks(red, walk_step(blue, u, v))
            if first != second:
                assert set(after) == (set(before) - {first, second}) | {first | second}
            elif u // 2 != v // 2:
                changed = set(after) - (set(before) - {first})
                sizes = tuple(sorted(map(len, changed)))
                assert frozenset().union(*changed) == first
                counts[first, sizes] += 1
            else:
                assert set(after) == set(before)
        for block in before:
            k = len(block)
            assert counts[block, (k,)] == k * (k - 1)
            for j in range(1, k // 2 + 1):
                assert counts[block, (j, k - j)] == (2 * k if 2 * j < k else k)
        profiles.add(tuple(sorted(map(len, before))))
    print(f"Exhaustive split and merge checks: m={m}, {len(profiles)} profiles")


def audit_occupancy(m, width):
    groups = [set(range(i, i + width)) for i in range(0, m, width)]
    for size in range(m + 1):
        subsets = list(map(set, combinations(range(m), size)))
        total_missed = sum(sum(not (group & subset) for group in groups) for subset in subsets)
        assert total_missed == len(groups) * comb(m - width, size)
    print(f"Exhaustive occupancy check: {len(groups)} blocks of {width}")


if __name__ == "__main__":
    for size in range(1, 6):
        audit_transitions(size)
    audit_occupancy(12, 3)
    print(f"Adaptive walk:         {0.9 / 51:.12f}")
    print(f"Sparse list lower:     {(1 - 0.1 ** (1 / 51)) / 2:.12f}")
    print(f"Independent walk:      {log(10) / (2 * 51 * 0.9):.12f}")
