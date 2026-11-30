"""Exact small-graph checks for the quadratic component-count statistic."""

from fractions import Fraction
from itertools import permutations
from math import factorial, lcm, perm


def check(old_sizes, fresh_sizes):
    n = sum(old_sizes)
    assert sum(fresh_sizes) == n
    blocks = [i for i, size in enumerate(old_sizes) for _ in range(size)]
    successor = []
    for size in fresh_sizes:
        start = len(successor)
        successor.extend([start + (j + 1) % size for j in range(size)])
    pairs = [(a, b) for a in range(len(old_sizes)) for b in range(len(old_sizes))]
    scale = lcm(*(old_sizes[a] * old_sizes[b] for a, b in pairs))
    weights = [scale // (old_sizes[a] * old_sizes[b]) for a, b in pairs]
    totals = {}
    for image in permutations(range(n)):
        entries = dict.fromkeys(pairs, 0)
        for v, w in enumerate(successor):
            entries[blocks[image[v]], blocks[image[w]]] += 1
        value = sum(weight * entries[pair] ** 2 for weight, pair in zip(weights, pairs))
        remaining = set(range(len(old_sizes)))
        count = 0
        while remaining:
            stack = [remaining.pop()]
            count += 1
            while stack:
                v = stack.pop()
                adjacent = {w for w in remaining if entries[v, w] or entries[w, v]}
                remaining -= adjacent
                stack.extend(adjacent)
        assert value >= count * scale
        totals[image] = value

    # Compute the uniform mean independently by the four possible arc-pair types.
    reverse_count = sum(successor[w] == v for v, w in enumerate(successor))
    adjacent_count = 2 * (n - reverse_count)
    disjoint_count = n**2 - n - reverse_count - adjacent_count
    expected = Fraction()
    for a, b in pairs:
        left, right = old_sizes[a], old_sizes[b]
        two = perm(left, 2) if a == b else left * right
        four = perm(left, 4) if a == b else perm(left, 2) * perm(right, 2)
        mass = Fraction(n * two, perm(n, 2)) + Fraction(disjoint_count * four, perm(n, 4))
        if a == b:
            mass += Fraction(reverse_count * two, perm(n, 2))
            mass += Fraction(adjacent_count * perm(left, 3), perm(n, 3))
        expected += mass / (left * right)
    assert Fraction(sum(totals.values()), scale * factorial(n)) == expected
    for image, value in totals.items():
        for i in range(n):
            for j in range(i):
                swapped = list(image)
                swapped[i], swapped[j] = swapped[j], swapped[i]
                assert abs(value - totals[tuple(swapped)]) <= 16 * scale
    return len(totals)


if __name__ == "__main__":
    cases = [((2, 2, 2), (3, 3)), ((2, 4), (2, 2, 2)), ((2, 2, 3), (3, 4))]
    total = sum(check(old, fresh) for old, fresh in cases)
    print(f"Verified count, uniform mean, and every transposition for {total:,} permutations.")
