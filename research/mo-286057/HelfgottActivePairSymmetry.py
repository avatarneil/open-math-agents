"""Exact constants and small full-overlay tests for partial pair symmetry."""
from fractions import Fraction
from itertools import permutations, product
from collections import Counter


def matchings(labels):
    if not labels:
        yield ()
        return
    head, *tail = labels
    for i, other in enumerate(tail):
        for rest in matchings(tail[:i] + tail[i + 1:]):
            yield ((head, other),) + rest


def partition(n, edges):
    parent = list(range(n))

    def find(i):
        while i != parent[i]:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    for i, j in edges:
        parent[find(i)] = find(j)
    return tuple(find(i) for i in range(n))


def active_orbit(matching, n, s):
    orbit = set()
    for order in permutations(range(s)):
        for flips in product(range(2), repeat=s):
            label = [2 * order[i] + (p ^ flips[i])
                     for i in range(s) for p in range(2)]
            label.extend(range(2 * s, n))
            orbit.add(tuple(sorted(tuple(sorted((label[u], label[v])))
                                   for u, v in matching)))
    return orbit


def check_overlay(n, s):
    active = 2 * s
    all_matchings = list(matchings(list(range(n))))
    orbits = [active_orbit(a, n, s) for a in all_matchings]
    # Copy each active blue port to n+i. Exterior labels stay shared.
    blue = lambda i: n + i if i < active else i
    sides = tuple((i, i + 1) for i in range(0, active, 2))
    sides += tuple((n + i, n + i + 1) for i in range(0, active, 2))
    for b in all_matchings:
        split_b = tuple((blue(i), blue(j)) for i, j in b)
        realized = {}
        for a in all_matchings:
            joined = partition(n, a + b)
            roots = set(joined[:active])
            realized[a] = (len(roots), sum(x in roots for x in joined))
        for a, orbit in zip(all_matchings, orbits):
            boundary = partition(n + active, a + split_b + sides)
            components = set(boundary[:active] + boundary[n:])
            c = len(components)
            untouched = sum(x not in components for x in boundary[active:n])
            possible = [realized[x] for x in orbit]
            assert min(count for count, _ in possible) == max(1, c - s)
            assert all(mass == n - untouched for _, mass in possible)
    return len(all_matchings) ** 2


def check_fixed_extra_vertex(n):
    """Uniform relabeling of n real labels gives all augmented matchings equally."""
    matching = tuple((i, i + 1) for i in range(0, n + 1, 2))
    counts = Counter()
    for real_labels in permutations(range(n)):
        labels = real_labels + (n,)
        result = tuple(sorted(tuple(sorted((labels[a], labels[b]))) for a, b in matching))
        counts[result] += 1
    assert set(counts) == set(matchings(list(range(n + 1))))
    assert len(set(counts.values())) == 1


if __name__ == "__main__":
    q, cap = Fraction(97, 100), Fraction(17, 16)
    failure = cap**2 * (10 * q**101 + 3 * q**100 + q**98 + 98 * (1 - q) * q**97)
    assert failure < Fraction(911747, 1000000)
    finite = failure + 14 * cap**2 * Fraction(50000, 10000000)
    assert finite < Fraction(991, 1000)
    print("N >= 10,000,000 orbit-success lower bound:", float(1 - finite))
    for n, s in [(4, 1), (6, 1), (6, 2), (8, 1), (8, 2), (8, 3)]:
        print(f"N={n}, |S|={2*s}: {check_overlay(n, s)} labeled pairs passed")
    for n in (3, 5, 7):
        check_fixed_extra_vertex(n)
    for n in range(1, 40, 2):
        assert 9 * (n + 1) // 10 >= 9 * n // 10 + 1
    print("Odd-order fixed-extra-vertex and strict rounding checks passed")
