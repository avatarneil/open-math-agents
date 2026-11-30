"""Finite checks for switch responses and matching-law compensation."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from math import comb
from random import Random


def matchings(labels):
    if not labels:
        yield ()
        return
    first, *rest = labels
    for i, partner in enumerate(rest):
        for tail in matchings(rest[:i] + rest[i + 1:]):
            yield ((first, partner),) + tail


def widths(first, second):
    neighbors = {}
    for a, b in first + second:
        neighbors.setdefault(a, []).append(b)
        neighbors.setdefault(b, []).append(a)
    unseen = set(neighbors)
    result = []
    while unseen:
        stack = [unseen.pop()]
        size = 0
        while stack:
            v = stack.pop()
            size += 1
            for w in neighbors[v]:
                if w in unseen:
                    unseen.remove(w)
                    stack.append(w)
        result.append(size // 2)
    return sorted(result)


def reference(m):
    return tuple((2*i, 2*i+1) for i in range(m))


def switch(h, i, j):
    a, b = h[i]
    c, d = h[j]
    return tuple(e for k, e in enumerate(h) if k not in (i, j)) + ((a, c), (b, d))


def cut_space_check(m):
    h = reference(m)
    pairs = list(combinations(range(m), 2))
    switches = [switch(h, *edge) for edge in pairs]
    observed = set()
    for y in matchings(list(range(2*m))):
        observed.add(tuple(widths(x, y) == [m] for x in switches))
    predicted = set()
    for mask in range(1 << (m-1)):
        cut = tuple(bool((mask >> i ^ mask >> j) & 1) for i, j in pairs)
        predicted.update((cut, tuple(not bit for bit in cut)))
    assert observed == predicted and len(observed) == 2**m
    return len(observed)


def sector_check(m, rng):
    sectors = [list(range(i, m, 5)) for i in range(5)]
    representatives = [s[0] for s in sectors]
    tree = [(representatives[i], representatives[(i+2) % 5]) for i in (0, 2, 4, 1)]
    tree.extend((v, representatives[(i+2) % 5]) for i, s in enumerate(sectors) for v in s[1:])
    assert len(tree) == m - 1
    h = reference(m)
    for _ in range(12):
        for sector in sectors:
            rng.shuffle(sector)
        signs = [rng.randrange(2) for _ in h]
        order = sum(sectors, [])
        y = tuple((2*i+1-signs[i], 2*j+signs[j]) for i, j in zip(order, order[1:] + order[:1]))
        assert widths(h, y) == [m]
        for i, j in tree:
            w = widths(switch(h, i, j), y)
            if signs[i] == signs[j]:
                assert w == [m]
            else:
                assert len(w) == 2 and 5 * max(w) < 4 * m
    return len(tree)*12


def solve(matrix, vector):
    rows = [list(map(Fraction, row)) + [Fraction(value)] for row, value in zip(matrix, vector)]
    n = len(rows)
    for i in range(n):
        j = next(j for j in range(i, n) if rows[j][i])
        rows[i], rows[j] = rows[j], rows[i]
        rows[i] = [v/rows[i][i] for v in rows[i]]
        for j in range(n):
            if i != j:
                c = rows[j][i]
                rows[j] = [v-c*w for v, w in zip(rows[j], rows[i])]
    return [row[-1] for row in rows]


def exact_compensation_check():
    m = 4
    space = list(matchings(list(range(2*m))))
    bipartite = [tuple((i, m+p[i]) for i in range(m)) for p in permutations(range(m))]
    density = {x: Fraction(len(space), len(bipartite)) for x in bipartite}

    def basis(w):
        c = w.count(1)
        return (1, c, c*(c-1), w.count(2))

    anchor = reference(m)
    samples = [basis(widths(anchor, x)) for x in space]
    gram = [[Fraction(sum(row[i]*row[j] for row in samples), len(space))
             for i in range(4)] for j in range(4)]
    coefficients = solve(gram, basis([1]*m))
    kernel = {tuple(w): sum(c*b for c, b in zip(coefficients, basis(w)))
              for x in space for w in [widths(anchor, x)]}
    projected = {a: sum(kernel[tuple(widths(a, x))] for x in bipartite)/len(bipartite)
                 for a in space}
    alpha = 1 / max(projected.values())
    mu = {a: (1+alpha*(density.get(a, 0)-projected[a]))/len(space) for a in space}
    assert sum(mu.values()) == 1
    assert all(mu[a] >= alpha*density.get(a, 0)/len(space) for a in space)
    expectations = Counter()
    for a, mass in mu.items():
        for pin in combinations(a, 2):
            expectations[pin] += mass
    assert len(expectations) == comb(2*m, 4)*3
    assert set(expectations.values()) == {Fraction(1, (2*m-1)*(2*m-3))}
    return alpha


if __name__ == "__main__":
    print("Hamiltonian response counts:", {m: cut_space_check(m) for m in range(3, 7)})
    rng = Random(286057)
    print("Sector switch checks:", sum(sector_check(m, rng) for m in (5, 7, 25, 32, 104)))
    print("Exact compensation weight on eight labels:", exact_compensation_check())
