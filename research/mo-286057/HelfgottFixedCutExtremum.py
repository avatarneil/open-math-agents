"""Exact finite primal and dual certificates for cut-preserving matching laws."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb, factorial, prod


def matchings_count(n):
    return factorial(n) // (2 ** (n // 2) * factorial(n // 2))


def crossing_law(n, s):
    counts = {}
    for c in range(s % 2, min(s, n - s) + 1, 2):
        count = comb(s, c) * comb(n - s, c) * factorial(c)
        count *= matchings_count(s - c) * matchings_count(n - s - c)
        counts[c] = count
    assert sum(counts.values()) == matchings_count(n)
    return counts


def check_extremizer(n, s, r):
    """Select an optimal grid polynomial and verify its positive quadrature."""
    counts = crossing_law(n, s)
    grid = list(counts)
    assert grid[0] == 0 and len(grid) >= 2 * r + 1
    total = sum(counts.values())
    best = None
    for compressed in combinations(range(1, len(grid) - r), r):
        starts = [position + j for j, position in enumerate(compressed)]
        roots = tuple(grid[i + j] for i in starts for j in (0, 1))
        values = [prod(c - z for z in roots) for c in grid]
        assert min(values) >= 0
        objective = Fraction(sum(counts[c] * v for c, v in zip(grid, values)),
                             total * values[0])
        if best is None or objective < best[0]:
            best = (objective, roots)
    optimum, roots = best
    nodes = (0, *roots)
    masses = []
    for node in nodes:
        others = [x for x in nodes if x != node]
        numerator = sum(nc * prod(c - z for z in others) for c, nc in counts.items())
        masses.append(Fraction(numerator, total * prod(node - z for z in others)))
    assert min(masses) >= 0 and masses[0] == optimum
    for degree in range(2 * r + 1):
        assert sum(w * x**degree for w, x in zip(masses, nodes)) == Fraction(
            sum(nc * c**degree for c, nc in counts.items()), total)
    return optimum


def check_component_pairs():
    """Exhaust balanced and unbalanced slices on a graph of two pairs and two triples."""
    blocks = [(0, 1), (2, 3), (4, 5, 6), (7, 8, 9)]
    edges = [(u, v, Fraction(1, len(b) - 1)) for b in blocks for u, v in combinations(b, 2)]
    for s in (2, 4, 5):
        beta = Fraction(s, 10)
        by_cross = Counter()
        for cut in combinations(range(10), s):
            side = set(cut)
            cross = sum(w for u, v, w in edges if (u in side) != (v in side))
            score = sum(w * ((u in side) - beta) * ((v in side) - beta)
                        for u, v, w in edges) / (beta * (1 - beta))
            assert score == 5 - cross / (2 * beta * (1 - beta))
            by_cross[cross] += 1
        assert sum(by_cross.values()) == comb(10, s)


if __name__ == "__main__":
    check_component_pairs()
    cases = 0
    for n in range(8, 45, 2):
        for s in range(4, n // 2 + 1, 2):
            for r in range(1, min(3, s // 4) + 1):
                check_extremizer(n, s, r)
                cases += 1
    for n, s in [(200, 100), (212, 102), (510, 102)]:
        value = check_extremizer(n, s, 25)
        print(f"N={n}, side={s}, exact 100-tuples: maximum {float(value):.10g}")
    print(f"Verified both rational certificates in {cases + 3} cases.")
