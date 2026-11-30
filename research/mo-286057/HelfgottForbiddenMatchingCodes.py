"""Finite checks for the planting and packing argument. Run with python3 -I."""
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod


def matchings(vertices):
    if not vertices:
        yield frozenset()
        return
    first, *rest = vertices
    for partner in rest:
        remaining = [vertex for vertex in rest if vertex != partner]
        for matching in matchings(remaining):
            yield matching | {(first, partner)}


def plant(base, pins):
    marked = {vertex for edge in pins for vertex in edge}
    removed = {edge for edge in base if marked.intersection(edge)}
    free = sorted({vertex for edge in removed for vertex in edge} - marked)
    assert len(free) % 2 == 0
    return (base - removed) | pins | frozenset(zip(free[::2], free[1::2]))


def largest_component(n, edges):
    labels = list(range(n))
    for u, v in edges:
        old, new = labels[u], labels[v]
        labels = [new if label == old else label for label in labels]
    return max(labels.count(label) for label in set(labels))


def check_planting():
    n = 8
    cells = [list(range(0, 4)), list(range(4, 8))]
    cliques = frozenset(edge for cell in cells for edge in combinations(cell, 2))
    bases = [left | right for left, right in product(*(matchings(c) for c in cells))]
    all_matchings = list(matchings(list(range(n))))
    edge_sets = {
        frozenset(edges)
        for matching in all_matchings
        for size in range(3)
        for edges in combinations(matching, size)
    }
    small_anchors = [
        anchor for anchor in all_matchings if largest_component(n, anchor | cliques) < n
    ]
    for base, pins in product(bases, edge_sets):
        result = plant(base, pins)
        assert pins <= result
        assert sorted(vertex for edge in result for vertex in edge) == list(range(n))
        edits = len(result - base)
        assert edits == len(base - result) <= 2 * len(pins)
        assert len(result - cliques) <= edits
        for anchor in small_anchors:
            cap = largest_component(n, anchor | cliques)
            assert largest_component(n, anchor | result) <= (edits + 1) * cap
        for word in all_matchings:
            assert len(result & word) <= len(base & word) + 2 * len(pins)
    print(f"Planting checked for {len(bases)} bases and {len(edge_sets)} prescriptions.")

    # D = 3/2 < sqrt(3), the geometric mean of the cell denominators 3 and 1.
    d_bound = Fraction(3, 2)
    for word in all_matchings:
        for size in range(n // 2 + 1):
            probability = Fraction(sum(len(word & base) >= size for base in bases), len(bases))
            assert probability <= comb(n // 2, size) / d_bound**size
    print(f"Packing tail checked against all {len(all_matchings)} comparison words.")


def check_denominators():
    for half_size in range(1, 81):
        odds = list(range(2 * half_size - 1, 0, -2))
        full_product = prod(odds)
        for j in range(1, half_size + 1):
            assert prod(odds[:j]) ** half_size >= full_product**j
    print("Odd-factor geometric-mean inequality checked through cell size 160.")


if __name__ == "__main__":
    check_planting()
    check_denominators()
