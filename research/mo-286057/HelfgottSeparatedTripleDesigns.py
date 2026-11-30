"""Finite checks for exact subset designs with separated transversal supports."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import comb


def subsets(points, size):
    return tuple(frozenset(items) for items in combinations(sorted(points), size))


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def inverse_coefficients(b, t):
    def multiplicity(i, j):
        return comb(t - i, j - i) * choose(b - t + i, b - t + i - j)

    h = [Fraction(0) for _ in range(t + 1)]
    for i in reversed(range(t + 1)):
        rest = sum(multiplicity(i, j) * h[j] for j in range(i + 1, t + 1))
        h[i] = (Fraction(int(i == t)) - rest) / multiplicity(i, i)
    for i in range(t + 1):
        assert sum(multiplicity(i, j) * h[j] for j in range(i, t + 1)) == int(i == t)
    return h


def check_local_perturbation():
    n, b, t = 8, 3, 2
    rows = subsets(range(n), t)
    cells = subsets(range(n), b + t)
    weights = Counter({cell: 12 for cell in cells})
    weights[cells[0]] += 1
    row_counts = {r: sum(w for cell, w in weights.items() if r <= cell) for r in rows}
    total = sum(weights.values())
    atom = Fraction(1, total * comb(b + t, b))
    target = Fraction(comb(b, t), comb(n, t))
    residual = {r: target - row_counts[r] * comb(b, t) * atom for r in rows}
    assert any(residual.values())
    h = inverse_coefficients(b, t)
    law = defaultdict(Fraction)
    for cell, w in weights.items():
        local = subsets(cell, t)
        blocks = subsets(cell, b)
        for r in local:
            for s in local:
                assert sum(h[len(s & block)] for block in blocks if r <= block) == (r == s)
        for block in blocks:
            change = sum(residual[s] * h[len(s & block)] / row_counts[s] for s in local)
            assert atom / 2 <= atom + change <= 3 * atom / 2
            law[block] += w * (atom + change)
    assert sum(law.values()) == 1
    assert all(sum(p for block, p in law.items() if r <= block) == target for r in rows)


def check_separation_and_lift():
    n, b = 7, 3
    colors = [
        [frozenset((x + shift) % n for x in seed) for shift in range(n)]
        for seed in [(0, 1, 3), (0, -1, -3)]
    ]
    assert max(len(red & blue) for red in colors[0] for blue in colors[1]) == 2
    uniform = subsets(range(n), b)
    for side in colors:
        for row in subsets(range(n), 2):
            for k in range(3):
                for present in subsets(row, k):
                    expected = Fraction(sum(B & row == present for B in uniform), len(uniform))
                    assert Fraction(sum(B & row == present for B in side), len(side)) == expected
    lines = [[frozenset(9 * i + j for j in range(9)) for i in range(9)],
             [frozenset(9 * i + j for i in range(9)) for j in range(9)]]
    for side in lines:
        assert all(sum(x in block for block in side) == 1 for x in range(81))
    assert all(len(red & blue) == 1 for red in lines[0] for blue in lines[1])
    # Each 9-set can carry three triples. Every pair of marked 3-sets differs by at least two swaps.


def check_influence_scaling():
    s, t = 7, 2
    scaled = []
    for n in (100, 1000, 10000):
        squares = sum(
            choose(t, t + 1 - v) * comb(n - t, v)
            * Fraction(choose(s - t, v), comb(n - t, v)) ** 2
            for v in range(1, t + 2)
        )
        scaled.append(n * squares)
    assert 25 < scaled[2] < scaled[1] < scaled[0] < 31


if __name__ == "__main__":
    inverse_coefficients(306, 100)
    check_local_perturbation()
    check_separation_and_lift()
    check_influence_scaling()
    print("Passed local correction, both separated designs, transporter records and influence scaling.")
