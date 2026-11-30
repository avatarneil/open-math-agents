#!/usr/bin/env python3
"""Exact audit for HelfgottGeneralRoot104.html. Run with python3 without -O."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, factorial, perm, prod

L, U = F(15, 16), F(17, 16)


def check_constants():
    n = 10**8
    source = sum(2 * j for j in range(50))
    replacement = sum(2 * j + 1 for j in range(50))
    collision = 3 * comb(51, 2)
    assert (source, replacement, collision) == (2450, 2500, 3825)
    assert replacement + collision == 6325
    for m in (n, n + 2):
        factors = [m - 2 * i + 1 for i in range(1, 51)]
        s = prod(F(factor - 1, factor) for factor in factors)
        assert s == F(perm(m - 1, 100), prod(factors)**2)
        assert s >= 1 - F(50, m - 99)
    for fixed, denominator, limit, finite in (
        (True, 867, F("0.0123167"), F("0.0122")),
        (False, 783, F("0.0149250"), F("0.0148")),
    ):
        rho = F(1, denominator)
        p = 3 * rho
        charge = U**2 if fixed else 1
        matching = L**2 / 6
        sparse_limit = matching - 103 * charge * rho
        dense_limit = L * (1 - (1 - p)**50 - 50 * p * (1 - p)**49)
        # Bounds dominate both parities. In odd order M=N+1.
        sparse = sparse_limit - matching * F(50, n - 99) - 309 * charge / n
        dense = dense_limit - L * (F(source, n - 98) + F(6325, n))
        assert min(sparse_limit, dense_limit) > limit
        assert min(sparse, dense) > finite
        print(f"{'fixed' if fixed else 'mean'}: "
              f"limits {float(sparse_limit):.12f}, {float(dense_limit):.12f}; "
              f"finite {float(sparse):.12f}, {float(dense):.12f}")


def sign(image):
    inversions = sum(a > b for a, b in combinations(image, 2))
    return (-1)**inversions


def lift(image, dummy, target):
    return tuple(target if x == dummy else dummy if x == target else x
                 for x in image + (dummy,))


def check_lift():
    n = 5
    m = n + 1
    reference, weighted, even_origin = Counter(), Counter(), Counter()
    images, even_lifts = set(), set()
    for pi in permutations(range(n)):
        for target in range(m):
            sigma = lift(pi, n, target)
            assert sigma[n] == target
            assert sign(sigma) == sign(pi) * (1 if target == n else -1)
            images.add(sigma)
            if sign(pi) == 1:
                even_lifts.add(sigma)
            for width in range(m + 1):
                for sources in combinations(range(m), width):
                    key = sources, tuple(sigma[x] for x in sources)
                    reference[key] += 1
                    weighted[key] += 16 + sign(pi)
                    if sign(pi) == 1:
                        even_origin[key] += 1
    assert len(images) == factorial(m)
    for key, mass in reference.items():
        width = len(key[0])
        assert mass == factorial(m) // perm(m, width)
        assert 15 * mass <= weighted[key] <= 17 * mass
        # Even-only inputs have exact tuples through width n-2.
        if width <= n - 2:
            assert 2 * even_origin[key] == mass
    assert F(sum(sign(sigma) == 1 for sigma in even_lifts), len(even_lifts)) == F(1, m)
    print("dummy lift: exhaustive tuples, parity identity and even-only example")


def image_matching(sigma, pairs, artificial, dummy):
    partners = [-1] * len(sigma)
    for a, b in pairs:
        partners[sigma[a]] = sigma[b]
        partners[sigma[b]] = sigma[a]
    endpoints = frozenset(sigma[x] for x in artificial)
    dummy_edge = frozenset() if dummy is None else frozenset((dummy, partners[dummy]))
    return tuple(partners), endpoints, dummy_edge


def check_marks(n, dummy):
    m = n if dummy is None else n + 1
    patterns = (((0, 1), (2, 3), (4, 5)), ((0, 2), (1, 4), (3, 5)))
    distributions = []
    for pairs in patterns:
        artificial = pairs[-1]
        genuine = pairs[:-1]
        counts = Counter()
        for pi in permutations(range(n)):
            for j in range(m) if dummy is not None else (None,):
                sigma = pi if dummy is None else lift(pi, dummy, j)
                state = image_matching(sigma, pairs, artificial, dummy)
                partners, endpoints, dummy_edge = state
                surviving = {frozenset((x, partners[x])) for x in range(m)
                             if x not in endpoints | dummy_edge}
                assert surviving <= {frozenset((pi[a], pi[b])) for a, b in genuine}
                counts[state] += 1
        distributions.append(counts)

    artificial_hits, dummy_hits = Counter(), Counter()
    mass = factorial(m)**2
    for (red, rw), (blue, bw) in product(*(d.items() for d in distributions)):
        for first in range(2):
            current = tuple(range(m))
            for step in range(8):
                matching, artificial, dummy_edge = (red, blue)[(first + step) % 2]
                all_hits = sum(current[v] in artificial | dummy_edge for v in range(n))
                assert all_hits <= len(artificial) + (2 if dummy is not None else 0)
                for v in range(n):
                    key = first, step, v
                    if current[v] in artificial:
                        artificial_hits[key] += rw * bw
                    if current[v] in dummy_edge:
                        dummy_hits[key] += rw * bw
                current = tuple(matching[x] for x in current)
    for key, count in artificial_hits.items():
        assert F(count, mass) == F(2, m)
        assert F(dummy_hits[key], mass) <= (F(0) if dummy is None else F(2, n))
    assert len(artificial_hits) == 2 * 8 * n
    print(f"marked edges: exact rootwise and deterministic mean bounds (N={n})")


def check_dense():
    n = 7
    cells = ((0, 1, 2), (3, 4), (5, 6))
    cell_of = {v: cell for cell in cells for v in cell}
    for root in range(n):
        histories = defaultdict(Counter)
        for sigma in permutations(range(n)):
            x = root
            visited = {cell_of[root]}
            pins = {}
            for _ in range(2):
                assert x not in pins.values()
                u = sigma.index(x)
                successor = (u + 1) % n
                y = None if successor in pins else sigma[successor]
                histories[(x, tuple(pins.items()))][(u, y)] += 1
                if y is None or cell_of[y] in visited:
                    break
                pins.update({u: x, successor: y})
                visited.add(cell_of[y])
                x = next(v for v in cell_of[y] if v != y)
        for (x, pins), counts in histories.items():
            used_sources, used_targets = map(set, zip(*pins)) if pins else (set(), set())
            expected = Counter()
            for u in set(range(n)) - used_sources:
                if (u + 1) % n in used_sources:
                    expected[(u, None)] = factorial(n - len(pins) - 1)
                else:
                    for y in set(range(n)) - used_targets - {x}:
                        expected[(u, y)] = factorial(n - len(pins) - 2)
            assert counts == expected
    print("dense case: exact conditional transcript counts through two stages")


def check_trace_boundary():
    for m in (104, 106):
        red = tuple(x ^ 1 for x in range(m))
        blue = tuple((x + (1 if x % 2 else -1)) % m for x in range(m))
        for v in range(m):
            traces = []
            for first, length in ((red, 52), (blue, 51)):
                second = blue if first is red else red
                x = v
                trace = [x]
                for j in range(length):
                    x = (first if j % 2 == 0 else second)[x]
                    trace.append(x)
                traces.append(trace)
            assert len(set(traces[0] + traces[1])) == 104
    print("path lengths: every root gives 104 distinct vertices on orders 104 and 106")


if __name__ == "__main__":
    check_constants()
    check_lift()
    check_marks(6, None)
    check_marks(5, 5)
    check_dense()
    check_trace_boundary()
