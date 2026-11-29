"""Classify every test family on five linearly ordered endpoints.

There is one decision for each increasing pair. A test (a,b,c) demands all
three edges in decision (b,c). Its prefix at (a,b) agrees through b, and its
prefix at (a,c) agrees through c. An unforced edge can always be left absent.
"""

from collections import Counter
from itertools import combinations


def forbidden_by_components(pairs, tests, cliques):
    """Form the equivalence classes of copies of each individual edge."""
    forced = {decision: set() for decision in pairs}
    for edge in pairs:
        parent = {d: d for d in pairs}

        def root(d):
            while parent[d] != d:
                parent[d] = parent[parent[d]]
                d = parent[d]
            return d

        seeds = set()
        for a, b, c in tests:
            x, y, z = (a, b), (a, c), (b, c)
            for q in (x, y):
                if edge[1] <= q[1]:
                    parent[root(q)] = root(z)
            if edge in (x, y, z):
                seeds.add(z)
        active = {root(d) for d in seeds}
        for d in pairs:
            if root(d) in active:
                forced[d].add(edge)
    return any(clique <= graph for graph in forced.values() for clique in cliques)


def forbidden_by_propagation(pairs, tests, cliques):
    """Start with the required triangles, then synchronize graph prefixes."""
    graph = {d: set() for d in pairs}
    for a, b, c in tests:
        graph[b, c].update(combinations((a, b, c), 2))
    while True:
        before = sum(map(len, graph.values()))
        for a, b, c in tests:
            for q in ((a, b), (a, c)):
                shared = {edge for edge in graph[q] | graph[b, c] if edge[1] <= q[1]}
                graph[q].update(shared)
                graph[b, c].update(shared)
        if before == sum(map(len, graph.values())):
            return any(clique <= edges for edges in graph.values() for clique in cliques)


def classify(n=5):
    vertices = range(n)
    pairs = tuple(combinations(vertices, 2))
    triangles = tuple(combinations(vertices, 3))
    cliques = [set(combinations(v, 2)) for v in combinations(vertices, 4)]
    failures = set()
    minimal = Counter()
    for k in range(len(triangles) + 1):
        for tests in combinations(triangles, k):
            first = forbidden_by_components(pairs, tests, cliques)
            second = forbidden_by_propagation(pairs, tests, cliques)
            if first != second:
                raise ValueError(f"Different answers on {tests}")
            if first:
                family = frozenset(tests)
                if all(family - {t} not in failures for t in tests):
                    minimal[k] += 1
                failures.add(family)
    total = 2 ** len(triangles)
    return total - len(failures), len(failures), dict(sorted(minimal.items()))


if __name__ == "__main__":
    for n in (4, 5):
        legal, impossible, minimal = classify(n)
        print(f"{n} endpoints: {legal} realizable, {impossible} impossible; "
              f"minimal obstructions by number of tests: {minimal}")
