"""Exhaustive short-walk checks for the rank-one estimate. Run with Python 3."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod


class Graph:
    def __init__(self, edges):
        self.adj = defaultdict(list)
        for edge, (old, fresh) in enumerate(edges):
            u, v = ("old", old), ("fresh", fresh)
            self.adj[u].append((edge, v))
            self.adj[v].append((edge, u))

    def walks(self, start, steps, previous=None, forbidden=()):
        if steps == 0:
            yield (start,), ()
            return
        for edge, end in self.adj[start]:
            if edge != previous and edge not in forbidden:
                for vertices, edges in self.walks(end, steps - 1, edge):
                    yield (start,) + vertices, (edge,) + edges

    def degree(self, vertex):
        return len(self.adj[vertex])

    def weight(self, vertices):
        return Q(1, self.degree(vertices[0]) *
                 prod(self.degree(v) - 1 for v in vertices[1:-1]))

    def good(self, vertices, minimum):
        return all(v[0] == "fresh" or self.degree(v) >= minimum for v in vertices)


def abstract_rank(vertices, edges):
    """Identify only the closed-word corners forced by physical edge equality."""
    parent = list(range(len(edges)))

    def root(i):
        while i != parent[i]:
            i = parent[i]
        return i

    ends = {}
    for i, edge in enumerate(edges):
        for j in (i, (i + 1) % len(edges)):
            key = edge, vertices[j][0]
            if key in ends:
                parent[root(j)] = root(ends[key])
            else:
                ends[key] = j
    return len(set(edges)) - len({root(i) for i in range(len(edges))}) + 1


def common(first, second):
    return next((i for i, (e, f) in enumerate(zip(first, second)) if e != f),
                len(first))


def tail_ratio(graph, vertices):
    if len(vertices) == 1:
        degree = graph.degree(vertices[0])
        return Q(degree - 1, degree)
    junction, endpoint = vertices[0], vertices[-1]
    return Q(1, (graph.degree(junction) - 1) * graph.degree(endpoint) *
             prod((graph.degree(v) - 1)**2 for v in vertices[1:-1]))


def u(length, minimum):
    return Q(1) if not length else Q(1, minimum * (minimum - 1)**((length - 1)//2))


def cyclic_bound(length, minimum):
    return sum(
        u(a, minimum) * u(b, minimum) * Q(1, (minimum - 1)**((d - p)//2))
        for a in range(length) for b in range(length - a)
        for d in [2 * (length - a - b)] for p in range(2, d + 1, 2)
        if d % p == 0
    )


def check(graph, length, minimum, coverage):
    eligible = [v for v in graph.adj if v[0] == "old" and graph.good([v], minimum)]
    identical = Q(0)
    groups = defaultdict(Q)
    for start in eligible:
        by_end = defaultdict(list)
        for vertices, edges in graph.walks(start, length):
            if graph.good(vertices, minimum):
                by_end[vertices[-1]].append((vertices, edges))
        for walks in by_end.values():
            for (x, e), (y, f) in product(walks, repeat=2):
                weight = graph.weight(x) * graph.weight(y[::-1])
                word = e + f[::-1]
                rank = abstract_rank(x + y[-2:0:-1], word)
                if e == f:
                    identical += weight
                    if rank == 1:
                        coverage["identical rank one with repeated edges"] += 1
                    continue
                if rank != 1:
                    continue
                a, b = common(e, f), common(e[::-1], f[::-1])
                end = length - b
                core = e[a:end] + f[a:end][::-1]
                corners = x[a:end] + y[end:a:-1]
                d, p = len(core), len(set(core))
                assert d % p == 0 and p % 2 == 0
                assert all(core[i] != core[i - 1] for i in range(d))
                assert core == core[:p] * (d // p)
                assert sum(v[0] == "old" for v in corners[p:]) == (d - p)//2
                lap = core[:p]
                core_weight = Q(1, prod(graph.degree(v) - 1 for v in corners))
                tails = x[a::-1], x[end:]
                assert weight == core_weight * prod(tail_ratio(graph, t) for t in tails)
                groups[a, b, corners[0], lap] += weight
                coverage["distinct rank one"] += 1
                if x[a] == x[end]:
                    coverage[f"coincident seams with {bool(a) + bool(b)} positive tails"] += 1
                    if a and b and e[a - 1] != e[end]:
                        coverage["different tails from a single junction"] += 1
                if p == 2:
                    coverage["parallel-edge lap"] += 1
                if d > p:
                    coverage["multiple laps"] += 1
                if set(corners) & (set(tails[0][1:]) | set(tails[1][1:])):
                    coverage["tail meets realized lap away from seam"] += 1
                # Cut the oriented cycle at its last edge. Count signed
                # crossings of that same edge by each forward core.
                edge = lap[-1]
                cut = corners[p - 1]
                winding = [
                    sum(1 if v == cut else -1 for v, h in zip(z[a:end], seq[a:end])
                        if h == edge)
                    for z, seq in ((x, e), (y, f))
                ]
                if abs(winding[0]) != abs(winding[1]):
                    coverage["unequal full turns relative to a common cut"] += 1

    assert identical <= Q(len(eligible), minimum * (minimum - 1)**(length//2 - 1))
    tail_cache = {}
    bins = defaultdict(Q)
    for (a, b, start, lap), actual in groups.items():
        p = len(lap)
        d = 2 * (length - a - b)
        v = start
        vertices = []
        for edge in lap:
            vertices.append(v)
            v = next(other for h, other in graph.adj[v] if h == edge)
        assert v == start
        oriented_weight = Q(1, prod(graph.degree(v) - 1 for v in vertices))
        bounds = []
        for steps, index in ((a, 0), (b, (length - a - b) % p)):
            vertex = vertices[index]
            excluded = lap[index - 1], lap[index]
            key = steps, vertex, excluded
            if key not in tail_cache:
                tail_cache[key] = sum(
                    tail_ratio(graph, t)
                    for t, _ in graph.walks(vertex, steps, forbidden=excluded)
                    if t[-1][0] == "old" and graph.good(t, minimum)
                )
            mass = tail_cache[key]
            assert mass <= u(steps, minimum)
            bounds.append(mass)
        core_weight = oriented_weight**(d // p)
        assert actual <= core_weight * prod(bounds)
        assert core_weight <= oriented_weight * Q(1, (minimum - 1)**((d - p)//2))
        bins[a, b, p] += actual
    return bins


def main():
    coverage = Counter()
    fixtures = [
        [(0, 0), (0, 0), (0, 1), (1, 1), (0, 2), (2, 2),
         (1, 3), (2, 3)],
        [(0, 0), (0, 0), (0, 0), (1, 0), (1, 1), (2, 1), (2, 2)],
        [(0, 0), (1, 0), (1, 1), (0, 1), (0, 2), (2, 2), (2, 2)],
    ]
    for edges, length, minimum in product(fixtures, (2, 4, 6), (2, 3)):
        check(Graph(edges), length, minimum, coverage)

    for length, minimum in product((2, 4, 6), (2, 3)):
        totals = defaultdict(Q)
        # Each choice occurs equally often under the 5! label bijections.
        profiles = list(combinations(range(5), 2))
        for fresh_two in profiles:
            g = Graph([(i >= 3, i in fresh_two) for i in range(5)])
            for key, value in check(g, length, minimum, coverage).items():
                totals[key] += value / len(profiles)
        for (a, b, p), value in totals.items():
            d = 2 * (length - a - b)
            finite_port_loss = Q(5**p, prod(range(6 - p, 6)))
            assert value <= finite_port_loss * u(a, minimum) * u(b, minimum) * Q(
                1, (minimum - 1)**((d - p)//2))
        assert sum(totals.values()) <= Q(5**5, 120) * cyclic_bound(length, minimum)
        print(f"length={length} s={minimum}: E distinct rank-one score={sum(totals.values())},"
              f" U={cyclic_bound(length, minimum)}")
    for name, count in sorted(coverage.items()):
        assert count > 0
        print(f"{name}: {count}")
    assert len(coverage) == 10


if __name__ == "__main__":
    main()
