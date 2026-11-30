"""Exact stub-permutation and edge-walk enumeration. No proof-code imports."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import permutations
from math import comb, factorial, prod


def configurations(left, right):
    """Aggregate every labeled stub bijection by its block incidence matrix."""
    sources = tuple(i for i, degree in enumerate(left) for _ in range(degree))
    targets = tuple(j for j, degree in enumerate(right) for _ in range(degree))
    width = len(right)
    tables = Counter()
    for order in permutations(range(len(targets))):
        table = [0] * (len(left) * width)
        for i, stub in zip(sources, order):
            table[i * width + targets[stub]] += 1
        tables[tuple(table)] += 1
    for table, multiplicity in tables.items():
        edges = tuple((k // width, len(left) + k % width)
                      for k, count in enumerate(table) for _ in range(count))
        yield edges, Q(multiplicity, factorial(len(sources)))


def walk_trace(edges, roots, length, maximum):
    incident = defaultdict(list)
    for edge, (u, v) in enumerate(edges):
        incident[u].append((edge, v))
        incident[v].append((edge, u))

    def walks(current, word=(), vertices=(), weight=Q(1)):
        if len(word) == length:
            yield current, word, vertices, weight
            return
        options = incident[current]
        step_weight = weight / (len(options) - bool(word))
        for edge, dest in options:
            if not word or edge != word[-1]:
                yield from walks(dest, word + (edge,),
                                 vertices + (dest,), step_weight)

    total = Counter()
    for root in roots:
        by_endpoint = defaultdict(list)
        for end, word, vertices, weight in walks(root):
            by_endpoint[end].append((word, (root,) + vertices, weight))
        row = sum((w for paths in by_endpoint.values() for _, _, w in paths), Q(0))
        assert row == 1
        for end, paths in by_endpoint.items():
            reverse_ratio = Q(len(incident[root]), len(incident[end]))
            for a, av, wa in paths:
                for b, bv, wb in paths:
                    weight = wa * wb * reverse_ratio
                    if a == b:
                        total["identical"] += weight
                        continue
                    rank = len(set(a + b)) - len(set(av + bv)) + 1
                    if rank == 1:
                        prefix = next(i for i in range(length) if a[i] != b[i])
                        suffix = next(i for i in range(length)
                                      if a[-1-i] != b[-1-i])
                        stop = length - suffix
                        core = a[prefix:stop] + b[prefix:stop][::-1]
                        kind = "single" if len(set(core)) == len(core) else "repeat"
                        total[kind] += weight
                    else:
                        assert rank >= 2
                        seen_edges, seen_vertices = set(), {root}
                        hits = 0
                        for i, (edge, dest) in enumerate(zip(a+b, av[1:]+bv[1:]), 1):
                            if edge in seen_edges:
                                continue
                            same_side = roots if dest in roots else set(incident)-roots
                            available = sum(e not in seen_edges
                                            for v in seen_vertices & same_side
                                            for e, _ in incident[v])
                            assert available <= (maximum - 1) * (i // 2)
                            hits += dest in seen_vertices
                            seen_edges.add(edge)
                            seen_vertices.add(dest)
                        assert hits == rank
                        total["higher"] += weight

    # Independently construct the endpoint kernel using dynamic programming on
    # (last physical edge, current vertex), then take its reversible trace.
    direct = Q(0)
    for root in roots:
        state = {(None, root): Q(1)}
        for _ in range(length):
            next_state = defaultdict(Q)
            for (last, here), weight in state.items():
                unit = weight / (len(incident[here]) - (last is not None))
                for edge, dest in incident[here]:
                    if edge != last:
                        next_state[edge, dest] += unit
            state = next_state
        mass = defaultdict(Q)
        for (_, dest), weight in state.items():
            mass[dest] += weight
        direct += sum(p*p * Q(len(incident[root]), len(incident[end]))
                      for end, p in mass.items())
    assert direct == sum(total.values())
    assert direct >= 1
    return total


def terms(n, length, s, maximum):
    loss = prod(Q(n, n-k) for k in range(min(n, 2*length)))
    repeat = Q(0)
    for core_half in range(2, length+1):
        for lap in range(2, core_half+1, 2):
            if (2*core_half) % lap:
                continue
            for first in range(length-core_half+1):
                second = length-core_half-first
                denominator = (s-1)**(2*core_half-lap)
                for tail in (first, second):
                    if tail:
                        denominator *= s * (s-1)**(tail-1)
                repeat += Q(1, denominator)
    hits = [Q((maximum-1)*(i//2), n-i+1)
            for i in range(1, min(2*length, n)+1)]
    higher = Q(n, s) * sum(p*q for i, q in enumerate(hits) for p in hits[:i])
    return (Q(n, s*s*(s-1)**(length-1)), loss, loss*repeat, higher)


def main():
    coverage = set()
    for left, right in [((3, 3), (3, 3)), ((3, 4), (4, 3)),
                        ((3, 5), (4, 4)), ((3, 5), (5, 3))]:
        n = sum(left)
        graphs = list(configurations(left, right))
        assert sum(p for _, p in graphs) == 1
        for length in (2, 4):
            for side in (set(range(len(left))),
                         set(range(len(left), len(left)+len(right)))):
                totals = Counter()
                for edges, probability in graphs:
                    for key, value in walk_trace(edges, side, length,
                                                 max(left+right)).items():
                        totals[key] += probability * value
                for kind, bound in zip(("identical", "single", "repeat", "higher"),
                                       terms(n, length, min(left+right), max(left+right))):
                    assert totals[kind] <= bound, (left, right, length, kind)
                if len(set(left+right)) == 1:
                    assert totals["identical"] == terms(n, length, left[0], left[0])[0]
                coverage.update(key for key, value in totals.items() if value)
            print(left, right, length, dict(sorted(totals.items())))
    assert coverage == {"identical", "single", "repeat", "higher"}

    cap = Q(257, 256)
    bands = ((10**6, 2*10**6, 20), (2*10**6, 10**7, 22),
             (10**7, 10**8, 26), (10**8, 10**10, 32),
             (10**10, 10**13, 42), (10**13, 5*10**15, 50))
    for lo, hi, d in bands:
        identical = terms(hi, d, 3, 5)[0]
        _, once, repeat, higher = terms(lo, d, 3, 5)
        floor = int(10**9 * (2 - identical - cap*(once+repeat+higher)))
        assert floor > 0
        print(f"{lo}–{hi}, d={d}, success > {floor}/10^9")


if __name__ == "__main__":
    main()
