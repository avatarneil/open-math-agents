"""Exact incidence-trace audit over all permutations of six labels."""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import permutations
from math import prod


def partition(sizes):
    return tuple(block for block, size in enumerate(sizes) for _ in range(size))


def canonical(word):
    labels = {}
    return tuple(labels.setdefault(edge, len(labels)) for edge in word)


def trace_patterns(old, fresh, half):
    """Enumerate two walks directly in the realized incidence multigraph."""
    nodes = (old, fresh)
    incident = tuple({
        block: tuple(i for i, owner in enumerate(side) if owner == block)
        for block in set(side)
    } for side in nodes)

    @cache
    def walks(start):
        def visit(block, word, weight):
            step = len(word)
            if step == half:
                yield block, word, weight
                return
            side = step % 2
            edges = [e for e in incident[side][block] if not word or e != word[-1]]
            for edge in edges:
                yield from visit(nodes[1 - side][edge], word + (edge,), weight / len(edges))

        return tuple(visit(start, (), Fraction(1)))

    total = defaultdict(Fraction)
    for start in incident[0]:
        for middle, first, p in walks(start):
            for end, second, q in walks(middle):
                if end == start:
                    total[canonical(first + second)] += p * q
    return total


def side_factors(pattern, half, side, blocks):
    """Count global injections and the relaxed product independently of the walks."""
    edge_count = len(set(pattern))
    width = len(pattern)
    # On this side, the two edges meeting at each cyclic position
    # force their endpoints into the same abstract vertex.
    groups = [{edge} for edge in range(edge_count)]
    for step in range(side, width, 2):
        incoming, outgoing = pattern[step - 1], pattern[step]
        joined = groups[incoming] | groups[outgoing]
        for edge in joined:
            groups[edge] = joined
    vertices = {tuple(sorted(group)) for group in groups}
    sizes = Counter(blocks)
    starts = Counter()
    internal = Counter()
    for step in range(side, width, 2):
        vertex = tuple(sorted(groups[pattern[step]]))
        (starts if step in (0, half) else internal)[vertex] += 1

    def weight(vertex, size):
        return Fraction(1, size ** starts[vertex] * (size - 1) ** internal[vertex])

    def local(vertex):
        return sum(
            len(tuple(permutations(range(size), len(vertex)))) * weight(vertex, size)
            for size in sizes.values()
        )

    exact = Fraction(0)
    for labels in permutations(range(len(blocks)), edge_count):
        factors = []
        for vertex in vertices:
            block = blocks[labels[vertex[0]]]
            if any(blocks[labels[edge]] != block for edge in vertex):
                break
            factors.append(weight(vertex, sizes[block]))
        else:
            exact += prod(factors)
    relaxed = prod(local(vertex) for vertex in vertices)
    assert 0 < exact <= relaxed
    return exact, relaxed, len(vertices)


def audit(fresh_sizes, half):
    old = partition((2, 4))
    fresh = partition(fresh_sizes)
    n = len(old)
    totals = defaultdict(Fraction)
    permutation_count = 0
    for image in permutations(range(n)):
        permutation_count += 1
        for pattern, value in trace_patterns(old, tuple(fresh[i] for i in image), half).items():
            totals[pattern] += value

    categories = defaultdict(Fraction)
    coverage = set()
    for pattern, total in totals.items():
        left, left_relaxed, left_count = side_factors(pattern, half, 0, old)
        right, right_relaxed, right_count = side_factors(pattern, half, 1, fresh)
        edges = len(set(pattern))
        injections = prod(range(n - edges + 1, n + 1))
        mean = total / permutation_count
        assert mean == left * right / injections
        assert mean <= left_relaxed * right_relaxed / injections
        if fresh_sizes == (2, 2, 2) and pattern == (0, 1) * 4:
            assert mean == Fraction(7, 60)
            coverage.add("two-edge cycle traversed four times")
        if left < left_relaxed or right < right_relaxed:
            coverage.add("strict relaxation")
        if pattern[half - 1] == pattern[half] and pattern[-1] == pattern[0]:
            coverage.add("both seam reversals")
        if edges == len(pattern):
            category = "all distinct"
        elif edges == left_count + right_count - 1:
            category = "tree"
            assert pattern[:half] == pattern[half:][::-1]
        else:
            category = "repeated cyclic"
            if all(len(set(word)) < half for word in (pattern[:half], pattern[half:])):
                coverage.add("cyclic repeats in both halves")
        categories[category] += mean

    print(f"fresh={fresh_sizes}, half={half}, patterns={len(totals)}")
    print(dict(sorted(categories.items())))
    print(", ".join(sorted(coverage)))
    return categories, coverage


if __name__ == "__main__":
    short, _ = audit((2, 2, 2), 2)
    matching, coverage = audit((2, 2, 2), 4)
    triples, _ = audit((3, 3), 4)
    assert short == {"all distinct": Fraction(1, 2), "tree": Fraction(13, 20),
                     "repeated cyclic": Fraction(1, 4)}
    assert "cyclic repeats in both halves" in coverage
    assert "two-edge cycle traversed four times" in coverage
    assert matching == {"tree": Fraction(11, 45), "repeated cyclic": Fraction(43, 45)}
    assert triples == {"tree": Fraction(11, 240), "repeated cyclic": Fraction(479, 480)}

    long_cycle = (0, 1) * 50
    old, _, _ = side_factors(long_cycle, 50, 0, partition((2, 4)))
    fresh, _, _ = side_factors(long_cycle, 50, 1, partition((2, 2, 2)))
    assert old * fresh / 30 == (Fraction(1, 2) + Fraction(1, 4 * 3 ** 47)) / 5
