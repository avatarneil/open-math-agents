"""Enumerate pinned matching completions and check the contraction identities."""

from collections import defaultdict
from fractions import Fraction
from math import prod


def matchings(vertices):
    if not vertices:
        yield ()
        return
    first, *rest = vertices
    for i, second in enumerate(rest):
        for tail in matchings(rest[:i] + rest[i + 1:]):
            yield ((first, second),) + tail


def partners(edges):
    return {a: b for edge in edges for a, b in (edge, edge[::-1])}


def components(vertices, *matchings_to_join):
    maps = [partners(matching) for matching in matchings_to_join]
    remaining = set(vertices)
    while remaining:
        todo = [remaining.pop()]
        component = set(todo)
        while todo:
            vertex = todo.pop()
            for mapping in maps:
                other = mapping.get(vertex)
                if other in remaining:
                    remaining.remove(other)
                    component.add(other)
                    todo.append(other)
        yield component


def contract(vertices, anchor, pins):
    free = set(vertices) - partners(pins).keys()
    weights = {}
    trapped = 0
    for component in components(vertices, anchor, pins):
        ends = component & free
        if ends:
            assert len(ends) == 2
            weights[tuple(sorted(ends))] = len(component)
        else:
            trapped += len(component)
    return weights, trapped


def extension_count(pins, anchor, start, strength):
    red = partners(anchor)
    blue = partners(pins)
    current = start
    for j in range(1, strength + 1):
        target = red[current]
        if target not in blue:
            return None
        current = blue[target]
        if current == start:
            return j
    return strength + 1


def verify():
    completions_checked = 0
    marked_checks = 0
    for n in (4, 6, 8):
        vertices = list(range(n))
        universe = list(matchings(vertices))
        for e in range(1, n // 2):
            pins = tuple((i, i + 1) for i in range(0, 2 * e, 2))
            free = vertices[2 * e:]
            completions = list(matchings(free))
            q = n // 2 - e
            mean_trapped = 0
            for red in universe:
                weights, trapped = contract(vertices, red, pins)
                mean_trapped += trapped
                row = defaultdict(lambda: [0, 0])
                for tail in completions:
                    reduced_components = list(components(free, weights, tail))
                    expanded = sorted(
                        sum(w for (a, _), w in weights.items() if a in block)
                        for block in reduced_components
                    )
                    original = sorted(
                        len(block) for block in components(vertices, red, pins + tail)
                        if not block.isdisjoint(free)
                    )
                    assert expanded == original
                    largest = max(reduced_components, key=len)
                    width = len(largest) // 2
                    if 2 * width > q:
                        lifted_size = sum(w for (a, _), w in weights.items() if a in largest)
                        row[width][0] += 1
                        row[width][1] += n - lifted_size
                    completions_checked += 1
                for width, (count, lost) in row.items():
                    assert Fraction(lost, count) == trapped + Fraction(q - width, q) * (n - trapped)
                for blue in universe:
                    other, _ = contract(vertices, blue, pins)
                    assert len(weights.keys() & other.keys()) <= len(set(red) & set(blue)) + 2 * e

            for strength in range(1, n // 2 + 1):
                observed = defaultdict(int)
                for red in universe:
                    observed[extension_count(pins, red, 0, strength)] += 1
                open_count = 1
                bound = Fraction(0)
                for j in range(1, strength + 1):
                    denominator = prod(n - 2 * i - 1 for i in range(j))
                    event = Fraction(open_count, denominator)
                    assert event == Fraction(observed[j], len(universe))
                    bound += event
                    open_count *= max(2 * e - 2 * j, 0)
                    marked_checks += 1
                residual = Fraction(open_count, denominator)
                assert residual == Fraction(observed[strength + 1], len(universe))
                assert Fraction(mean_trapped, n * len(universe)) <= Fraction(2 * e, n) * (bound + residual)
    print(f"Checked {completions_checked} contractions and {marked_checks} exact marked-path counts.")


if __name__ == "__main__":
    verify()
