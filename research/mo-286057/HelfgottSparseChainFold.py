"""Compare all raw-edge subset profiles before and after shortening terminal paths."""

from collections import Counter, defaultdict
from itertools import combinations


def split_even(length, minimum):
    if length < 2 * minimum:
        return [length]
    count, rest = divmod(length, minimum)
    return [minimum] * (count - 1) + [minimum + rest]


def fold(paths, cycles, width):
    minimum = 2 * (width // 2 + 1)
    shortened = [min(length, minimum + length % 2) for length in paths]
    removed = sum(paths) - sum(shortened)
    result_cycles = [part for length in cycles for part in split_even(length, minimum)]
    if removed < minimum:
        shortened = paths[:]
    else:
        result_cycles.extend(split_even(removed, minimum))
    assert sum(shortened) + sum(result_cycles) == sum(paths) + sum(cycles)
    assert sum(shortened) <= len(paths) * (minimum + 1) + minimum - 2
    assert all(length <= 2 * minimum - 2 for length in result_cycles)
    return shortened, result_cycles


def make_graph(paths, starts, cycles):
    colors, edges = [], []
    for path_index, (length, shore) in enumerate(zip(paths, starts)):
        start = len(colors)
        for step in range(length + 1):
            color = 'LR'[(shore + step) % 2]
            if step in (0, length):
                color += str(2 * path_index + int(step == length))
            colors.append(color)
            if step:
                edges.append((start + step - 1, start + step))
    for length in cycles:
        start = len(colors)
        for step in range(length):
            colors.append('LR'[step % 2])
            edges.append((start + step, start + (step + 1) % length))
    return colors, edges


def profile(colors, edges, selected):
    incidence = defaultdict(list)
    for index in selected:
        left, right = edges[index]
        incidence[left].append(index)
        incidence[right].append(index)
    remaining = set(selected)
    result = []
    while remaining:
        ends = [v for v, adjacent in incidence.items()
                if len(adjacent) == 1 and adjacent[0] in remaining]
        cyclic = not ends
        vertex = edges[min(remaining)][0] if cyclic else min(ends)
        word = []
        while True:
            word.append(colors[vertex])
            onward = [index for index in incidence[vertex] if index in remaining]
            if not onward:
                break
            index = min(onward)
            remaining.remove(index)
            left, right = edges[index]
            vertex = right if vertex == left else left
        if cyclic:
            word.pop()
            # A raw cycle contains only unnamed regular cells of alternating shores.
            result.append(('cycle', len(word)))
        else:
            result.append(('path', min(tuple(word), tuple(reversed(word)))))
    return tuple(sorted(result))


def compare(paths, starts, cycles, width):
    after_paths, after_cycles = fold(paths, cycles, width)
    before = make_graph(paths, starts, cycles)
    after = make_graph(after_paths, starts, after_cycles)
    assert Counter(before[0]) == Counter(after[0])
    checked = 0
    for size in range(1, width + 1):
        def histogram(graph):
            colors, edges = graph
            return Counter(profile(colors, edges, pins)
                           for pins in combinations(range(len(edges)), size))
        first = histogram(before)
        assert first == histogram(after)
        checked += sum(first.values())
    return checked


if __name__ == '__main__':
    examples = [([11, 9, 3], [0, 0, 0], [], 2),
                ([12, 1, 9], [0, 1, 1], [2, 4], 3),
                ([15, 7, 1], [0, 0, 0], [2, 4], 4),
                ([8, 6], [0, 1], [10], 4),
                ([], [], [4, 14, 2], 3)]
    total = sum(compare(*example) for example in examples)
    print(f'Checked all {total:,} edge-subset profiles across five labeled-terminal examples.')
