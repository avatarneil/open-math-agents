"""Check the conditional pair-cycle parity against all completions of small port bijections."""

from collections import defaultdict
from itertools import combinations, permutations
from math import factorial


def contracted_paths(order, left_terminals, right_terminals, prescription):
    parents = list(range(2 * order))

    def root(vertex):
        while parents[vertex] != vertex:
            parents[vertex] = parents[parents[vertex]]
            vertex = parents[vertex]
        return vertex

    def join(left, right):
        parents[root(left)] = root(right)

    terminal = set()
    for offset, count in ((0, left_terminals), (order, right_terminals)):
        terminal.update(range(offset, offset + count))
        for port in range(offset + count, offset + order, 2):
            join(port, port + 1)

    occupied = set()
    for left, right in prescription:
        join(left, order + right)
        occupied.update((left, order + right))

    endpoints = defaultdict(list)
    for port in range(2 * order):
        ends = endpoints[root(port)]
        if port in terminal:
            ends.append('terminal')
        if port not in occupied:
            ends.append('left' if port < order else 'right')

    counts = defaultdict(int)
    for ends in endpoints.values():
        assert len(ends) in (0, 2)
        counts[tuple(sorted(ends))] += 1
    return counts


def verify(order, left_terminals, right_terminals, max_pins):
    subsets = [indices for width in range(max_pins + 1)
               for indices in combinations(range(order), width)]
    sums = defaultdict(int)
    for image in permutations(range(order)):
        complete = tuple(enumerate(image))
        parity = (-1) ** contracted_paths(order, left_terminals, right_terminals, complete)[()]
        for indices in subsets:
            partial = tuple(complete[i] for i in indices)
            sums[partial] += parity

    types = set()
    for partial, total in sums.items():
        counts = contracted_paths(order, left_terminals, right_terminals, partial)
        remaining = order - len(partial)
        core = remaining - counts['left', 'right']
        numerator = core * (core - 1) - 4 * counts['left', 'left'] * counts['right', 'right']
        assert total * remaining * (remaining - 1) == factorial(remaining) * (-1) ** counts[()] * numerator
        assert abs(numerator) <= remaining * (1 + left_terminals + right_terminals)
        assert counts['left', 'terminal'] + counts['right', 'terminal'] <= left_terminals + right_terminals
        types.add((counts[()] > 0, core == 0, core == 1, counts['left', 'right'] > 0))
    return len(sums), types


if __name__ == '__main__':
    checked = 0
    types = set()
    for instance in ((4, 0, 0, 2), (6, 0, 0, 4), (6, 0, 6, 3),
                     (6, 2, 4, 4), (6, 2, 0, 3), (7, 3, 3, 3)):
        count, observed = verify(*instance)
        checked += count
        types.update(observed)
    assert any(fixed for fixed, _, _, _ in types)
    assert any(empty for _, empty, _, _ in types)
    assert any(single for _, _, single, _ in types)
    print(f'Checked signed means on {checked:,} partial bijections, including completed cycles and 0 or 1 ports after splicing.')
