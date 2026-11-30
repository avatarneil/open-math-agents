"""Independent finite checks for the seeded interpolation audit (stdlib only)."""

from collections import Counter, deque
from fractions import Fraction
from itertools import permutations
from random import Random


def cells(*sizes):
    return [index for index, size in enumerate(sizes) for _ in range(size)]


def inverse(perm):
    result = [0] * len(perm)
    for source, target in enumerate(perm):
        result[target] = source
    return result


def startup():
    counts = Counter()
    # Enumerate the block-pair/triple incidence graph on both odd and even orders.
    for left, right in [(cells(2, 3), cells(2, 3)),
                        (cells(3, 3), cells(2, 2, 2)),
                        (cells(2, 2, 3), cells(2, 3, 2))]:
        n = len(left)
        for perm in permutations(range(n)):
            graph = {}
            for label, source in enumerate(perm):
                old, fresh = (0, left[label]), (1, right[source])
                graph.setdefault(old, []).append((fresh, label))
                graph.setdefault(fresh, []).append((old, label))
            for root in {(0, cell) for cell in left}:
                seen, edges = {root}, set()
                queue = deque([root])
                first_collision = None
                while queue:
                    for next_cell, edge in graph[queue.popleft()]:
                        if edge in edges:
                            continue
                        edges.add(edge)
                        if next_cell in seen:
                            if first_collision is None:
                                first_collision = len(edges)
                        else:
                            seen.add(next_cell)
                            queue.append(next_cell)
                assert first_collision is not None
                if len(edges) < 6:
                    assert len(seen) <= 4 and first_collision <= 4
                    counts['short roots'] += 1
                counts['all roots'] += 1
    return counts


def paired_walk(perm, inv, old, fresh, succ, ports, marked, u, root, ranks):
    # The walker sees a full permutation, but records only the assignments it uses.
    known_source, known_old = set(), set()
    seen_old, seen_fresh = {old[root]}, set()
    first_mark = 0 if old[root] in marked else None
    collision = None
    steps = 0

    def query(source, target, backward):
        nonlocal first_mark, collision, steps
        new = source not in known_source
        assert new == (target not in known_old)
        steps += 1
        if collision is None:
            assert new
        if backward:
            if fresh[source] in seen_fresh and collision is None:
                collision = steps
            seen_fresh.add(fresh[source])
        else:
            piece = old[target]
            if piece in seen_old and collision is None:
                collision = steps
            if piece in marked and first_mark is None:
                assert new and piece not in seen_old and steps != collision
                first_mark = steps
            seen_old.add(piece)
        known_source.add(source)
        known_old.add(target)

    def departure(x, branch, i):
        options = [z for z in ports[old[x]] if z != x]
        return options[ranks[branch][i] % len(options)]

    def advance(z):
        a = inv[z]
        query(a, z, True)
        b = succ[a]
        y = perm[b]
        query(b, y, False)
        return y

    def finish(z, branch, i):
        for j in range(i, len(ranks[branch])):
            y = advance(z)
            if len(ports[old[y]]) < u:
                return None
            if j + 1 < len(ranks[branch]):
                z = departure(y, branch, j + 1)
        return y

    if len(ports[old[root]]) < u:
        return 'killed'
    x = root
    for i in range(len(ranks[0])):
        a, b = (departure(x, branch, i) for branch in (0, 1))
        if a != b:
            first = finish(a, 0, i)
            if first is None:
                return 'killed'
            second = finish(b, 1, i)
            if second is None:
                return 'killed'
            break
        x = advance(a)
        if len(ports[old[x]]) < u:
            return 'killed'
    else:
        i = None
        first = second = x

    assert len(known_source) <= 4 * len(ranks[0])
    if old[first] not in marked or old[second] not in marked:
        return 'miss'
    assert first_mark is not None
    if collision is None:
        return 'clean agreement' if i is None else 'clean split'
    return 'mark first' if first_mark < collision else 'collision first'


def setup(old_sizes, fresh_sizes):
    old, fresh = cells(*old_sizes), cells(*fresh_sizes)
    ports = [[i for i, cell in enumerate(old) if cell == j]
             for j in range(len(old_sizes))]
    succ = []
    for i, cell in enumerate(fresh):
        block = [j for j, value in enumerate(fresh) if value == cell]
        succ.append(block[(block.index(i) + 1) % len(block)])
    return old, fresh, succ, ports


def direct_hit(perm, inv, case, marked, u, root, ranks):
    old, _, succ, ports = case
    for rank in ranks:
        if len(ports[old[root]]) < u:
            return False
        choices = [z for z in ports[old[root]] if z != root]
        root = perm[succ[inv[choices[rank % len(choices)]]]]
    return old[root] in marked


def check_record(perm, inv, case, marked, u, root, ranks):
    category = paired_walk(perm, inv, *case, marked, u, root, ranks)
    direct = all(direct_hit(perm, inv, case, marked, u, root, choices)
                 for choices in ranks)
    assert direct == (category not in ('miss', 'killed'))
    return category


def reference_bound(n, s, h, u):
    mark = Fraction(s, n - 4 * h)
    collision = Fraction(4 * h * 2 * u * (2 * h + 1), n - 4 * h)
    return (mark ** 2, mark / (u - 1) ** h,
            (2 * h + 1) * mark * collision, 2 * h * mark * collision)


def exact_experiment():
    # Outdegree two on good blocks, so all four rank pairs are equally likely.
    case = setup((3, 3, 1), (2, 2, 3))
    counts = Counter()
    for perm in permutations(range(7)):
        inv = inverse(perm)
        for root in range(7):
            for a in range(2):
                for b in range(2):
                    counts[check_record(perm, inv, case, {0}, 3, root,
                                        ((a,), (b,)))] += 1
    total = sum(counts.values())
    for key, bound in zip(('clean split', 'clean agreement', 'mark first',
                           'collision first'), reference_bound(7, 3, 1, 3)):
        assert Fraction(counts[key], total) <= bound
    return counts


def two_step_experiment():
    case = setup((9, 9, 9, 9, 9, 9, 9, 1), (2,) * 32)
    rng = Random(286057)
    counts = Counter()
    for _ in range(30000):
        perm = rng.sample(range(64), 64)
        ranks = tuple(tuple(rng.randrange(8) for _ in range(2)) for _ in range(2))
        counts[check_record(perm, inverse(perm), case, {0, 1}, 9,
                            rng.randrange(64), ranks)] += 1
    assert all(counts[key] for key in ('clean split', 'clean agreement',
                                      'collision first', 'mark first', 'killed'))
    return counts


if __name__ == '__main__':
    print('Startup incidence BFS:', dict(startup()))
    print('Exhaustive seven-label one-step records:', dict(exact_experiment()))
    print('Deterministic 64-label two-step sample:', dict(two_step_experiment()))
