"""Check the simultaneous anchor repair on reproducible random inputs."""
from collections import deque
from random import Random


def matching(labels):
    labels = list(labels)
    return {a: b for u, v in zip(labels[::2], labels[1::2])
            for a, b in ((u, v), (v, u))}


def components(x, y):
    seen = set()
    for start in x:
        if start in seen:
            continue
        cycle = []
        a = start
        while a not in seen:
            b = y[a]
            cycle.extend((a, b))
            seen.update((a, b))
            a = x[b]
        yield cycle


def repair(x, anchors, protected):
    x = dict(x)
    n = len(x)
    cuts = []
    parity_repairs = 0
    for y in anchors:
        cycles = list(components(x, y))
        giant = max(cycles, key=len)
        if len(giant) * 10 <= 9 * n:
            cut = set()
            for cycle in cycles:
                if len(cycle) * 10 >= n:
                    cut = set(cycle)
                    break
            if not cut:
                for cycle in cycles:
                    cut.update(cycle)
                    if len(cut) * 10 >= n:
                        break
        else:
            cells = {v: (tuple(v in c for c in cuts), protected.get(v))
                     for v in x}
            q = len(set(cells.values()))
            assert q <= 2 ** len(cuts) + len(set(protected.values()))
            arc = giant[:2 * (len(giant) // 4)]
            cut = set(arc)
            start, end = cells[arc[0]], cells[arc[-1]]
            graph = {c: [] for c in cells.values()}
            for u, v in zip(arc[::2], arc[1::2]):
                graph[cells[u]].append((cells[v], u, v))
                graph[cells[v]].append((cells[u], u, v))
            parent = {start: None}
            queue = deque([start])
            while end not in parent:
                cell = queue.popleft()
                for c, u, v in graph[cell]:
                    if c not in parent:
                        parent[c] = (cell, u, v)
                        queue.append(c)
            if end != start:
                parity_repairs += 1
            while end != start:
                end, u, v = parent[end]
                cut.difference_update((u, v))
            crossed = {}
            for u in cut:
                v = x[u]
                if v not in cut:
                    inside, outside = crossed.setdefault(cells[u], ([], []))
                    inside.append(u)
                    outside.append(v)
            previous = x.copy()
            for inside, outside in crossed.values():
                assert len(inside) % 2 == 0
                x.update(matching(inside))
                x.update(matching(outside))
            assert sum(x[v] != previous[v] for v in x) <= 4 * q
        assert n <= len(cut) * 10 <= 9 * n
        cuts.append(cut)
        for a, c in zip(anchors, cuts):
            assert all(a[v] in c and x[v] in c for v in c)
        assert all(x[v] in protected and protected[x[v]] == protected[v]
                   for v in protected)
        assert all(v != x[v] and x[x[v]] == v for v in x)
    return x, parity_repairs


def main():
    rng = Random(286057)
    different_boundary_cells = 0
    trials = 0
    for n, p, s in [(32, 3, 0), (64, 3, 4), (128, 5, 0), (256, 5, 12)]:
        for trial in range(250):
            labels = list(range(n))
            rng.shuffle(labels)
            x = matching(labels)
            protected = {v: i // 2 for i, v in enumerate(labels[:2 * s])}
            anchors = []
            for i in range(p):
                if i == 0 and trial % 2 == 0:
                    # Re-pair the original edge endpoints as one Hamiltonian cycle.
                    anchors.append(matching(labels[1:] + labels[:1]))
                else:
                    rng.shuffle(labels)
                    anchors.append(matching(labels))
            final, parity_repairs = repair(x, anchors, protected)
            different_boundary_cells += parity_repairs
            assert all(max(map(len, components(final, y))) * 10 <= 9 * n
                       for y in anchors)
            r = 2 * (2**p - 1 + p * s)
            assert sum(x[v] != final[v] for v in x) <= 2 * r
            trials += 1
    assert different_boundary_cells > 0
    print(f"Passed {trials} trials with {different_boundary_cells} nontrivial parity repairs.")


if __name__ == "__main__":
    main()
