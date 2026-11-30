"""Finite check of the colored-cycle repair in HelfgottRectangleCorruption.html."""

from math import ceil
from random import Random


def edge(color, u, v):
    return color, min(u, v), max(u, v)


def short_cycles(layers, horizon):
    cycles = set()

    def visit(root, path, edges):
        u = path[-1]
        for color, matching in enumerate(layers):
            v = matching[u]
            step = edge(color, u, v)
            if step in edges:
                continue
            if v == root and len(path) >= 2:
                cycles.add(frozenset((*edges, step)))
            elif len(path) < horizon and v > root and v not in path:
                visit(root, (*path, v), (*edges, step))

    for root in range(len(layers[0])):
        visit(root, (root,), ())
    return cycles


def vertices(edges):
    return {v for _, a, b in edges for v in (a, b)}


def neighborhood(layers, roots, radius):
    reached = set(roots)
    frontier = reached.copy()
    for _ in range(radius):
        frontier = {matching[u] for matching in layers for u in frontier} - reached
        reached.update(frontier)
    return reached


def complete(size, colors, blocks, pins, rng):
    layers = [[-1] * size for _ in range(colors)]
    for color, u, v in pins:
        assert layers[color][u] in (-1, v)
        assert layers[color][v] in (-1, u)
        layers[color][u] = v
        layers[color][v] = u
    for matching in layers:
        for block in blocks:
            free = [u for u in sorted(block) if matching[u] < 0]
            assert len(free) % 2 == 0
            rng.shuffle(free)
            for u, v in zip(free[::2], free[1::2]):
                matching[u], matching[v] = v, u
    return layers


def repair(original, horizon, rng):
    colors, size = len(original), len(original[0])
    target = short_cycles(original, horizon)
    roots = vertices(step for cycle in target for step in cycle)
    interior = neighborhood(original, roots, horizon - 1)
    pins = {
        edge(color, u, matching[u])
        for color, matching in enumerate(original)
        for u in interior
    }
    protected = vertices(pins)
    block_size = 2 * ceil(size / 4)
    assert len(protected) <= block_size
    free = sorted(set(range(size)) - protected)
    first = protected | set(free[:block_size - len(protected)])
    blocks = [first, set(range(size)) - first]
    layers = complete(size, colors, blocks, pins, rng)
    cycles = short_cycles(layers, horizon)
    switches = 0
    while extra := cycles - target:
        cycle = next(iter(extra))
        color, u, v = next(iter(cycle - pins))
        block = next(block for block in blocks if u in block)
        excluded = protected | neighborhood(layers, {u, v}, horizon)
        excluded |= vertices(step for short in cycles for step in short)
        matching = layers[color]
        a = next(w for w in sorted(block) if w not in excluded and matching[w] not in excluded)
        b = matching[a]
        matching[u], matching[a] = a, u
        matching[v], matching[b] = b, v
        updated = short_cycles(layers, horizon)
        assert target <= updated < cycles
        cycles = updated
        switches += 1
    assert all(layers[color][u] == v for color, u, v in pins)
    assert all(matching[u] in block for block in blocks for matching in layers for u in block)
    return layers, target, switches


def triangle_embeddings(layers):
    """Ordered rainbow triangles in colors 0, 1, 2."""
    return {
        (u, v, w)
        for u, v in enumerate(layers[0])
        if (w := layers[1][v]) != u and layers[2][w] == u
    }


def main():
    rng = Random(286057)
    size, colors, horizon = 4000, 4, 3
    total_switches = 0
    for _ in range(4):
        original = complete(size, colors, [set(range(size))], set(), rng)
        repaired, target, switches = repair(original, horizon, rng)
        assert short_cycles(repaired, horizon) == target
        assert triangle_embeddings(original) == triangle_embeddings(repaired)
        total_switches += switches
    assert total_switches > 0
    print(f"Verified 4 balanced-cut repairs with {total_switches} switches.")


if __name__ == "__main__":
    main()
