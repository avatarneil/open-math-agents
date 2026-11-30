"""Check simultaneous sign repair on explicit cycles and certify the probability margins."""

from collections import defaultdict
from fractions import Fraction
from random import Random


def check_repair(order, pools):
    """Begin with one cycle in cyclic label order; impose an odd correction per pool."""
    m = order // 2
    tree_size = 1 << (m - 1).bit_length()
    flips = []
    candidates = defaultdict(dict)
    difficult = set()
    for pool_index, pool in enumerate(pools):
        pool = sorted(pool)
        by_edge = {}
        for vertex in pool:
            edge = vertex // 2
            if edge in by_edge:
                flips.append((vertex, by_edge[edge]))
                break
            by_edge[edge] = vertex
        else:
            difficult.add(pool_index)
            nodes = set()
            for a, b in zip(pool[::2], pool[1::2]):
                i, j = tree_size + a // 2, tree_size + b // 2
                while i != j:
                    i //= 2
                    j //= 2
                assert i not in nodes
                nodes.add(i)
                candidates[i][pool_index] = (a, b)
            assert len(nodes) == len(pool) // 2

    def edge_interval(node):
        depth = node.bit_length() - 1
        width = tree_size >> depth
        start = (node - (1 << depth)) * width
        return range(start, min(start + width, m))

    hidden = set()
    while difficult:
        active = {i: difficult.intersection(pairs) for i, pairs in candidates.items()}
        chosen = min(
            (i for i, new in active.items() if new),
            key=lambda i: (Fraction(len(edge_interval(i)), len(active[i])), i),
        )
        for pool_index in active[chosen]:
            flips.append(candidates[chosen][pool_index])
        hidden.update(edge_interval(chosen))
        difficult.difference_update(active[chosen])
    assert len(flips) == len(pools)
    perm = list(range(order))
    for a, b in flips:
        perm[a], perm[b] = perm[b], perm[a]
    # Red is conjugated; the blue matching joins consecutive red edges cyclically.
    def red(x):
        return perm[perm[x] ^ 1]

    def blue(x):
        return (x + (1 if x % 2 else -1)) % order

    outside = {v for v in range(order) if v // 2 not in hidden}
    if outside:
        reached = set()
        frontier = [min(outside)]
        while frontier:
            x = frontier.pop()
            if x not in reached:
                reached.add(x)
                frontier.extend((red(x), blue(x)))
        assert outside <= reached
    return bool(outside)


def check_margins():
    f = Fraction
    lower, upper, a = f(15, 16), f(17, 16), f(1, 100000)
    for theta, t in [(f(3, 100), f(89, 1000)), (f(283, 10000), f(999, 10000))]:
        rare = (1 - theta) ** 50 / (4 * (1 - a) ** 48 * (1 - a / theta) ** 2)
        rooted = upper**2 * (1 - theta) ** 101
        joint = (1 - rare) * lower**2 / upper
        chord = 1 - (1 - rooted / t) * (1 - (1 - t / (101 * theta)) ** 25)
        assert joint > chord
    theta = f(3, 100)
    ratio = upper * f(985, 1000) ** 50 / f(202125, 100000)
    rare = upper * (1 + f(98, 4000**2)) ** 50 - 1
    assert (upper**2 * (1 - theta) ** 101 + 101 * theta * ratio * rare) < f(991, 10000)


if __name__ == "__main__":
    check_margins()
    rng = Random(286057)
    nonvacuous = 0
    trials = 0
    for m in [31, 48, 100, 253, 500]:
        for _ in range(24):
            labels = [2 * i + rng.randrange(2) for i in range(m)]
            rng.shuffle(labels)
            pools = []
            while len(labels) >= 5:
                size = min(len(labels), rng.randrange(5, 21))
                pools.append(labels[:size])
                labels = labels[size:]
            nonvacuous += check_repair(2 * m, pools)
            trials += 1
    assert nonvacuous > trials // 2
    print(f"All three numerical margins passed. Of {trials} repairs, {nonvacuous} had exterior labels to test.")
