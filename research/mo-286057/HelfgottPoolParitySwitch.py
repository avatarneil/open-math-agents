"""Exhaustive checks for pool signs and alternating matching cycles."""
from collections import Counter
from itertools import permutations, product
from math import factorial


def matchings(vertices):
    if not vertices:
        yield ()
        return
    a, *tail = vertices
    for i, b in enumerate(tail):
        for rest in matchings(tail[:i] + tail[i + 1:]):
            yield ((a, b),) + rest


def sign_bit(images):
    return sum(a > b for i, a in enumerate(images) for b in images[i + 1:]) % 2


def pool_actions(pools, n):
    choices = [tuple(permutations(pool)) for pool in pools]
    for images in product(*choices):
        g = list(range(n))
        mask = 0
        for i, (pool, image) in enumerate(zip(pools, images)):
            mask |= sign_bit(image) << i
            for a, b in zip(pool, image):
                g[a] = b
        yield tuple(g), mask


def relabel(matching, g):
    return tuple(sorted(tuple(sorted((g[a], g[b]))) for a, b in matching))


def cycle_sizes(red, blue):
    adjacency = [[] for _ in range(2 * len(red))]
    for a, b in red + blue:
        adjacency[a].append(b)
        adjacency[b].append(a)
    unseen = set(range(len(adjacency)))
    sizes = []
    while unseen:
        stack = [unseen.pop()]
        size = 0
        while stack:
            x = stack.pop()
            size += 1
            for y in adjacency[x]:
                if y in unseen:
                    unseen.remove(y)
                    stack.append(y)
        sizes.append(size)
    return tuple(sorted(sizes, reverse=True))


def stabilizer_masks(blue, pools):
    pool_of = {x: i for i, pool in enumerate(pools) for x in pool}
    cross = Counter()
    basis = set()
    for a, b in blue:
        if a not in pool_of or b not in pool_of:
            continue
        i, j = sorted((pool_of[a], pool_of[b]))
        if i == j:
            basis.add(1 << i)
        else:
            cross[i, j] += 1
    basis.update((1 << i) | (1 << j) for (i, j), count in cross.items() if count >= 2)
    span = {0}
    for mask in basis:
        span |= {x ^ mask for x in span}
    return span


def partitions(length):
    if length == 0:
        yield ()
        return
    for prefix in partitions(length - 1):
        for label in range(max(prefix, default=-1) + 2):
            yield prefix + (label,)


def connected_counts(red, blue, pools):
    n = 2 * len(red)
    fixed = set(range(n)).difference(*pools)
    total = Counter()
    for partition in partitions(len(red)):
        block_count = max(partition) + 1
        block = {x: label for edge, label in zip(red, partition) for x in edge}
        target = [Counter(block[x] for x in pool) for pool in pools]
        mobius = (-1) ** (block_count - 1) * factorial(block_count - 1)
        for labels in product(range(block_count), repeat=len(blue)):
            assigned = {x: label for edge, label in zip(blue, labels) for x in edge}
            if any(assigned[x] != block[x] for x in fixed):
                continue
            if any(Counter(assigned[x] for x in pool) != counts
                   for pool, counts in zip(pools, target)):
                continue
            masks = {0: 1}
            for i, (pool, counts) in enumerate(zip(pools, target)):
                buckets = {label: iter([x for x in pool if block[x] == label])
                           for label in counts}
                canonical = [next(buckets[assigned[x]]) for x in pool]
                bit = sign_bit(canonical) << i
                ways = 1
                for size in counts.values():
                    ways *= factorial(size)
                if ways == 1:
                    masks = {mask ^ bit: count for mask, count in masks.items()}
                else:
                    masks = {mask ^ local: count * (ways // 2)
                             for mask, count in masks.items() for local in (0, 1 << i)}
            for mask, count in masks.items():
                total[mask] += mobius * count
    return +total


def bundle_example(k, length):
    """One pool, with a cycle of size length per fixed point of its permutation."""
    red, blue = [], []
    for port in range(k):
        path = (port,) + tuple(range(k + port * (length - 1), k + (port + 1) * (length - 1)))
        red.extend(zip(path[::2], path[1::2]))
        blue.extend(zip(path[1::2], path[2::2] + path[:1]))
    return tuple(red), tuple(blue)


def verify():
    checks = 0
    for n, pools in ((4, ((0, 1), (2, 3))), (6, ((0, 1, 2), (3, 4, 5))),
                     (6, ((0, 1, 2, 3),)), (6, ((0, 1), (2, 3)))):
        all_matchings = list(matchings(tuple(range(n))))
        actions = list(pool_actions(pools, n))
        for blue in all_matchings:
            orbit = [(relabel(blue, g), mask) for g, mask in actions]
            assert {mask for image, mask in orbit if image == blue} == stabilizer_masks(blue, pools)
            for red in all_matchings:
                expected = Counter(mask for image, mask in orbit if cycle_sizes(red, image) == (n,))
                assert connected_counts(red, blue, pools) == expected
                largest = Counter()
                for image, mask in orbit:
                    largest[mask] = max(largest[mask], cycle_sizes(red, image)[0])
                bound = max(largest.values())
                for pool in pools:
                    bound -= bound // len(pool)
                assert min(largest.values()) >= bound
                checks += 1
    for k in range(2, 8):
        for length in (4, 8, 20):
            red, blue = bundle_example(k, length)
            largest = Counter()
            for g, mask in pool_actions((tuple(range(k)),), k * length):
                largest[mask] = max(largest[mask], cycle_sizes(red, relabel(blue, g))[0])
            assert largest[(k - 1) % 2] == k * length
            assert largest[k % 2] == (k - 1) * length
    for k in range(2, 6):
        red = tuple((i, i + k) for i in range(k))
        pools = (tuple(range(k)), tuple(range(k, 2 * k)))
        hamiltonian_masks = {
            mask for g, mask in pool_actions(pools, 2 * k)
            if cycle_sizes(red, relabel(red, g)) == (2 * k,)
        }
        assert hamiltonian_masks == {mask for mask in range(4) if bin(mask).count('1') % 2 == (k - 1) % 2}
    print(f'{checks} exhaustive matching-pair checks, 18 sharp-loss instances, and 4 diagonal cases passed.')


if __name__ == '__main__':
    verify()
