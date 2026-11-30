#!/usr/bin/env python3
"""Exhaustive transporter checks, including the direct triple-image lift."""

from argparse import ArgumentParser
from collections import Counter
from itertools import permutations
from math import factorial


def falling(n, k):
    return factorial(n) // factorial(n - k)


def image(partition, permutation):
    return tuple(sorted(tuple(sorted(permutation[x] for x in block))
                        for block in partition))


def source_representatives(partition):
    """Represent each subset of pinned source labels up to its stabilizer."""
    representatives = {}
    n = sum(map(len, partition))
    for mask in range(1 << n):
        subset = tuple(x for x in range(n) if mask & (1 << x))
        profile = tuple(sorted((len(block), sum(x in subset for x in block))
                               for block in partition))
        representatives.setdefault(profile, subset)
    return representatives.values()


def compatible_count(partition, sources, targets, target_partition):
    """Predict the number of extendible bijections in a transporter fiber."""
    pins = dict(zip(sources, targets))
    target_block = {x: block for block in target_partition for x in block}
    assigned = set()
    count = 1
    remaining = Counter(map(len, partition))
    for block in partition:
        pinned = [pins[x] for x in block if x in pins]
        if not pinned:
            continue
        destination = target_block[pinned[0]]
        if (len(destination) != len(block) or destination in assigned
                or any(target_block[y] != destination for y in pinned)):
            return 0
        assigned.add(destination)
        remaining[len(block)] -= 1
        count *= factorial(len(block) - len(pinned))
    for size, blocks in remaining.items():
        count *= factorial(blocks) * factorial(size) ** blocks
    return count


def run(partition):
    n = sum(map(len, partition))
    fibers = {}
    for permutation in permutations(range(n)):
        fibers.setdefault(image(partition, permutation), []).append(permutation)
    fiber_size = len(next(iter(fibers.values())))
    assert all(len(fiber) == fiber_size for fiber in fibers.values())
    checks = 0
    for sources in source_representatives(partition):
        width = len(sources)
        totals = Counter()
        block_counts = [sum(x in sources for x in block) for block in partition]
        touched_pairs = sum(len(block) == 2 and k > 0
                            for block, k in zip(partition, block_counts))
        for target_partition, fiber in fibers.items():
            actual = Counter(tuple(p[x] for x in sources) for p in fiber)
            totals.update(actual)
            for targets in permutations(range(n), width):
                predicted = compatible_count(partition, sources, targets,
                                             target_partition)
                assert actual[targets] == predicted
                if predicted and all(len(block) <= 2 for block in partition):
                    assert predicted * 2**touched_pairs * falling(n // 2, touched_pairs) == fiber_size
                checks += 1
        assert len(totals) == falling(n, width)
        assert set(totals.values()) == {factorial(n - width)}
    return checks


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--max-order", type=int, default=7)
    args = parser.parse_args()
    total = 0
    for n in range(2, args.max_order + 1):
        pairs = [(x, x + 1) for x in range(0, n - 1, 2)]
        partitions = [("pairs", pairs)] if n % 2 == 0 else [
            ("pairs and singleton", pairs + [(n - 1,)]),
            ("pairs and triple", pairs[:-1] + [pairs[-1] + (n - 1,)])]
        for label, partition in partitions:
            checks = run(partition)
            print(f"N={n}, {label}: {checks:,} counts", flush=True)
            total += checks
    print(f"Total: {total:,} exact checks")


if __name__ == "__main__":
    main()
