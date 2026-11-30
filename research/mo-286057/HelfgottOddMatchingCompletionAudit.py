"""Exhaustive small-order checks for minimum-crossing completions."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb


def matchings(labels):
    if not labels:
        yield ()
        return
    first, *rest = labels
    for endpoint in rest:
        reduced = tuple(vertex for vertex in rest if vertex != endpoint)
        for tail in matchings(reduced):
            yield ((first, endpoint),) + tail


def components(size, red, blue):
    neighbors = [[] for _ in range(size)]
    for first, second in red + blue:
        neighbors[first].append(second)
        neighbors[second].append(first)
    unseen = set(range(size))
    sizes = []
    while unseen:
        stack = [unseen.pop()]
        count = 0
        while stack:
            count += 1
            for neighbor in neighbors[stack.pop()]:
                if neighbor in unseen:
                    unseen.remove(neighbor)
                    stack.append(neighbor)
        sizes.append(count)
    return sorted(sizes)


def crossings(matching, cut):
    return sum((first in cut) != (second in cut) for first, second in matching)


def h(index):
    return Fraction(comb(2 * index, index), 4**index)


def check(a, b, threshold):
    size = a + b
    cut = set(range(a))
    slice_matchings = [
        matching
        for matching in matchings(tuple(range(size)))
        if crossings(matching, cut) == 1
    ]
    histogram = Counter()
    for red, blue in product(slice_matchings, repeat=2):
        orders = components(size, red, blue)
        largest = orders[-1]
        if largest <= threshold * size:
            continue
        histogram[largest] += 1
        if a == b == 3:
            count = sum(
                crossings(red, side) == crossings(blue, side) == 1
                for side in map(set, combinations(range(size), a))
            )
            assert count == largest * 2 ** (len(orders) - 1)
    first, second = (a + 1) // 2, (b + 1) // 2
    denominator = 4 * first * second * h(first) * h(second)
    for order in range(size, int(size * threshold), -2):
        assert Fraction(histogram[order], len(slice_matchings) ** 2) == 1 / denominator
    probability = Fraction(sum(histogram.values()), len(slice_matchings) ** 2)
    print(f"{a}+{b}, c={threshold}: {dict(sorted(histogram.items()))}, P={probability}")


if __name__ == "__main__":
    check(3, 3, Fraction(1, 2))
    check(3, 5, Fraction(5, 8))
    check(5, 5, Fraction(3, 5))
    check(5, 5, Fraction(9, 10))
