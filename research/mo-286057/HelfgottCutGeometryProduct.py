"""Exact finite check of the block product trace, using the fourth power."""

from fractions import Fraction
from itertools import product


def matchings(vertices):
    if not vertices:
        yield ()
        return
    x, *remaining = vertices
    for y in remaining:
        for rest in matchings([v for v in remaining if v != y]):
            yield ((x, y), *rest)


def multiply(a, b):
    return [[sum(x * y for x, y in zip(row, column)) for column in zip(*b)]
            for row in a]


def fourth_power(partition, matching):
    size = max(partition) + 1
    matrix = [[0] * size for _ in range(size)]
    for x, y in matching:
        i, j = partition[x], partition[y]
        matrix[i][j] += 1
        matrix[j][i] += 1
    square = multiply(matrix, matrix)
    return multiply(square, square)


def closed(matching, subset):
    return all((x in subset) == (y in subset) for x, y in matching)


def block_unions(partition):
    return {frozenset(v for v, block in enumerate(partition) if bits[block])
            for bits in product((0, 1), repeat=max(partition) + 1)}


def check():
    p = (0, 0, 1, 1, 2, 2, 3, 3)
    q = (0, 0, 1, 2, 1, 2, 3, 3)
    d = 2
    h = 4
    k = 4
    matching_list = list(matchings(range(len(p))))
    cuts = block_unions(p) & block_unions(q)
    cuts = [cut for cut in cuts if 0 < len(cut) < len(p) and 0 in cut]
    overlap = [[sum(x == i and y == j for x, y in zip(p, q))
                for j in range(h)] for i in range(h)]
    overlap_trace = Fraction(sum(x * x for row in overlap for x in row), d**2) - 1
    left = [multiply(multiply(list(zip(*overlap)), fourth_power(p, m)), overlap)
            for m in matching_list]
    right = [fourth_power(q, m) for m in matching_list]
    witnesses = [{i for i, cut in enumerate(cuts) if closed(m, cut)}
                 for m in matching_list]
    denominator = d**(2 * k + 2)
    trace_total = 0
    covered = 0
    for i, j in product(range(len(matching_list)), repeat=2):
        # The block matrices are symmetric. The overlap is unnormalized.
        numerator = sum(x * y for a, b in zip(left[i], right[j])
                        for x, y in zip(a, b)) - denominator
        assert numerator >= 0
        if witnesses[i] & witnesses[j]:
            covered += 1
            assert numerator >= denominator
        trace_total += numerator

    count = len(matching_list)
    beta = (Fraction(sum(sum(a[i][i] for i in range(h)) for a in right),
                     count * d**k) - 1) / (h - 1)
    assert Fraction(trace_total, denominator * count**2) == beta**2 * overlap_trace
    assert 0 < covered < count**2
    print(f"{count**2} pairs checked, {covered} covered, "
          f"mean product trace = {beta**2 * overlap_trace}")


if __name__ == "__main__":
    check()
