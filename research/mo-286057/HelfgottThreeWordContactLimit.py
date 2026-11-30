"""Exact checks for the word-volume bounds, tree example and closed cuts."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb


def volume(m):
    return 2 * 9**m - 1


def dictionary(m):
    """Reduced words ending in 0 with at most m letters of either paid color."""
    def extend(word, left, right):
        if word[-1] == 0:
            yield word
        for color, remaining in ((0, 1), (1, left), (2, right)):
            if color != word[-1] and remaining:
                yield from extend(word + (color,), left - (color == 1),
                                  right - (color == 2))

    for first in (0, 1, 2):
        if first == 0 or m:
            yield from extend((first,), m - (first == 1), m - (first == 2))


def tree_check(m):
    balanced = [w for w in dictionary(m)
                if w[0] != 0 and w.count(1) == w.count(2) == m]
    assert len(balanced) * (m + 1) >= 4 * 9**(m - 1)
    length = Counter(map(len, balanced)).most_common(1)[0][0]
    words = [w for w in balanced if len(w) == length]
    assert len(words) * 4 * m * (m + 1) >= 4 * 9**(m - 1)

    maps = [{} for _ in range(3)]

    def pair(color, a, b):
        assert a != b and a not in maps[color] and b not in maps[color]
        maps[color][a] = b
        maps[color][b] = a

    seed = (0, 1)
    pair(0, *seed)
    next_vertex = len(seed)
    leaves = set()
    for start in seed:
        for word in words:
            v = maps[0][start]
            for color in word[-2::-1]:
                if v not in maps[color]:
                    pair(color, v, next_vertex)
                    next_vertex += 1
                v = maps[color][v]
            assert v not in leaves
            leaves.add(v)

    if next_vertex % 2:
        next_vertex += 1
    for color, partners in enumerate(maps):
        missing = [v for v in range(next_vertex) if v not in partners]
        for a, b in zip(missing[::2], missing[1::2]):
            pair(color, a, b)
    for start in seed:
        for word in words:
            v = start
            for color in reversed(word):
                v = maps[color][v]
            assert v in leaves
    # Verify the image union, including the start's zero step, exactly.
    reached = set()
    for w in words:
        for start in seed:
            v = start
            for color in reversed(w):
                v = maps[color][v]
            reached.add(v)
    assert reached == leaves
    return len(words), next_vertex, len(reached)


def matching_closed_check(n):
    def matchings(vertices):
        if not vertices:
            yield ()
            return
        a, *rest = vertices
        for b in rest:
            for sub in matchings([v for v in rest if v != b]):
                yield ((a, b),) + sub

    family = list(matchings(list(range(n))))
    for size in range(2, n, 2):
        for vertices in combinations(range(n), size):
            cut = set(vertices)
            closed = sum(all((a in cut) == (b in cut) for a, b in matching)
                         for matching in family)
            assert Fraction(closed, len(family)) == Fraction(
                comb(n // 2, size // 2), comb(n, size))
        assert comb(n, size) >= comb(n // 2, size // 2)**2


def floor_check():
    @cache
    def completions(zeros, ones, twos, last):
        counts = (zeros, ones, twos)
        if not any(counts):
            return int(last == 0)
        return sum(
            completions(*(n - (index == color)
                          for index, n in enumerate(counts)), color)
            for color, count in enumerate(counts) if count and color != last
        )

    words = completions(34, 25, 25, -1)
    assert words == 17_958_330_518_897_452_882_200
    cap = Fraction(17, 16)

    def energy(inverse_share):
        return cap - 1 + (inverse_share - cap) / words

    single = energy(10**21)
    pooled = energy(5 * 10**20)
    floor = 1 - 9 * pooled - single
    assert single > Fraction(1, 9)
    assert floor > Fraction(6873, 100_000)
    assert 10 * Fraction(10**18 - 1, words) < Fraction(557, 10**6)
    print(f"Length-84 dictionary: {words:,}. Two-seed floor: {float(floor):.8%}")


if __name__ == "__main__":
    for m in range(1, 6):
        words = list(dictionary(m))
        assert len(words) == len(set(words)) <= volume(m)
        result = tree_check(m)
        print(f"m={m}  dictionary={len(words)}  bound={volume(m)}"
              f"  tree(words, vertices, reached)={result}")
    for n in (4, 6, 8):
        matching_closed_check(n)
    print("Closed-cut formula exhaustively checked through N=8.")
    floor_check()
