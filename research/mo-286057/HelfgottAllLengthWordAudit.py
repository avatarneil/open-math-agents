"""Exact word counts and exhaustive five-label transcript checks."""
from fractions import Fraction
from functools import cache
from itertools import permutations
from math import comb, perm


def dictionary(t):
    def visit(word, left):
        if not word or word[-1]:
            yield word
        if not word or word[-1]:
            yield from visit(word + (0,), left)
        for color in (1, 2):
            if left[color - 1] and (not word or word[-1] != color):
                remaining = list(left)
                remaining[color - 1] -= 1
                yield from visit(word + (color,), tuple(remaining))
    return list(visit((), (t, t)))


@cache
def count(a, b, last):
    total = int(last != 0)
    if last != 0:
        total += count(a, b, 0)
    if a and last != 1:
        total += count(a - 1, b, 1)
    if b and last != 2:
        total += count(a, b - 1, 2)
    return total


def geodesic(u, v):
    split = next((i for i, pair in enumerate(zip(u, v))
                  if pair[0] != pair[1]), min(len(u), len(v)))
    return u[split:] + v[split:]


def check_words():
    for t in range(1, 5):
        words = dictionary(t)
        assert len(set(words)) == len(words) == count(t, t, -1)
        odd_switch_count = sum(
            8 * (comb(t - 1, j) * 2**j)**2 for j in range(t)
        )
        assert t * odd_switch_count >= 8 * 9**(t - 1)
        assert len(words) >= odd_switch_count
        for u in words:
            missing = [0, 0]
            for v in words:
                if u == v:
                    continue
                colors = set(geodesic(u, v))
                assert colors & {1, 2}
                for c in (1, 2):
                    missing[c - 1] += c not in colors
            assert max(missing) <= (4*t + 2) * (4*t + 3)
        print(f"t={t}: {len(words):,} words, {odd_switch_count:,} balanced odd-switch words")
    print(f"t=25: {count(25, 25, -1):,} words")


def conjugate(successor, permutation):
    image = [None] * len(successor)
    for source, target in enumerate(permutation):
        image[target] = permutation[successor[source]]
    return image


def check_transcripts():
    n = 5
    labels = range(n)
    successor = (1, 0, 3, 4, 2)
    seed = {0, 1}
    words = dictionary(1)
    orders = list(permutations(labels))
    images = [conjugate(successor, p) for p in orders]
    # Integer weights with mean 80, in [75, 85], for two independent laws.
    weights = [85 if p[0] in seed else 75 if p[0] in {2, 3} else 80
               for p in orders]
    assert sum(weights) == 80 * len(orders)

    pairs = [(u, v, sorted({w[:i] for w in (u, v)
                           for i in range(len(w) + 1)}, key=lambda w: (len(w), w)))
             for i, u in enumerate(words) for v in words[i+1:]]
    totals = [[0] * 6 for _ in pairs]
    nodes = sorted({node for _, _, tree in pairs for node in tree},
                   key=lambda w: (len(w), w))
    for i, first in enumerate(images):
        for j, second in enumerate(images):
            maps = (successor, first, second)
            for root in labels:
                trace = {(): root}
                for node in nodes[1:]:
                    trace[node] = maps[node[-1]][trace[node[:-1]]]
                for (u, v, tree), total in zip(pairs, totals):
                    good = len({trace[node] for node in tree}) == len(tree)
                    marked = trace[u] in seed
                    double = marked and trace[v] in seed
                    total[0] += good and double
                    total[1] += marked and not good
                    if good and double:
                        total[2] += weights[i]
                        total[3] += weights[j]
                        total[4] += weights[i] * weights[j]
                    total[5] += marked
    denominator = n * len(orders)**2
    for (u, v, tree), total in zip(pairs, totals):
        edges = [sum(bool(w) and w[-1] == c for w in tree) for c in range(3)]
        # Independently enumerate injective target embeddings and source pairs.
        target_count = 0
        for assignment in permutations(labels, len(tree)):
            target = dict(zip(tree, assignment))
            if target[u] in seed and target[v] in seed and all(
                target[w] == successor[target[w[:-1]]]
                for w in tree if w and w[-1] == 0
            ):
                target_count += 1
        predicted = Fraction(target_count, n)
        for e in edges[1:]:
            source_count = sum(
                len(set(starts + tuple(successor[x] for x in starts))) == 2*e
                for starts in permutations(labels, e)
            )
            predicted *= Fraction(source_count, perm(n, 2*e))
        assert predicted == Fraction(total[0], denominator)
        assert total[5] * n == len(seed) * denominator
        assert total[1] <= total[5]
        assert abs(total[4] - 80*(total[2]+total[3]) + 80**2*total[0]) <= 25*total[0]
    print(f"n={n}: {denominator:,} realizations per pair, {len(pairs)} pairs")


if __name__ == "__main__":
    check_words()
    check_transcripts()
