"""Exact finite checks for same-cell word endpoints and bad marked records."""

from fractions import Fraction
from itertools import combinations, permutations
from math import comb

from HelfgottAllLengthSeedWords import explicit_dictionary


def blocks_of(mapping):
    unseen = set(range(len(mapping)))
    blocks = []
    while unseen:
        start = min(unseen)
        block = []
        point = start
        while point in unseen:
            block.append(point)
            unseen.remove(point)
            point = mapping[point]
        blocks.append(tuple(block))
    return blocks


def matching_orbit(base):
    orbit = set()
    for image in permutations(range(len(base))):
        candidate = [0] * len(base)
        for x, y in enumerate(base):
            candidate[image[x]] = image[y]
        orbit.add(tuple(candidate))
    return orbit


def inspect(base):
    n = len(base)
    blocks = blocks_of(base)
    cell = {x: i for i, block in enumerate(blocks) for x in block}
    words = sorted(explicit_dictionary(1))
    prefixes = sorted({w[:i] for w in words for i in range(len(w) + 1)}, key=len)
    trials = [(w, v, {w[:i] for i in range(len(w)+1)} |
               {v[:i] for i in range(len(v)+1)}) for w, v in combinations(words, 2)]
    d = len(blocks[0])
    eligible = [i for i, block in enumerate(blocks) if len(block) == d]
    h = len(eligible)
    m = min(2, h - 1) if h > 1 else 1
    chosen = set(eligible[:m])
    numerator = prediction = 0
    orbit = matching_orbit(base)
    for first in orbit:
        for second in orbit:
            maps = [base, first, second]
            for root in range(n):
                labels = {(): root}
                for p in prefixes[1:]:
                    labels[p] = maps[p[-1]][labels[p[:-1]]]
                counts = [0] * n
                for w in words:
                    counts[labels[w]] += 1
                same_pairs = sum(sum(counts[x] for x in b)**2 for b in blocks)
                assert same_pairs <= max(map(len, blocks)) * sum(v*v for v in counts)
                for w, v, vertices in trials:
                    if len({labels[p] for p in vertices}) == len(vertices):
                        continue
                    i, j = cell[labels[w]], cell[labels[v]]
                    numerator += int(i in chosen and j in chosen)
                    if i not in eligible or j not in eligible:
                        continue
                    if i == j:
                        prediction += m * max(h - 1, 1)
                    elif h > 1:
                        prediction += m*(m-1)
    assert numerator * h * max(h - 1, 1) == prediction
    print(f"Verified orbit identity at N={n} over {len(orbit)**2} reference pairs.")


if __name__ == "__main__":
    inspect((1, 0, 3, 2, 5, 4))
    inspect((1, 0, 3, 4, 2))
    # Hypergeometric probabilities for two specified blocks of the same type.
    for h in range(2, 13):
        for m in range(1, h+1):
            subsets = list(combinations(range(h), m))
            hit = sum(0 in s and 1 in s for s in subsets)
            assert Fraction(hit, comb(h, m)) == Fraction(m*(m-1), h*(h-1))
            assert Fraction(hit, comb(h, m)) <= Fraction(m, h)**2
    upper = Fraction(17, 16)
    assert 1 + 12 * upper**2 < 15 and 4 + 12 * upper**2 < 18
    loss = 9 * (Fraction(15, 299000) + Fraction(18, 3996))
    assert Fraction(7, 16) - loss > Fraction(39, 100)
    assert Fraction(247, 256) - loss > Fraction(92, 100)
    assert Fraction(255, 256) - Fraction(4000, 300000) > Fraction(92, 100)
    print("Verified the 39% and 92% floors.")
