"""Exact checks for the lower-tuple coset construction. Uses Python's standard library."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, factorial, perm, prod


def check_dimension():
    size = 2**54
    ratio = prod(1 - Fraction(2**i, size) for i in range(50))
    ratio *= 1 - Fraction(2500, size)
    ratio *= 1 - Fraction(comb(100, 2), size - 101)
    assert ratio > Fraction(15, 16)
    min_pairs = 2**16
    min_order = 2**71
    padded = prod(1 - Fraction(2**i, size) for i in range(50))
    padded *= Fraction(min_pairs, min_pairs + 1)**50
    padded *= 1 - Fraction(2500, min_order)
    padded *= 1 - Fraction(4950, 2*min_pairs*size - 101)
    assert padded > Fraction(15, 16)
    smaller = 2**53
    limit = prod(Fraction(smaller - 2**i, smaller - 1) for i in range(50))
    assert limit < Fraction(15, 16)
    for s in range(51):
        q = 100 - 2*s
        independent_ratio = Fraction(size, size - 2*s - 1)**s
        independent_ratio /= 1 - Fraction(comb(q, 2), size - 2*s - 1)
        assert independent_ratio < Fraction(17, 16)
    for k in range(2, 51):
        critical = 2 + Fraction(1, k-1)
        for p in (Fraction(2), critical, critical + Fraction(1, 10)):
            worst = max(-h + (p-2)*(s-h) for s in range(1, k+1) for h in range(1, s+1))
            assert worst == -1 + (p-2)*(k-1)
    print(f"Certified bounds (rounded): pure {float(ratio):.9f}, padded {float(padded):.9f}.")
    print(f"Dimension 53 limiting example: {float(limit):.9f}.")


def matchings(vertices):
    if not vertices:
        yield ()
        return
    root, *rest = vertices
    for i, partner in enumerate(rest):
        for tail in matchings(rest[:i] + rest[i+1:]):
            yield ((root, partner),) + tail


def coset_matchings(space, universe):
    cosets = {tuple(sorted(key ^ offset for offset in space)) for key in universe}
    for parts in product(*(matchings(cell) for cell in sorted(cosets))):
        yield tuple(sorted(edge for part in parts for edge in part))


def attainable_order(first, second):
    adjacency = defaultdict(set)
    for u, v in first + second:
        adjacency[u].add(v)
        adjacency[v].add(u)
    seen = {0}
    frontier = [0]
    while frontier:
        new = adjacency[frontier.pop()] - seen
        seen.update(new)
        frontier.extend(new)
    return len(seen)


def check_small_sampler():
    # Every binary plane on eight labels, every internal matching, and every lift.
    n = 8
    vertices = tuple(range(n))
    planes = {frozenset((0, a, b, a ^ b)) for a, b in combinations(vertices[1:], 2)}
    assert len(planes) == 7
    choices = {plane: tuple(coset_matchings(plane, vertices)) for plane in planes}
    counts = Counter(m for law in choices.values() for m in law)
    assert sum(counts.values()) == 7 * 9
    for first, second in product(planes, repeat=2):
        w = len({a ^ b for a in first for b in second})
        orders = [attainable_order(m1, m2) for m1, m2 in product(choices[first], choices[second])]
        assert max(orders) == w
    # Up to source-edge symmetries and reordering, these cover all types at widths 3 and 4.
    samples = ((0, 1, 2), (0, 2, 4), (0, 1, 2, 3), (0, 1, 2, 4), (0, 2, 4, 6))
    hist = {x: Counter() for x in samples}
    for pi in permutations(vertices):
        m = tuple(sorted(tuple(sorted((pi[i], pi[i+1]))) for i in range(0, n, 2)))
        weight = counts[m]
        for src in samples:
            hist[src][tuple(pi[i] for i in src)] += weight
    common_total = sum(counts.values()) * 2**4 * factorial(4)
    for src, bins in hist.items():
        assert sum(bins.values()) == common_total
        assert len(bins) == perm(n, len(src))
        if len(src) == 3:
            assert len(set(bins.values())) == 1
        for dst, mass in bins.items():
            required = {tuple(sorted((dst[i], dst[j]))) for i, j in combinations(range(len(src)), 2)
                        if src[i] ^ src[j] == 1}
            hits = set(dst)
            def compatible(m):
                induced = {e for e in m if e[0] in hits and e[1] in hits}
                return induced == required
            law_mass = sum(c for m, c in counts.items() if compatible(m))
            edge_count = len(src) - len(required)
            assert Fraction(mass, common_total) == Fraction(
                law_mass, sum(counts.values()) * 2**edge_count * perm(n//2, edge_count))
    ratio = Fraction(hist[(0, 1, 2, 3)][(0, 1, 2, 3)] * perm(n, 4), common_total)
    assert ratio >= Fraction(n - 3, 4 - 1)
    same_difference = sum(y[0] ^ y[1] == y[2] ^ y[3] for y in hist[(0, 1, 2, 3)])
    assert Fraction(same_difference, perm(n, 4)) == Fraction(1, n-3)
    print("Verified all 40,320 lifts, 49 pairs of planes, and the parallel-edge upper distortion.")


if __name__ == "__main__":
    check_dimension()
    check_small_sampler()
