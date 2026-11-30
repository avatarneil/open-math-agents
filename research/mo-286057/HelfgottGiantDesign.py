"""Exact finite checks for the giant-supported matching design."""

from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb, prod


@lru_cache(maxsize=None)
def h(n):
    return Fraction(comb(2 * n, n), 4**n)


def density_scale(m, t):
    return 2 * (m - t) * h(m - t)


def cutoff_density(m, t, remainder):
    return density_scale(m, t) * h(t - remainder) if remainder <= t else Fraction(0)


def mixture_weights(m, t, g):
    raw = {u: h(g - u) / density_scale(m, u) for u in range(t, g + 1)}
    normalizer = sum(raw.values())
    return {u: weight / normalizer for u, weight in raw.items()}, normalizer


def check_formula():
    for n in range(1, 101):
        partial = h(n)
        for q in range(n + 1):
            if q:
                partial += (h(q) - h(q - 1)) * h(n - q)
            assert partial == Fraction(n - q, n) * h(q) * h(n - q)
            assert (partial > 0) == (q < n)

    for m in range(1, 101):
        g = (m - 1) // 10
        t = m // 20
        weights, normalizer = mixture_weights(m, t, g)
        bound = 1 / normalizer
        assert bound**2 <= Fraction(4 * m, g - t + 1)
        assert bound < 9
        for s in range(g + 1):
            density = sum(w * cutoff_density(m, u, s) for u, w in weights.items())
            assert 0 < density <= bound
            assert (density == bound) == (s >= t)


def matchings(vertices):
    if not vertices:
        yield ()
        return
    first = vertices[0]
    for i, second in enumerate(vertices[1:], start=1):
        rest = vertices[1:i] + vertices[i + 1:]
        for tail in matchings(rest):
            yield ((first, second),) + tail


def cycle_profile(m, blue):
    partner = dict(blue)
    partner.update((b, a) for a, b in blue)
    unseen = set(range(2 * m))
    lengths = []
    while unseen:
        stack = [unseen.pop()]
        size = 0
        while stack:
            vertex = stack.pop()
            size += 1
            for neighbor in (vertex ^ 1, partner[vertex]):
                if neighbor in unseen:
                    unseen.remove(neighbor)
                    stack.append(neighbor)
        assert size % 2 == 0
        lengths.append(size // 2)
    return tuple(sorted(lengths))


def check_edge_marginals(m, t, density_by_remainder):
    marginal = defaultdict(Fraction)
    matching_count = prod(range(1, 2 * m, 2))
    for blue in matchings(tuple(range(2 * m))):
        remainder = m - max(cycle_profile(m, blue))
        probability = density_by_remainder[remainder] / matching_count
        for r in range(t + 1):
            for edges in combinations(blue, r):
                marginal[edges] += probability

    for r in range(t + 1):
        num_partial_matchings = comb(2 * m, 2 * r) * prod(range(1, 2 * r, 2))
        target = Fraction(1, prod(range(2 * m - 2 * r + 1, 2 * m, 2)))
        probabilities = [p for edges, p in marginal.items() if len(edges) == r]
        assert len(probabilities) == num_partial_matchings
        assert all(p == target for p in probabilities)


def check_matchings():
    for m in range(1, 7):
        g = (m - 1) // 2
        for t in range(g + 1):
            check_edge_marginals(m, t, [cutoff_density(m, t, s) for s in range(m)])
            weights, _ = mixture_weights(m, t, g)
            mixed_density = [
                sum(w * cutoff_density(m, u, s) for u, w in weights.items())
                for s in range(m)
            ]
            check_edge_marginals(m, t, mixed_density)


if __name__ == "__main__":
    check_formula()
    check_matchings()
    print("Exact convolution, density bounds, and all edge marginals through six pairs passed.")
