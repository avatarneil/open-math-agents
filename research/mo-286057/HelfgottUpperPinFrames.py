"""Exact frame checks for two independent upper-bounded matching laws with holes."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations
from math import prod

from HelfgottPinnedMassGapCheck import (
    K, N, VERTICES, disagreement, edge, matchings, partner_law, partners, pin_index,
)


def pin_tables(universe, excluded, maps):
    uniform = pin_index(dict.fromkeys(universe, 1))
    support = [a for a in universe if not set(excluded).issubset(a)]
    actual = pin_index(dict.fromkeys(support, 1))
    density = {}
    conditional = {}
    for p, all_entries in uniform.items():
        entries = actual.get(p, [])
        density[p] = Fraction(len(entries) * len(universe), len(support) * len(all_entries))
        # Use a definite completion on the excluded cylinder.
        kernel = entries or all_entries[:1]
        for vertex in VERTICES:
            conditional[p, vertex] = partner_law(kernel, len(kernel), vertex, maps)
    assert min(density.values()) == 0
    return support, density, conditional


def check():
    universe = tuple(matchings(VERTICES))
    maps = {a: partners(a) for a in universe}
    red, r, red_kernel = pin_tables(universe, ((0, 1), (2, 3)), maps)
    blue, q, blue_kernel = pin_tables(universe, ((0, 4), (2, 6)), maps)
    cap = Fraction(17, 16)
    theta = 1 - 1 / cap
    assert max(max(r.values()), max(q.values())) <= cap
    assert (1 - (10 + 2 * cap) * theta) / 6 == Fraction(13, 272)
    s = prod(Fraction(N - 2*i, N - 2*i + 1) for i in range(1, K+1))
    root_mass = Counter()
    for a in red:
        for b in blue:
            for v in VERTICES:
                x = v
                for _ in range(K + 1):
                    x = maps[a][maps[b][x]]
                    if x == v:
                        break
                else:
                    root_mass[v] += 1

    totals = defaultdict(Counter)
    for frame in permutations(VERTICES, 2*K+1):
        p = tuple(sorted(edge(frame[i], frame[i+1]) for i in range(1, 2*K, 2)))
        b = tuple(sorted(edge(frame[i], frame[i+1]) for i in range(0, 2*K, 2)))
        red_law = red_kernel[p, frame[0]]
        e = disagreement(red_law, blue_kernel[b, frame[-1]])
        d = 1 - max(red_law.values())
        for pos, v in enumerate(frame):
            total = totals[pos, v]
            total['count'] += 1
            total['r'] += r[p]
            total['q'] += q[b]
            total['weighted'] += r[p] * q[b] * e
            total['error'] += e
            total['natural'] += r[p] * d
    for (pos, v), total in totals.items():
        count = total['count']
        delta = Fraction(root_mass[v], len(red) * len(blue))
        assert total['r'] == total['q'] == count
        assert s * total['weighted'] / count == delta
        assert total['error'] / count <= delta / s + 2*theta
        if pos == 0:
            assert total['natural'] / count <= delta / s + cap*theta
        assert delta >= s * Fraction(13, 272)
    print(f"Verified {len(totals)} fixed-position laws and the upper-only coefficient.")


if __name__ == "__main__":
    check()
