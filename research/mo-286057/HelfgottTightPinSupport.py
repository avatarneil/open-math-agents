"""Finite checks for the support, path-transport, and residue calculations."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb, prod


def edge(x, y):
    return tuple(sorted((x, y)))


def matchings(vertices):
    if not vertices:
        yield frozenset()
        return
    first, *rest = vertices
    for mate in rest:
        remaining = [vertex for vertex in rest if vertex != mate]
        for matching in matchings(remaining):
            yield matching | {edge(first, mate)}


def denominator(order, degree):
    return prod(order - 2 * index - 1 for index in range(degree))


def check_tight_and_near():
    rows = list(matchings(list(range(6))))
    pin_counts = Counter(
        frozenset(pin) for row in rows for pin in combinations(row, 2)
    )
    assert len(rows) == denominator(6, 2)
    assert len(pin_counts) == comb(3, 2) * denominator(6, 2)
    assert set(pin_counts.values()) == {1}
    anchor = rows[0]
    actual = Counter(len(row & anchor) for row in rows)
    for i in range(2):
        expected = sum(
            (-1) ** (j - i)
            * comb(j, i)
            * comb(3, j)
            * (denominator(6, 2) // denominator(6, j) - 1)
            for j in range(i, 2)
        )
        assert actual[i] == expected
    # A covering support can be enlarged by adding rows to a Boolean 1-factorization.
    rows = [
        frozenset(edge(x, x ^ offset) for x in range(8))
        for offset in range(1, 8)
    ]
    extra = next(row for row in matchings(list(range(8))) if row not in rows)
    rows.append(extra)
    counts = Counter(e for row in rows for e in row)
    excess = 4 * (len(rows) - denominator(8, 1))
    assert sum(count - 1 for count in counts.values()) == excess
    assert sum(count >= 2 for count in counts.values()) <= excess
    assert sum(count for count in counts.values() if count >= 2) <= 2 * excess


def check_transport():
    for strength in range(2, 12):
        fillers = list(range(2 * strength - 4))
        a, b, c, d, e = range(len(fillers), len(fillers) + 5)
        spare = list(range(e + 1, e + 4))
        domain = {a, d, e, *spare}
        red_filler = set(zip(fillers[::2], fillers[1::2]))
        maps = {}
        for x in (a, e):
            path = [x, *fillers, c]
            blue = {edge(u, v) for u, v in zip(path[::2], path[1::2])}
            assert len(blue) == strength - 1
            for endpoint in (b, d):
                red = red_filler | {edge(c, endpoint)}
                walk = [*path, endpoint]
                assert len(set(walk)) == 2 * strength - 1
                assert all(
                    edge(u, v) in (blue if i % 2 == 0 else red)
                    for i, (u, v) in enumerate(zip(walk, walk[1:]))
                )
            maps[x] = {
                v: {x: b, d: x}.get(v, v) for v in domain
            }
        inverse = {v: u for u, v in maps[e].items()}
        symmetry = {u: inverse[maps[a][u]] for u in domain}
        assert symmetry == {a: e, e: d, d: a, **{v: v for v in spare}}
        for row in matchings(sorted(domain)):
            image = frozenset(edge(symmetry[u], symmetry[v]) for u, v in row)
            assert row != image


def short_width_mean(order, strength):
    return sum(
        Fraction(2 ** (j - 1) * prod(order // 2 - i for i in range(j)),
                 denominator(order, j))
        for j in range(1, strength + 1)
    )


def check_residues():
    mean = short_width_mean(1400, 50)
    assert mean < 26
    assert mean * Fraction(17, 16) < 28
    first_moment = Fraction(11, 12)
    bound = 51 * (first_moment - first_moment ** 2 / 2)
    assert bound == Fraction(2431, 96) > 25


if __name__ == "__main__":
    check_tight_and_near()
    check_transport()
    check_residues()
    print("Support incidence, residual transports, and residue constants verified.")
