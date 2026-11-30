"""Verify the path identity at every fixed label and every frame position."""

from collections import Counter
from fractions import Fraction
from itertools import permutations
from math import perm

from HelfgottPinnedMassGapCheck import (
    K, N, VERTICES, edge, matchings, partners, pin_index, pin_masses,
)


def check():
    universe = tuple(matchings(VERTICES))
    red = {r: 1 + 19 * (r == universe[0]) for r in universe}
    blue = {b: 2 + 7 * ((0, 2) in b) for b in universe}
    maps = {a: partners(a) for a in universe}
    target = Counter()
    for a, wa in red.items():
        for b, wb in blue.items():
            for v in VERTICES:
                x = v
                for j in range(1, K + 2):
                    x = maps[a][maps[b][x]]
                    if x == v:
                        break
                else:
                    target[v] += wa * wb

    ri, bi = pin_index(red), pin_index(blue)
    rm, bm = pin_masses(ri), pin_masses(bi)
    frame_total = Counter()
    for frame in permutations(VERTICES, 2 * K + 1):
        p = tuple(sorted(edge(frame[i], frame[i + 1]) for i in range(1, 2 * K, 2)))
        q = tuple(sorted(edge(frame[i], frame[i + 1]) for i in range(0, 2 * K, 2)))
        mismatch_mass = sum(wa * wb for a, wa in ri[p] for b, wb in bi[q]
                            if maps[a][frame[0]] != maps[b][frame[-1]])
        for position, v in enumerate(frame):
            frame_total[v, position] += mismatch_mass

    pin_floor_product = Fraction(min(rm.values()) * min(bm.values()),
                                 sum(red.values()) * sum(blue.values()))
    floor = perm(N - 1, 2 * K) * pin_floor_product / 6
    for v in VERTICES:
        for position in range(2 * K + 1):
            assert frame_total[v, position] == target[v]
        assert Fraction(target[v], sum(red.values()) * sum(blue.values())) >= floor
    print(f"Verified {N * (2 * K + 1)} fixed-vertex frame identities and {N} bounds.")


if __name__ == "__main__":
    check()
