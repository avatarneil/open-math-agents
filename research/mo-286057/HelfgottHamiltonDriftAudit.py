#!/usr/bin/env python3
"""Exhaustively check the killed drift on balanced residual endpoint pairings."""

from fractions import Fraction
from math import comb


def matchings(vertices):
    if not vertices:
        yield {}
        return
    first, *rest = vertices
    for partner in rest:
        remainder = [vertex for vertex in rest if vertex != partner]
        for pairing in matchings(remainder):
            yield {**pairing, first: partner, partner: first}


def boundary_sizes(paths):
    sizes = {}
    for start in paths:
        if start in sizes:
            continue
        side_endpoints = []
        endpoint = start
        while True:
            side_endpoints.extend((endpoint, endpoint ^ 1))
            endpoint = paths[endpoint ^ 1]
            if endpoint == start:
                break
        for endpoint in side_endpoints:
            sizes[endpoint] = len(side_endpoints) // 2
    return sizes


def peel(paths, red_side, blue_side, flip):
    identifications = {}
    for offset in range(2):
        red = red_side + offset
        blue = blue_side + (offset ^ flip)
        identifications.update({red: blue, blue: red})
    remaining = {}
    used = set()
    for start in paths.keys() - identifications.keys():
        endpoint = paths[start]
        while endpoint in identifications:
            used.update((endpoint, identifications[endpoint]))
            endpoint = paths[identifications[endpoint]]
        remaining[start] = endpoint
    closed = len(used) != 4
    return closed, remaining


def pure_red(paths, boundary):
    return sum(endpoint < mate < boundary for endpoint, mate in paths.items())


def potential(sizes):
    return sum(2 if size == 1 else Fraction(1, 2) if size == 2 else 0
               for endpoint, size in sizes.items() if endpoint % 2 == 0)


def check(r, paths):
    boundary = 2 * r
    a = pure_red(paths, boundary)
    sizes = boundary_sizes(paths)
    defect = potential(sizes)
    closures = total_drop = double_drop = 0
    weighted_sum = Fraction(0)
    for selected in range(0, 4 * r, 2):
        is_red = selected < boundary
        if not is_red and sizes[selected] >= 3:
            continue
        if defect and sizes[selected] >= 3:
            continue
        selected_sum = Fraction(0)
        opposite = range(boundary, 4 * r, 2) if is_red else range(0, boundary, 2)
        for partner in opposite:
            for flip in range(2):
                red, blue = (selected, partner) if is_red else (partner, selected)
                closed, remaining = peel(paths, red, blue, flip)
                if defect:
                    bad = (sizes[selected] == sizes[partner] == 1
                           or sizes[selected] == 2
                           and paths[selected] in (partner, partner + 1))
                    assert closed == bad
                    if not bad:
                        assert potential(boundary_sizes(remaining)) <= defect - 1
                if closed:
                    closures += 1
                    continue
                new_a = pure_red(remaining, boundary)
                drop = a - new_a
                assert 0 <= drop <= 2
                ratio = Fraction(r * comb(2 * a, a),
                                 (r - 1) * 4**drop * comb(2 * new_a, new_a))
                assert ratio <= Fraction(r, r - 1)
                selected_sum += ratio
                total_drop += drop
                double_drop += drop == 2
                if not defect:
                    assert potential(boundary_sizes(remaining)) <= 4
        if defect:
            assert selected_sum / (2 * r) >= 1 - (defect + 5) / r
        weighted_sum += selected_sum
    if not defect:
        assert closures == 2 * (r - a)
        assert total_drop == 4 * a * a
        expected = Fraction(1)
        if a >= 2:
            expected -= Fraction(double_drop, 8 * r * (r - 1) * a * (a - 1))
        assert weighted_sum / (2 * r * r) == expected


def main():
    for r in (2, 3):
        total = 0
        for paths in matchings(list(range(4 * r))):
            check(r, paths)
            total += 1
        print(f"r={r}: checked all {total:,} residual pairings")


if __name__ == "__main__":
    main()
