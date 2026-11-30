"""Exact audit of fixed-budget blue refresh. Run with python3.

One canonical pair per width profile suffices by simultaneous relabeling.
A width counts red pairs, including one for a shared red/blue edge.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb, factorial, prod


def partitions(total, minimum=1):
    if total == 0:
        yield ()
    for first in range(minimum, total + 1):
        for rest in partitions(total - first, first):
            yield (first, *rest)


def matchings(vertices):
    if not vertices:
        yield frozenset()
        return
    first, *rest = vertices
    for index, partner in enumerate(rest):
        for tail in matchings(rest[:index] + rest[index + 1 :]):
            yield tail | {(first, partner)}


def components(vertices, edges):
    neighbors = {vertex: [] for vertex in vertices}
    for left, right in edges:
        neighbors[left].append(right)
        neighbors[right].append(left)
    remaining = set(vertices)
    while remaining:
        first = remaining.pop()
        stack = [first]
        component = {first}
        while stack:
            for neighbor in neighbors[stack.pop()]:
                if neighbor in remaining:
                    remaining.remove(neighbor)
                    component.add(neighbor)
                    stack.append(neighbor)
        yield component


def canonical_pair(profile):
    red, blue = set(), set()
    start = 0
    for width in profile:
        block = tuple(range(start, start + 2 * width))
        red.update(zip(block[::2], block[1::2]))
        blue.update(zip(block[1:-1:2], block[2::2]))
        blue.add((block[0], block[-1]))
        start += len(block)
    return red, blue


def avoid(m, t, width):
    return Fraction(comb(m - width, t), comb(m, t))


def ewens_count(profile):
    # A cycle on a specified j-set of path IDs admits 2**(j-1)*(j-1)! pairings.
    t = sum(profile)
    denominator = prod(
        (2 * width) ** count * factorial(count)
        for width, count in Counter(profile).items()
    )
    return Fraction(2**t * factorial(t), denominator)


def audit_profile(profile, all_blue):
    m = sum(profile)
    vertices = tuple(range(2 * m))
    red, blue = canonical_pair(profile)
    original = tuple((group, len(group) // 2)
                     for group in components(vertices, red | blue))
    cases = 0
    for t in range(m + 1):
        reachable = set()
        max_width = 0
        uncovered = Counter()
        longest_path = Counter()
        misses = Counter()
        pair_misses = Counter()
        for chosen in combinations(sorted(blue), t):
            kept = blue.difference(chosen)
            endpoints = tuple(sorted(vertex for edge in chosen for vertex in edge))
            endpoint_set = set(endpoints)
            weights, closed, path_of = [], [], {}
            for group in components(vertices, red | kept):
                ends = group & endpoint_set
                width = len(group) // 2
                if not ends:
                    closed.append(width)
                    continue
                assert len(ends) == 2
                for end in ends:
                    path_of[end] = len(weights)
                weights.append(width)
            assert len(weights) == t
            assert sum(weights) + sum(closed) == m
            longest_path[max(weights, default=0)] += 1
            missing = [index for index, (group, _) in enumerate(original)
                       if group.isdisjoint(endpoint_set)]
            assert sorted(closed) == sorted(original[index][1] for index in missing)
            misses.update(missing)
            pair_misses.update(combinations(missing, 2))
            uncovered[sum(closed)] += 1

            contracted_counts = Counter()
            for replacement in matchings(endpoints):
                output = frozenset(kept | replacement)
                reachable.add(output)
                direct = sorted(len(group) // 2
                                for group in components(vertices, red | output))
                contracted = list(components(
                    tuple(range(t)),
                    ((path_of[left], path_of[right]) for left, right in replacement),
                ))
                sizes = [sum(weights[index] for index in group) for group in contracted]
                assert direct == sorted(closed + sizes)
                contracted_counts[tuple(sorted(map(len, contracted)))] += 1
                max_width = max(max_width, direct[-1])
                cases += 1
            assert contracted_counts == {p: ewens_count(p) for p in partitions(t)}

        assert reachable == {output for output in all_blue if len(blue - output) <= t}
        assert max_width == max(profile[-1], sum(sorted(profile, reverse=True)[:t]))
        subsets = comb(m, t)
        assert sum(uncovered.values()) == subsets
        for width in range(1, m + 1):
            long_paths = sum(count for length, count in longest_path.items()
                             if length >= width)
            assert Fraction(long_paths, subsets) <= m * avoid(m, t, width - 1)
        for index, (_, width) in enumerate(original):
            assert Fraction(misses[index], subsets) == avoid(m, t, width)
        mean = sum(width * avoid(m, t, width) for width in profile)
        second = sum(width**2 * avoid(m, t, width) for width in profile)
        for (i, (_, left)), (j, (_, right)) in combinations(enumerate(original), 2):
            joint = avoid(m, t, left + right)
            assert Fraction(pair_misses[i, j], subsets) == joint
            assert joint <= avoid(m, t, left) * avoid(m, t, right)
            second += 2 * left * right * joint
        assert mean == sum(Fraction(mass * count, subsets)
                           for mass, count in uncovered.items())
        variance = sum(count * (mass - mean)**2 for mass, count in uncovered.items())
        assert variance / subsets == second - mean**2
        assert second - mean**2 <= sum(width**2 * avoid(m, t, width)
                                       for width in profile)
    return cases


def main():
    total_profiles = total_cases = 0
    for m in range(1, 7):
        all_blue = tuple(matchings(tuple(range(2 * m))))
        for profile in partitions(m):
            total_cases += audit_profile(profile, all_blue)
            total_profiles += 1
    print(f"Passed {total_profiles} profiles and {total_cases:,} refresh outcomes.")


if __name__ == "__main__":
    main()
