#!/usr/bin/env python3
"""Exactly check a cycle-splitting construction for MathOverflow 286057.

Fix the red matching R = {(0, 1), (2, 3), ...}. Choose a uniform blue
matching B. By default split every long alternating cycle into cycles
of at most 4 floor(k/2)+2 vertices. The optional giant-only mode splits
only a component bigger than 9N/10. Apply a uniform automorphism of R to the resulting blue
matching. Finally choose a uniform permutation carrying R to that matching.

Alternating cycle sizes determine the orbit of a blue matching under the
red automorphism group. That group also acts transitively on ordered tuples
with a given induced red pair pattern: map the marked red pairs and their
marked endpoints first, then extend to the unmarked pairs.

For each orbit this program independently counts the joint red and blue
pair patterns of all ordered tuples in an orbit representative. Dividing a
joint count by the number of tuples with the specified target red pattern
gives the probability that a fixed target has the specified blue pattern
after relabeling. Given a blue matching with that pattern, the uniform
permutation carrying red to blue maps a fixed source to the target with
probability 1/(number of tuples with the source's red pattern).
"""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from math import perm, prod
from typing import Dict, Iterator, List, Tuple


Matching = Tuple[int, ...]
CycleType = Tuple[int, ...]


def perfect_matchings(vertex_count: int) -> Iterator[Matching]:
    partners = [-1] * vertex_count

    def complete(remaining: Tuple[int, ...]) -> Iterator[Matching]:
        if not remaining:
            yield tuple(partners)
            return
        first = remaining[0]
        for index, second in enumerate(remaining[1:], start=1):
            partners[first] = second
            partners[second] = first
            yield from complete(remaining[1:index] + remaining[index + 1 :])

    return complete(tuple(range(vertex_count)))


def alternating_cycles(blue: Matching) -> List[List[int]]:
    """Return each component as an oriented list of red-edge starting vertices."""
    seen_red_pairs = set()
    cycles = []
    for start in range(0, len(blue), 2):
        if start // 2 in seen_red_pairs:
            continue
        cycle = []
        current = start
        while current // 2 not in seen_red_pairs:
            cycle.append(current)
            seen_red_pairs.add(current // 2)
            current = blue[current ^ 1]
        assert current == start
        cycles.append(cycle)
    return cycles


def cycle_type(cycles: List[List[int]]) -> CycleType:
    return tuple(sorted(len(cycle) for cycle in cycles))


def split_overlong_cycle(blue: Matching, cycles: List[List[int]]) -> Matching:
    for cycle in cycles:
        if 20 * len(cycle) <= 9 * len(blue):
            continue
        middle = len(cycle) // 2
        assert middle > 0
        result = list(blue)
        for end, start in (
            (cycle[middle - 1] ^ 1, cycle[0]),
            (cycle[-1] ^ 1, cycle[middle]),
        ):
            result[end] = start
            result[start] = end
        return tuple(result)
    return blue


def bound_all_cycles(blue: Matching, cycles: List[List[int]], d: int) -> Matching:
    result = list(blue)
    for cycle in cycles:
        if len(cycle) < 2 * d:
            continue
        blocks, remainder = divmod(len(cycle), d)
        start = 0
        for width in [d + remainder] + [d] * (blocks - 1):
            end = start + width
            left, right = cycle[end - 1] ^ 1, cycle[start]
            result[left], result[right] = right, left
            start = end
    return tuple(result)


def enumerate_orbits(vertex_count: int, strength: int, giant_only: bool):
    before = Counter()
    after = Counter()
    representatives: Dict[CycleType, Matching] = {}
    for blue in perfect_matchings(vertex_count):
        cycles = alternating_cycles(blue)
        original_type = cycle_type(cycles)
        if giant_only:
            transformed = split_overlong_cycle(blue, cycles)
        else:
            transformed = bound_all_cycles(blue, cycles, strength // 2 + 1)
        transformed_type = cycle_type(alternating_cycles(transformed))
        before[original_type] += 1
        after[transformed_type] += 1
        representatives.setdefault(original_type, blue)
        representatives.setdefault(transformed_type, transformed)

    total = prod(range(1, vertex_count, 2))
    assert sum(before.values()) == sum(after.values()) == total
    return before, after, representatives


def joint_pattern_counts(blue: Matching, strength: int) -> Counter:
    slots = tuple(
        (first, second, 1 << index)
        for index, (first, second) in enumerate(combinations(range(strength), 2))
    )
    counts = Counter()
    for chosen in permutations(range(len(blue)), strength):
        red_pattern = 0
        blue_pattern = 0
        for first, second, bit in slots:
            left, right = chosen[first], chosen[second]
            if left ^ 1 == right:
                red_pattern |= bit
            if blue[left] == right:
                blue_pattern |= bit
        counts[red_pattern, blue_pattern] += 1
    return counts


def weighted_patterns(orbits: Counter, counts_by_type: Dict[CycleType, Counter]):
    total = Counter()
    for shape, weight in orbits.items():
        for patterns, count in counts_by_type[shape].items():
            total[patterns] += weight * count
    return total


def count_red_patterns(joint_counts: Counter) -> Counter:
    counts = Counter()
    for (red_pattern, _), multiplicity in joint_counts.items():
        counts[red_pattern] += multiplicity
    return counts


def check(vertex_count: int, strength: int, giant_only: bool = False) -> bool:
    before, after, representatives = enumerate_orbits(vertex_count, strength, giant_only)
    counts_by_type = {
        shape: joint_pattern_counts(blue, strength)
        for shape, blue in representatives.items()
    }
    sample_count = sum(before.values())
    tuple_count = perm(vertex_count, strength)
    red_counts = count_red_patterns(next(iter(counts_by_type.values())))
    assert sum(red_counts.values()) == tuple_count
    uniform_probability = Fraction(1, tuple_count)

    stages = (("Before", before), ("After", after))
    print(f"{vertex_count} vertices, strength {strength}, {sample_count:,} blue matchings")
    for label, orbits in stages:
        maximum_component = 2 * max(max(shape) for shape in orbits)
        oversized_count = sum(
            weight for shape, weight in orbits.items()
            if 20 * max(shape) > 9 * vertex_count
        )
        print(
            f"{label}: {len(orbits)} cycle types, maximum component "
            f"{maximum_component}, oversized probability "
            f"{Fraction(oversized_count, sample_count)}"
        )

    if giant_only:
        success = all(20 * max(shape) <= 9 * vertex_count for shape in after)
    else:
        success = all(2 * max(shape) <= 4 * (strength // 2) + 2 for shape in after)
        assert all(
            counts_by_type[cycle_type(alternating_cycles(bound_all_cycles(
                blue, alternating_cycles(blue), strength // 2 + 1
            )))] == counts_by_type[shape]
            for shape, blue in representatives.items()
        )
    for label, orbits in stages:
        weighted = weighted_patterns(orbits, counts_by_type)
        probabilities = {
            Fraction(
                weighted[target_red, source_red],
                sample_count * red_counts[target_red] * red_counts[source_red],
            )
            for target_red in red_counts
            for source_red in red_counts
        }
        if probabilities == {uniform_probability}:
            print(
                f"{label}: all {len(red_counts) ** 2} source/target pattern pairs "
                f"have tuple-mapping probability {uniform_probability}"
            )
        else:
            success = False
            print(
                f"{label}: {len(probabilities)} distinct tuple-mapping probabilities, "
                f"ranging from {min(probabilities)} to {max(probabilities)} "
                f"(uniform would be {uniform_probability})"
            )
    return success


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--vertices", type=int, default=12)
    parser.add_argument("--strength", type=int, default=4)
    parser.add_argument("--giant-only", action="store_true")
    args = parser.parse_args()
    if args.vertices < 4 or args.vertices % 2:
        parser.error("--vertices must be an even number of at least 4")
    if not 1 <= args.strength <= args.vertices:
        parser.error("--strength must be between 1 and --vertices")
    return 0 if check(args.vertices, args.strength, args.giant_only) else 1


if __name__ == "__main__":
    raise SystemExit(main())
