#!/usr/bin/env python3
"""Exact small checks for the fixed-set Gram and low-degree bounds."""
import sys
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations
from math import comb, prod


def matchings(vertices):
    if not vertices:
        yield frozenset()
        return
    first, *rest = vertices
    for partner in rest:
        unused = tuple(v for v in rest if v != partner)
        for matching in matchings(unused):
            yield matching | {(first, partner)}


def induced(matching, vertices):
    return frozenset(edge for edge in matching if set(edge) <= vertices)


def check_orbits_and_losses():
    count = 0
    for m in range(1, 6):
        space = list(matchings(tuple(range(2 * m))))
        for size in range(2 * m + 1):
            vertices = set(range(size))
            patterns = Counter(induced(x, vertices) for x in space)
            for pattern, mass in patterns.items():
                unmatched = size - 2 * len(pattern)
                extending = [x for x in space if pattern <= x]
                signed = 0
                absolute = 0
                for x in extending:
                    extra = len(induced(x, vertices) - pattern)
                    signed += (1 - 1) ** extra
                    absolute += 2 ** extra
                cross = prod(
                    Fraction(2 * m - size - i, 2 * m - 2 * len(pattern) - 2 * i - 1)
                    for i in range(unmatched)
                )
                assert Fraction(mass, len(extending)) == cross
                assert cross >= Fraction(1, 2 ** unmatched)
                assert signed == mass
                assert absolute <= mass * 2 ** (unmatched + unmatched // 2)
                count += 1
    print(f"Checked inclusion–exclusion and the relative-error loss for {count} atoms.")


def partitions(n, largest):
    if n == 0:
        yield ()
    for part in range(min(n, largest), 0, -1):
        for tail in partitions(n - part, part):
            yield (part,) + tail


@lru_cache(maxsize=None)
def tableaux(shape, inner_width):
    if sum(shape) == inner_width:
        return int(shape == ((inner_width,) if inner_width else ()))
    total = 0
    for row, width in enumerate(shape):
        if row + 1 < len(shape) and width == shape[row + 1]:
            continue
        if row == 0 and width <= inner_width:
            continue
        smaller = tuple(x for x in shape[:row] + (width - 1,) + shape[row + 1:] if x)
        total += tableaux(smaller, inner_width)
    return total


def check_branching_fraction():
    count = 0
    for m in range(1, 13):
        n = 2 * m
        for partition in partitions(m, m):
            shape = tuple(2 * p for p in partition)
            dim = tableaux(shape, 0)
            for s in range(m + 1):
                rank = tableaux(shape, n - 2 * s)
                assert bool(rank) == (partition[0] >= m - s)
                assert rank == 0 or dim <= comb(n, 2 * s) * rank
                count += 1
    print(f"Checked {count} fixed-space ranks and binomial bounds.")


def check_frame_and_bounds():
    m = 4
    space = list(matchings(tuple(range(2 * m))))
    size = len(space)
    vertex_sets = [set(s) for s in combinations(range(2 * m), 2)]
    epsilon = Fraction(1, 512)
    uniform_pin = Fraction(1, 2 * m - 1)
    phi = {x: int((0, 1) in x) - int((0, 2) in x) for x in space}
    avg = dict.fromkeys(space, Fraction(0))
    energy = Fraction(0)
    for vertices in vertex_sets:
        keys = {x: induced(x, vertices) for x in space}
        mass = Counter(keys.values())
        totals = Counter()
        for x in space:
            totals[keys[x]] += phi[x]
        projection = {x: Fraction(totals[keys[x]], mass[keys[x]]) for x in space}
        for x in space:
            avg[x] += projection[x] / len(vertex_sets)
        energy += sum(p * p for p in projection.values()) / (size * len(vertex_sets))
    # The centered one-pin constituent has shape (2m-2,2) and fixed rank one.
    eigenvalue = Fraction(tableaux((2 * m - 2, 2), 2 * m - 2),
                          tableaux((2 * m - 2, 2), 0))
    norm_sq = Fraction(sum(v * v for v in phi.values()), size)
    assert all(avg[x] == eigenvalue * phi[x] for x in space)
    assert energy == eigenvalue * norm_sq

    anchor = space[0]
    pin2 = Fraction(1, (2 * m - 1) * (2 * m - 3))
    weight = epsilon * pin2 / (1 - pin2)
    # The mixture (1-weight)U + weight*delta_anchor saturates a 2-pin upper cap.
    for q, p in [(1, uniform_pin), (2, pin2)]:
        for pin in {frozenset(pairs) for x in space for pairs in combinations(x, q)}:
            prob = (1 - weight) * p + weight * int(pin <= anchor)
            assert abs(prob - p) <= epsilon * p
    diff_sq = weight * (phi[anchor] ** 2 - norm_sq)
    mean = weight * phi[anchor]
    assert abs(diff_sq) <= epsilon * 2 ** (3 * m // 2) * comb(2 * m, 2) * norm_sq
    assert mean**2 <= epsilon**2 * 2 ** (3 * m) * comb(2 * m, 2) * norm_sq
    print(f"Checked the averaged projection, energy identity and weak errors at m={m}.")


def check_residual_inverse_tuples():
    n, width = 8, 6
    points = tuple(range(n))
    epsilon = Fraction(1, 16)
    rarest_cylinder = Fraction(1, prod(range(n - width + 1, n + 1)))
    weight = epsilon * rarest_cylinder / (1 - rarest_cylinder)
    unit = (1 - weight) / prod(range(1, n + 1))
    atoms = Counter()
    fibers = Counter()
    identity_atom = (points[:4], frozenset({(4, 5)}))
    for inverse in permutations(points):
        removed = inverse[:4]
        if set(removed) != {i ^ 1 for i in removed}:
            continue
        pattern = frozenset({(4, 5)}) if inverse[4] ^ 1 == inverse[5] else frozenset()
        fibers[removed] += 1
        atoms[removed, pattern] += 1
    for (removed, pattern), count in atoms.items():
        uniform = Fraction(1, 3) if pattern else Fraction(2, 3)
        assert Fraction(count, fibers[removed]) == uniform
        mass = count * unit + weight * int((removed, pattern) == identity_atom)
        total = fibers[removed] * unit + weight * int(removed == identity_atom[0])
        assert abs(mass / total / uniform - 1) <= 2 * epsilon / (1 - epsilon)
    print(f"Checked the conditional induced-pattern comparison on {len(fibers)} inverse-tuple fibers.")


def check_finite_order(m):
    import Helfgott206GiantCross as lifted

    lifted.lD = lru_cache(None)(lifted.lD)
    # eps=0 returns h0 minus the exact sum of high-degree envelopes.
    exact_margin = lifted.certificate(m, B=50, eps=Fraction(0))
    h0 = lifted.h_abs((m, 0, 0), m)
    eps = Fraction(1, 2 ** (2 * m + 4))
    # Induced patterns from permutation tuples have relative error eps on every 100-set.
    lower = h0 - (1 + eps) * (h0 - exact_margin) - h0 * eps**2 * comb(2 * m, 100)
    assert lower > 0
    millionths = int(lower * 1_000_000)
    print(f"N={2 * m}, Hamiltonian probability at least 0.{millionths:06d}.", flush=True)
    return lower


if __name__ == "__main__":
    if sys.argv[1:2] == ["--finite"]:
        for order in sys.argv[2:]:
            n = int(order)
            if n < 192 or n > 204 or n % 2:
                sys.exit("--finite takes even vertex counts from 192 through 204.")
            check_finite_order(n // 2)
    else:
        check_orbits_and_losses()
        check_branching_fraction()
        check_frame_and_bounds()
        check_residual_inverse_tuples()
