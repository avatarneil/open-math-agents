"""Exact constants and small product-law checks for the linear odd-image transfer."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations
from math import comb, factorial, prod


def exp_lower(x, last):
    return sum(x**k / factorial(k) for k in range(last + 1))


def check_constants():
    matching_ratio = Fraction("2.04338")
    graph_ratio = Fraction("2.007")
    odd_threshold = Fraction(".0172")
    slack = matching_ratio / graph_ratio - 1 - (matching_ratio - 1) * odd_threshold
    assert slack == Fraction(45263131, 250875000000)
    assert slack * 11325 < matching_ratio < slack * 11326

    # Lower Taylor bound proves exp(5.67) > 2014/7.
    assert exp_lower(Fraction("5.67"), 15) > Fraction(2014, 7)
    correction = Fraction(7, 4014) * Fraction("6.67")
    assert correction == Fraction(4669, 401400)

    root_bound = Fraction(".709")
    assert root_bound**2 > 1 - 1 / graph_ratio > Fraction(1, 2)
    # Upper bound the exponential tail starting at degree 9 by a geometric sum.
    x = Fraction(".34")
    exp_upper = exp_lower(x, 8) + x**9 / factorial(9) / (1 - x / 10)
    assert root_bound * exp_upper < 1
    assert 2 * Fraction(".541") / 20 > Fraction(".05")
    assert Fraction(".68") * odd_threshold - correction > Fraction(".00006")
    assert Fraction(".05") * odd_threshold > Fraction(".00006")
    print("Rational width, entropy and decay bounds verified.")


def matching_image(pairs, image):
    return tuple(sorted(tuple(sorted((image[a], image[b]))) for a, b in pairs))


def connected_union(first, second):
    reached = {first[0][0]}
    while True:
        grown = reached | {
            b for edge in first + second for a, b in (edge, edge[::-1]) if a in reached
        }
        if grown == reached:
            return len(reached) == 2 * len(first)
        reached = grown


def check_product(n, marks, pairs, use_dummy):
    deleted = marks[:-1] if use_dummy else marks
    if use_dummy:
        pairs = pairs + ((marks[-1], n),)
    fibers = [defaultdict(Counter), defaultdict(Counter)]
    for perm in permutations(range(n)):
        parity = sum(a > b for i, a in enumerate(perm) for b in perm[i + 1 :]) % 2
        target = tuple(sorted(perm[a] for a in deleted))
        fibers[parity][target][matching_image(pairs, perm + (n,))] += 1

    assert len(fibers[0]) == len(fibers[1]) == comb(n, len(deleted))
    m = len(pairs)
    matchings = prod(range(1, 2 * m, 2))
    hamilton_count = 2 ** (m - 1) * factorial(m - 1)
    total = factorial(n) // 2
    joint_alignment = 0
    joint_hamilton = 0
    for target, red in fibers[0].items():
        blue = fibers[1][target]
        fiber_mass = total // comb(n, len(deleted))
        assert len(red) == len(blue) == matchings
        assert set(red.values()) == set(blue.values()) == {fiber_mass // matchings}
        assert sum(red.values()) == sum(blue.values()) == fiber_mass
        joint_alignment += fiber_mass**2
        hamilton = sum(
            red_count * blue_count
            for a, red_count in red.items()
            for b, blue_count in blue.items()
            if connected_union(a, b)
        )
        assert Fraction(hamilton, fiber_mass**2) == Fraction(hamilton_count, matchings)
        joint_hamilton += hamilton

    assert Fraction(joint_alignment, total**2) == Fraction(1, comb(n, len(deleted)))
    assert Fraction(joint_hamilton, joint_alignment) == Fraction(hamilton_count, matchings)
    print(f"N={n}, q={len(marks)}, dummy={use_dummy}: "
          f"alignment={Fraction(joint_alignment, total**2)}, "
          f"Hamilton given alignment={Fraction(joint_hamilton, joint_alignment)}")


if __name__ == "__main__":
    check_constants()
    # The two marginal permutation laws are uniform on even and odd permutations,
    # respectively. Both have exact ordered pins through width N-2.
    check_product(6, (2, 5), ((0, 1), (3, 4)), use_dummy=False)
    check_product(6, (2, 5), ((0, 1), (3, 4)), use_dummy=True)
    check_product(7, (2,), ((0, 1), (3, 4), (5, 6)), use_dummy=False)
    check_product(7, (2,), ((0, 1), (3, 4), (5, 6)), use_dummy=True)
