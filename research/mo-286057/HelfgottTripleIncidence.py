"""Exact arithmetic checks for the strength fractions and the affine seeds."""
from fractions import Fraction
from itertools import combinations
from math import lcm


def check_strength_fraction(strength, images):
    # Expand H(q)-H(2q)/2 - log(2)/(2*(r-1)) as weighted logarithms.
    terms = (
        (Fraction(2), strength - Fraction(1, 2 * (images - 1))),
        (1 - strength, -(1 - strength)),
        (1 - 2 * strength, Fraction(1, 2) - strength),
    )
    denominator = lcm(*(weight.denominator for _, weight in terms))
    comparison = Fraction(1)
    for base, weight in terms:
        comparison *= base ** int(denominator * weight)
    assert comparison > 1


def check_seed_patterns():
    labels = [(x, y) for x in range(3) for y in range(3)]
    expected_lines = count_patterns(
        labels,
        {(x, y): y for x, y in labels},
    )
    nonlinear = count_patterns(
        labels,
        {(x, y): (y - (x == 2)) % 3 for x, y in labels},
    )
    assert expected_lines == [9, 0, 3]
    assert nonlinear == [3, 9, 0]
    assert [
        Fraction(line, 7) + Fraction(6 * other, 7)
        for line, other in zip(expected_lines, nonlinear)
    ] == [Fraction(27, 7), Fraction(54, 7), Fraction(3, 7)]


def count_patterns(labels, block_of):
    counts = [0, 0, 0]
    for triple in combinations(labels, 3):
        if all(sum(axis) % 3 == 0 for axis in zip(*triple)):
            blocks = {block_of[vertex] for vertex in triple}
            counts[3 - len(blocks)] += 1
    return counts


if __name__ == "__main__":
    check_strength_fraction(Fraction(354, 1000), 2)
    check_strength_fraction(Fraction(210, 1000), 3)
    check_seed_patterns()
    for n in (9, 27, 81):
        assert n + Fraction(2 * n, n - 2) + Fraction(2 * n * (n - 3), n - 2) == 3 * n
    print("Strength fractions, affine seed counts and fourth moment verified.")
