"""Rational probability checks for three width-100 graph images."""

from fractions import Fraction as F
from itertools import combinations, permutations


UPPER = F(17, 16)


def lower_bound(rho, copies, depth, expansion=50):
    assert 4 * copies * depth <= 100
    assert expansion in (1, 50)
    startup = 1 - 1275 * UPPER * rho if expansion == 50 else 1
    diagonal = 1 / (expansion * rho * 101**depth)
    fail = (UPPER * (1 + diagonal)**copies - 1) / (F(10, 9)**copies - 1)
    return max(F(0), startup) * max(F(0), 1 - fail)


def check_overlap_identity():
    points = range(6)
    for permutation in permutations(points):
        for chosen in combinations(points, 2):
            sets = [frozenset(chosen)]
            for _ in range(4):
                sets.append(frozenset(permutation[x] for x in sets[-1]))
            deficit = sum(map(len, sets)) - len(set.union(set(), *sets))
            pair_sum = sum(len(a & b) for a, b in combinations(sets, 2))
            assert deficit <= pair_sum
            assert pair_sum == sum((5-d)*len(sets[0] & sets[d]) for d in range(1, 5))


if __name__ == "__main__":
    check_overlap_identity()
    for rho, copies, depth, expansion, floor in [
        ("3.5e-51", 1, 25, 50, ".01141"),
        ("1e-50", 1, 25, 50, ".28836"),
        ("1e-49", 1, 25, 50, ".42258"),
        ("1e-24", 2, 12, 50, ".57133"),
        ("1e-22", 2, 12, 50, ".73194"),
        ("1e-14", 3, 8, 50, ".83028"),
        ("1e-6", 6, 4, 50, ".92646"),
        ("1e-4", 6, 4, 1, ".92841"),
    ]:
        value = lower_bound(F(rho), copies, depth, expansion)
        assert value > F(floor)
        print(f"Seed fraction {rho}, {copies} replicas, depth {depth}: >{float(F(floor)):.3%}")
    critical = F(153, 350 * 101**25)
    assert F("3.4087e-51") < critical < F("3.4088e-51")
