"""Rational inequalities for the cubic perturbation, plus a small profile audit."""

from fractions import Fraction as F
from itertools import product


def certify_cubic():
    q = 50
    lo, hi = F(954, 1000), F(956, 1000)
    limit = F(4, 5)
    assert lo**51 * (1 + F(1, 16)) < F(1, 10) < hi**51
    assert limit < 1 / (1 + F(1, 16))**2

    for e in range(1, q + 1):
        numerator = max(abs((e - 1)**3 - r * e**3) for r in (lo, hi))
        assert numerator < limit * (1 - hi) * e * q**2

    assert hi**2 < limit * (1 - hi)**2 * q**2
    for j in range(1, q):
        def numerator(r):
            return r**2 * (j + 1)**3 - 2 * r * j**3 + (j - 1)**3

        vertex = F(j**3, (j + 1)**3)
        points = [lo, hi]
        if lo <= vertex <= hi:
            points.append(vertex)
        assert max(abs(numerator(r)) for r in points) < (
            limit * (1 - hi)**2 * (j + 1) * q**2
        )


def features(q, paths, cycles):
    # Common orientation factors are omitted.
    return (
        tuple(cycles.count(e) for e in range(1, q + 1)),
        tuple(paths.count(e - 1) for e in range(1, q + 1)),
        tuple(sum(j >= e for j in paths) for e in range(1, q + 1)),
        tuple(sum(max(j - e, 0) for j in paths)
              + sum(j for j in cycles if j > e)
              for e in range(1, q + 1)),
    )


def audit_fold():
    checked = 0
    for q in range(1, 5):
        for paths in product(range(8), repeat=3):
            for cycles in product(range(1, 7), repeat=2):
                residual = sum(max(j - q, 0) for j in paths)
                residual += sum(j for j in cycles if j > q)
                if residual <= q:
                    continue
                short_paths = tuple(min(j, q) for j in paths)
                new_cycles = tuple(j for j in cycles if j <= q)
                count, remainder = divmod(residual, q + 1)
                new_cycles += (q + 1,) * (count - 1) + (q + 1 + remainder,)
                assert sum(paths) + sum(cycles) == sum(short_paths) + sum(new_cycles)
                assert features(q, paths, cycles) == features(q, short_paths, new_cycles)
                assert max(new_cycles) <= 2 * q + 1
                checked += 1
    return checked


if __name__ == "__main__":
    certify_cubic()
    print(f"Cubic bounds certified exactly. Fold audited on {audit_fold():,} profiles.")
    for eps in (0, 1 / 256, 1 / 16):
        print(f"epsilon={eps:.8f}: rho*={1 - (0.1 / (1 + eps))**(1/51):.10%}")
