"""Exact orbit and cylinder checks for the two-inserted-cycle design at N=10."""

from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import perm


def matchings(labels):
    if not labels:
        yield ()
        return
    a, *rest = labels
    for b in rest:
        for matching in matchings([v for v in rest if v != b]):
            yield ((a, b),) + matching


def relabel(matching, image):
    return tuple(sorted(tuple(sorted((image[a], image[b]))) for a, b in matching))


def profile(first, second):
    size = 2 * len(first)
    neighbors = [[] for _ in range(size)]
    for a, b in first + second:
        neighbors[a].append(b)
        neighbors[b].append(a)
    seen, lengths = set(), []
    for start in range(size):
        if start in seen:
            continue
        stack, count = [start], 0
        while stack:
            v = stack.pop()
            if v not in seen:
                seen.add(v)
                count += 1
                stack.extend(neighbors[v])
        lengths.append(count // 2)
    return tuple(sorted(lengths))


def main():
    n = 10
    all_matchings = list(matchings(list(range(n))))
    red = tuple((i, i + 1) for i in range(0, n, 2))
    second = tuple(sorted([(0, n - 1)] + [(i, i + 1) for i in range(1, n - 1, 2)]))

    # For residual mass 0 or 1 the cutoff law puts mass 4/9 or 5/9.
    profile_mass = {(2, 3): Fraction(4, 9), (1, 2, 2): Fraction(5, 9)}
    counts = Counter(profile(red, x) for x in all_matchings)
    densities = {
        shape: len(all_matchings) * mass / counts[shape]
        for shape, mass in profile_mass.items()
    }

    def centered(anchor, x):
        return densities.get(profile(anchor, x), 0) - 1

    for anchor in (red, second):
        row = {x: centered(anchor, x) for x in all_matchings}
        assert sum(row.values()) == 0
        for a in range(n):
            for b in range(a + 1, n):
                assert sum(value for x, value in row.items() if (a, b) in x) == 0

    # The stabilizer fixes 0 and 1, which are nonadjacent in the second anchor.
    h_orbit = {relabel(second, (0, 1) + tail) for tail in permutations(range(2, n))}
    restricted_orbit = set()
    for pairs in permutations(range(n // 2)):
        if pairs[0] != 0:
            continue
        for flips in product(range(2), repeat=n // 2 - 1):
            image = (0, 1) + tuple(
                v for p, flip in zip(pairs[1:], flips)
                for v in (2 * p + flip, 2 * p + 1 - flip)
            )
            restricted_orbit.add(relabel(second, image))
    assert restricted_orbit <= h_orbit
    p = Fraction(counts[(5,)], len(all_matchings))
    orbit_fraction = Fraction(len(restricted_orbit), len(h_orbit))
    assert orbit_fraction >= p / perm(n, 2)

    marked = [(x, centered(red, x)) for x in all_matchings if (0, 1) in x]
    coefficients = {
        y: sum(value * centered(y, x) for x, value in marked) / len(all_matchings)
        for y in h_orbit
    }
    value = coefficients[second]
    assert value != 0
    assert {coefficients[y] for y in restricted_orbit} == {value}
    mean_square = sum(c * c for c in coefficients.values()) / len(h_orbit)
    assert mean_square >= orbit_fraction * value**2
    print(f"N={n}, one-edge marginals exact, densities={densities}")
    print(f"Hamiltonian mass={p}, H-orbit={len(h_orbit)}, restricted orbit={len(restricted_orbit)}")
    print(f"marked-edge correlation={value}, mean square={mean_square}")


if __name__ == "__main__":
    main()
